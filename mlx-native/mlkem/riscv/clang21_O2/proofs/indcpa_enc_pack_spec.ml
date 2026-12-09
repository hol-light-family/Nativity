(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_calls.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_add_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_reduce_image_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_reduce_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_compress_du_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_reduce_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_compress_du_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_reduce_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_compress_du_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_compress_d4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_compress_d5_spec.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;

(* Add both error terms and the decoded message, reduce, then encode the
   two ciphertext slices. U3 and V4 are the actual 16-bit representatives
   consumed by the compressors. *)
let rv32_indcpa_enc_pack_rule k add red pack small =
  let start,sites=match k with
   | 2->0x907c,[0x9090;0x90a0;0x90b0;0x90c0;0x90cc;0x90e0;0x90f0]
   | 3->0xc3ac,[0xc3c0;0xc3d0;0xc3e0;0xc3f0;0xc3fc;0xc410;0xc420]
   | 4->0x3d34,[0x3d4c;0x3d60;0x3d74;0x3d84;0x3d94;0x3da8;0x3dbc]
   | _->failwith "Unsupported ML-KEM rank" in
  let dv=if k=4 then 5 else 4 and du=if k=4 then 11 else 10 in
  let depth=if k=4 then 48 else 16 and n=256*k and size=512*k in
  let ep=32+256*k and mu=544+256*k and v=1056+256*k and u=1568+256*k and err=1568+768*k in
  let num=mk_small_numeral and addr i=vsubst[mk_small_numeral i,`i:num`] `word_add sp (word i):int32` in
  let at=vsubst(map(fun(x,y)->num y,mk_var(x,`:num`)) ["start",start;"finish",last sites+4;"dv",dv;"du",du;
    "depth",depth;"n",n;"size",size;"ep",ep;"mu",mu;"v",v;"u",u;"err",err;"total",depth+err+size;
    "ubs",32*du*k;"vbs",32*dv;"ctsize",32*(du*k+dv);"um",1 lsl du;"vm",1 lsl dv;
    "uf",2 lsl du;"vf",2 lsl dv]) in
  let stmt=at `?f. !e sp ct (U1:num->int16) (V1:num->int16) (E1:num->int16) (E2:num->int16) (MU:num->int16) pc mc mf mr.
      aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 16 sp /\
      PAIRWISE nonoverlapping [ct,ctsize;word_sub sp (word depth),total;word pc,libmlkem_size] ==>
      ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
            read PC s=word(pc+start) /\ read SP s=sp /\ read S1 s=ct /\
            (!i. i<n ==> read(memory :> bytes16(word_add sp (word(u+2*i)))) s=U1 i) /\
            (!i. i<256 ==> read(memory :> bytes16(word_add sp (word(v+2*i)))) s=V1 i) /\
            (!i. i<n ==> read(memory :> bytes16(word_add sp (word(err+2*i)))) s=E1 i) /\
            (!i. i<256 ==> read(memory :> bytes16(word_add sp (word(ep+2*i)))) s=E2 i) /\
            (!i. i<256 ==> read(memory :> bytes16(word_add sp (word(mu+2*i)))) s=MU i) /\ read events s=e)
       (\s. read PC s=word(pc+finish) /\
            (?U3 V4. (!i. i<n ==> ival((U3:num->int16) i)=ival(word_add (U1 i) (E1 i)) rem &3329) /\
                     (!i. i<256 ==> ival((V4:num->int16) i)=ival(word_add (word_add (V1 i) (E2 i)) (MU i)) rem &3329) /\
                read(memory :> bytes(ct,ctsize)) s =
                  nsum {i | i<n} (\i. ((uf*val(U3 i)+3329) DIV 6658) MOD um * 2 EXP (du*i)) +
                  2 EXP (8*ubs) * nsum {i | i<256} (\i. ((vf*val(V4 i)+3329) DIV 6658) MOD vm * 2 EXP (dv*i))) /\
            (?es. read events s=APPEND es e /\ es=f sp ct pc /\
              memaccess_inbounds es [ct,ctsize;word_sub sp (word depth),depth;word_add sp (word u),size;word_add sp (word v),512;
                    word_add sp (word err),size;word_add sp (word ep),512;word_add sp (word mu),512]
                 [ct,ctsize;word_sub sp (word depth),depth;word_add sp (word u),size;word_add sp (word v),512]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(ct,ctsize);memory :> bytes(word_sub sp (word depth),depth);
                memory :> bytes(word_add sp (word u),size);memory :> bytes(word_add sp (word v),512)])` in
  let sym="mlkem"^string_of_int(256*k) in let exec=MLKEM_RANDOM_WRAPPER_EXEC (sym^"_indcpa_enc") in
  let args=[`pc:num`;`mc:num`;`mf:num`;`mr:num`] and sp=`sp:int32` and ra=`read RA s` in
  let jump j=(el j sites-start)/4+j+1 in
  let call j sym lab args=RV32_KEYPAIR_LOCAL_CALL_TAC exec (if j=0 then 1 else jump(j-1)+2) (jump j) sym lab args in
  let usum=`\i. word_add ((U1:num->int16) i) ((E1:num->int16) i)`
  and vsum=`\i. word_add ((V1:num->int16) i) ((E2:num->int16) i)`
  and vsum2=`\i. word_add (word_add ((V1:num->int16) i) ((E2:num->int16) i)) ((MU:num->int16) i)` in
  let bind lab th=X_CHOOSE_THEN(mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let ghost name p count sum j=
    let state=mk_var("s"^string_of_int(jump j+1),`:riscvstate`) and x=mk_var(name,`:num->int16`) in
    let fact=vsubst[num count,`n:num`;x,`x:num->int16`;sum,`z:num->int16`]
       `!i. i<n ==> ival((x:num->int16) i)=ival((z:num->int16) i) rem &3329` in
    RV32_KEYPAIR_GHOST_TAC name (addr p) count state THEN SUBGOAL_THEN fact ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o
       check(fun th->is_forall(concl th) && free_in state (concl th) &&
         free_in (if j=3 then `U1:num->int16` else `V1:num->int16`) (concl th) &&
         can(find_term ((=) `(rem):int->int->int`)) (concl th))) THEN
      ASM_SIMP_TAC[GSYM WORD_ADD_ASSOC];ALL_TAC] THEN
    SUBGOAL_THEN (vsubst[num count,`n:num`;x,`x:num->int16`] `!i. i<n ==> val((x:num->int16) i)<3329`) ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC VAL_LT_OF_IVAL_REM THEN
      EXISTS_TAC(mk_comb(`ival:int16->int`,mk_comb(sum,`i:num`))) THEN ASM_SIMP_TAC[];ALL_TAC] in
  prove(stmt,bind "vadd" add THEN bind "padd" MLKEM_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    bind "vred" red THEN bind "pred" MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    bind "vpack" pack THEN bind "ppack" small THEN W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;PAIRWISE;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN RV32_KEYPAIR_LOCAL_INIT_TAC THEN
    call 0 (sym^"_polyvec_add") "vadd" ([addr u;addr err;`U1:num->int16`;`E1:num->int16`] @ args @ [sp;ra]) THEN
    call 1 "mlkem_poly_add" "padd" ([addr v;addr ep;`V1:num->int16`;`E2:num->int16`] @ args @ [ra]) THEN
    call 2 "mlkem_poly_add" "padd" ([addr v;addr mu;vsum;`MU:num->int16`] @ args @ [ra]) THEN
    call 3 (sym^"_polyvec_reduce") "vred" ([addr u;usum] @ args @ [sp;ra]) THEN ghost "U3" u n usum 3 THEN
    call 4 "mlkem_poly_reduce" "pred" [addr v;vsum2;`pc:num`;ra;`mc:num`;`mf:num`;`mr:num`] THEN ghost "V4" v 256 vsum2 4 THEN
    call 5 (sym^"_polyvec_compress_du") "vpack" ([`ct:int32`;addr u;`U3:num->int16`] @ args @ [sp;ra]) THEN
    call 6 ("mlkem_poly_compress_d"^string_of_int dv) "ppack" ([at `word_add ct (word ubs):int32`;addr v;`V4:num->int16`] @ args @ [ra]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    (if k<>4 then ALL_TAC else let offset=WORD_RULE `word_sub sp (word 16):int32=word_add (word_sub sp (word 48)) (word 32)` in
       RULE_ASSUM_TAC(REWRITE_RULE[offset]) THEN REWRITE_TAC[offset]) THEN REPEAT CONJ_TAC THEN FIRST
     [MAP_EVERY EXISTS_TAC [`U3:num->int16`;`V4:num->int16`] THEN ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ARITH_RULE(at `ctsize=ubs+vbs`)] THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE] THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_SIMP_TAC[];
      RV32_KEYPAIR_LOCAL_TRACE_TAC;MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_ENC_PACK_K2_PROOF () = rv32_indcpa_enc_pack_rule 2
  MLKEM_NATIVE_POLYVEC_ADD_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLY_COMPRESS_D4_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let RV32_INDCPA_ENC_PACK_K2 = assuming_proofs RV32_INDCPA_ENC_PACK_K2_PROOF;;
let RV32_INDCPA_ENC_PACK_K3_PROOF () = rv32_indcpa_enc_pack_rule 3
  MLKEM_NATIVE_POLYVEC_ADD_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_REDUCE_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLY_COMPRESS_D4_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let RV32_INDCPA_ENC_PACK_K3 = assuming_proofs RV32_INDCPA_ENC_PACK_K3_PROOF;;
let RV32_INDCPA_ENC_PACK_K4_PROOF () = rv32_indcpa_enc_pack_rule 4
  MLKEM_NATIVE_POLYVEC_ADD_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_REDUCE_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLY_COMPRESS_D5_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let RV32_INDCPA_ENC_PACK_K4 = assuming_proofs RV32_INDCPA_ENC_PACK_K4_PROOF;;
