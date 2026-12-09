(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_core_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_pack_rho_spec.ml";;

(* From the first NTT through the public seed store, each vector operation
   has a trace determined by its ABI arguments. The source of the seed
   remains outside every vector write. *)
let RV32_KEYPAIR_JUMP_INBOUNDS_STMT =
 `!(a:int32) b flag es rr wr. memaccess_inbounds (CONS (EventJump(a,b,flag)) es) rr wr <=> memaccess_inbounds es rr wr`;;

let RV32_KEYPAIR_JUMP_INBOUNDS = assume_spec RV32_KEYPAIR_JUMP_INBOUNDS_STMT;;

let RV32_KEYPAIR_CORE_RHO_RULE k start last jumps core pack leaves =
  let outer,b = strip_forall(concl core) in let _,ex = dest_imp b in
  let f,all = dest_exists ex in let args,b = strip_forall all in let req,ens = dest_imp b in
  let hd',step,pre,post,frame = match strip_comb ens with
    | h,[a;b;c;d] -> h,a,b,c,d | _ -> failwith "expected ensures" in
  let s,p = dest_abs pre and t,q = dest_abs post in
  let omit = [`d:byte list`;`rho:byte list`;`sigma:byte list`] in
  let keep x = not(exists(fun v -> free_in v x) omit) in
  let change = subst[`h:num`,`num_of_bytelist(rho:byte list)`] in
  let domain = mk_conj(vsubst[mk_small_numeral last,`last:num`] `ret = word(pc+last):int32`,
                        list_mk_conj(filter keep (conjuncts req))) in
  let entry = mk_abs(s,list_mk_conj(filter keep (map change (conjuncts p)))) in
  let exit = mk_abs(t,list_mk_conj(filter keep (map change (conjuncts q)))) in
  let claim = list_mk_forall(`ret:int32`::outer,mk_imp(`memcpy32_at_contract ret mc ea el ev`,mk_exists(f,
    list_mk_forall(map(fun x -> if x=`rho:byte list` then `h:num` else x) (filter(fun x -> x<>`d:byte list` && x<>`sigma:byte list`) args),
    mk_imp(domain,list_mk_comb(hd',[step;entry;exit;frame])))))) in
  let symbol = "mlkem" ^ string_of_int(256*k) and regs = [`A0`;`A1`;`A2`;`A3`] in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC (symbol ^ "_indcpa_keypair_derand") in
  let state i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let norm = RV32_KEYPAIR_LOCAL_NORM in
  let names = ["polyvec_ntt",1;"polyvec_mulcache_compute",2;"polyvec_basemul_acc_montgomery_cached",4;
               "polyvec_tomont",1;"polyvec_add",2;"polyvec_reduce",1] in
  let call idx suffix i =
    let thmname,nargs = el suffix names in
    let dest = vsubst[mk_small_numeral(layout(symbol ^ "_" ^ thmname)),`off:num`] `word(pc+off):int32` in
    let cargs = map(fun r -> list_mk_icomb "read" [r;`s:riscvstate`]) (fst(chop_list nargs regs)) in
    RV32_IMAGE_STEPS_TAC exec (idx--(i-1)) THEN RV32_JALR_STEP_TAC exec dest i THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (state i) THEN RULE_ASSUM_TAC(CONV_RULE norm) THEN
    RV32_RANDOM_CALL_TAC exec thmname (`read events s`::cargs@[`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`;`sp:int32`;`read RA s`]) (i+1) in
  let rec run idx count = function
    | [] ->
      let s = state(idx-1) in
      RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS s THEN RULE_ASSUM_TAC(CONV_RULE norm) THEN
      REMOVE_THEN "pack" (MP_TAC o CONV_RULE norm o SPECL[mk_comb(`read events`,s);`sp:int32`;`pk:int32`;`sk:int32`;
           `h:num`;`pc:num`;`mf:num`;`mr:num`]) THEN
      ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
      TRY(ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC]) THEN RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int idx)
    | (site,suffix)::more ->
      let i = (site-start)/4+1+count in call idx suffix i THEN run (i+2) (count+1) more in
  let rebase =
SUBGOAL_THEN `?lo:int32. sp = word_add lo (word 48)` (X_CHOOSE_THEN `lo:int32` SUBST_ALL_TAC) THENL
          [EXISTS_TAC `word_sub sp (word 48):int32` THEN CONV_TAC WORD_RULE;ALL_TAC] THEN
         let off n = WORD_RULE(vsubst[mk_small_numeral n,`n:num`;mk_small_numeral(48-n),`x:num`]
                       `word_sub (word_add lo (word 48)) (word n):int32=word_add lo (word x)`) in
         let cv = REWRITE_CONV((map off [16;32;48])@[WORD_ADD_0;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THENC DEPTH_CONV WORD_NUM_RED_CONV in
         RULE_ASSUM_TAC(CONV_RULE cv) THEN CONV_TAC cv in
  prove(claim,REPEAT GEN_TAC THEN DISCH_THEN(fun h -> RV32_KEYPAIR_BIND_BLOCK "pack" (MATCH_MP(SPEC_ALL pack) h)) THEN
    MAP_EVERY(fun ((lab,_),th) -> RV32_KEYPAIR_BIND_BLOCK lab th) (zip names leaves) THEN
    W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]
                         MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN run 1 0 jumps THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
      [W(fun (_,w) -> let _,b = dest_exists w in
         EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
       REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL
        [UNIFY_REFL_TAC;
         rebase THEN REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND;RV32_KEYPAIR_JUMP_INBOUNDS] THEN
         REPEAT CONJ_TAC THEN (DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC ORELSE DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC)];
       rebase THEN MONOTONE_MAYCHANGE_TAC]);;

let RV32_KEYPAIR_CORE_RHO_K2_PROOF () = RV32_KEYPAIR_CORE_RHO_RULE 2 0x8a18 0x8af8
  [0x8a20,0;0x8a30,0;0x8a44,1;0x8a64,2;0x8a80,2;0x8a8c,3;0x8aa0,4;0x8aac,5;0x8ab8,5]
  RV32_INDCPA_KEYPAIR_CORE_K2 RV32_INDCPA_KEYPAIR_PACK_RHO_K2
  [MLKEM_NATIVE_POLYVEC_NTT_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_BASEMUL_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_POLYVEC_TOMONT_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_POLYVEC_ADD_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE];;

let RV32_KEYPAIR_CORE_RHO_K2 = assuming_proofs RV32_KEYPAIR_CORE_RHO_K2_PROOF;;

let RV32_KEYPAIR_CORE_RHO_K3_PROOF () = RV32_KEYPAIR_CORE_RHO_RULE 3 0xbdc8 0xbeec
  [0xbdd0,0;0xbde0,0;0xbdf4,1;0xbe20,2;0xbe44,2;0xbe64,2;0xbe74,3;0xbe8c,4;0xbe9c,5;0xbea8,5]
  RV32_INDCPA_KEYPAIR_CORE_K3 RV32_INDCPA_KEYPAIR_PACK_RHO_K3
  [MLKEM_NATIVE_POLYVEC_NTT_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_BASEMUL_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_POLYVEC_TOMONT_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_POLYVEC_ADD_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_POLYVEC_REDUCE_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE];;

let RV32_KEYPAIR_CORE_RHO_K3 = assuming_proofs RV32_KEYPAIR_CORE_RHO_K3_PROOF;;

let RV32_KEYPAIR_CORE_RHO_K4_PROOF () = RV32_KEYPAIR_CORE_RHO_RULE 4 0x3498 0x35dc
  [0x34a0,0;0x34b4,0;0x34c8,1;0x34f4,2;0x3510,2;0x3530,2;0x3550,2;0x3560,3;0x357c,4;0x358c,5;0x3598,5]
  RV32_INDCPA_KEYPAIR_CORE_K4 RV32_INDCPA_KEYPAIR_PACK_RHO_K4
  [MLKEM_NATIVE_POLYVEC_NTT_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_BASEMUL_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_POLYVEC_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_POLYVEC_ADD_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
   MLKEM_NATIVE_POLYVEC_REDUCE_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE];;

let RV32_KEYPAIR_CORE_RHO_K4 = assuming_proofs RV32_KEYPAIR_CORE_RHO_K4_PROOF;;
