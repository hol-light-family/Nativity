(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/basemul_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_calls.ml";;

let RV32_INDCPA_ENC_ROWS_RULE k full =
  let sec=1568+1792*k and pub=1568+256*k and tt=1568+1280*k in
  let mat = 1568+2304*k and depth = 16*(k-1) in
  let ptr off = vsubst[mk_small_numeral off,`off:num`] `word_add sp (word off):int32` in
  let start,sites,reg,live = match k with
    | 2 -> 0x8fdc,[0x900c;0x9030;0x905c],`S3`,[`S3`,ptr(mat+1024)]
    | 3 -> 0xc2dc,[0xc30c;0xc338;0xc360;0xc38c],`S6`,[`S4`,ptr mat]
    | 4 -> 0x3c3c,[0x3c6c;0x3c90;0x3cb4;0x3cdc;0x3d10],`S4`,
           map2 (fun r j -> r,ptr(mat+2048*j)) [`S4`;`S5`;`S6`] [1;2;3]
    | _ -> failwith "RV32_INDCPA_ENC_ROWS_RULE" in
  let live = mk_abs(`s:riscvstate`,list_mk_conj(map(fun (r,p) -> mk_eq(list_mk_icomb "read" [r;`s:riscvstate`],p)) live)) in
  let at = vsubst([live,`live:riscvstate->bool`;reg,`saved:(riscvstate,int32)component`] @
    map(fun (v,n) -> mk_small_numeral n,mk_var(v,`:num`))
      ["k",k;"vsize",512*k;"n",256*k;"cn",128*k;"mat",mat;"total",depth+mat+512*k*k;"depth",depth;
       "pub",pub;"sec",sec;"tt",tt;"v",pub-512;"start",start;"finish",last sites+4]) in
  let body = at `aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\ aligned 16 sp /\
     nonoverlapping (word_sub sp (word depth),total) (word pc,libmlkem_size) ==>
     ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
            read PC s = word(pc+start) /\ read SP s = sp /\ live s /\
            (!r. r<k ==> !i. i<n ==> read(memory :> bytes16(word_add sp (word(mat+vsize*r+2*i)))) s = x r i) /\
            (!i. i<n ==> read(memory :> bytes16(word_add sp (word(tt+2*i)))) s = t i) /\
            (!i. i<n ==> read(memory :> bytes16(word_add sp (word(sec+2*i)))) s = y i) /\
            (!i. i<cn ==> read(memory :> bytes16(word_add sp (word(32+2*i)))) s = c i) /\ read events s = e)
       (\s. read PC s = word(pc+finish) /\ read S2 s=word_add sp (word pub) /\ read saved s=word_add sp (word v) /\
            (!r. r<k ==> !p. p<128 ==> rv32_basemul_ok k (x r) y c p
                (read(memory :> bytes16(word_add sp (word(pub+512*r+4*p)))) s)
                (read(memory :> bytes16(word_add sp (word(pub+512*r+4*p+2)))) s)) /\
            (!p. p<128 ==> rv32_basemul_ok k t y c p
                 (read(memory :> bytes16(word_add sp (word(v+4*p)))) s)
                 (read(memory :> bytes16(word_add sp (word(v+4*p+2)))) s)) /\
            (?es. read events s = APPEND es e /\ es = f sp pc /\
             memaccess_inbounds es [word_sub sp (word depth),depth;word_add sp (word mat),vsize*k;word_add sp (word tt),vsize;
              word_add sp (word sec),vsize;word_add sp (word 32),n]
              [word_sub sp (word depth),depth;word_add sp (word pub),vsize;word_add sp (word v),512]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S2;saved] ,,
        MAYCHANGE [memory :> bytes(word_sub sp (word depth),depth);memory :> bytes(word_add sp (word pub),vsize);memory :> bytes(word_add sp (word v),512)])` in
  let claim = mk_exists(`f:int32->num->(32 address_uarch_event)list`,
    list_mk_forall([`e:(32 address_uarch_event)list`;`sp:int32`;`x:num->num->int16`;
                    `t:num->int16`;`y:num->int16`;`c:num->int16`;`pc:num`;`mc:num`;`mf:num`;`mr:num`],body)) in
  let sym = "mlkem" ^ string_of_int(256*k) in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC (sym ^ "_indcpa_enc") in
  let callee = sym ^ "_polyvec_basemul_acc_montgomery_cached" in
  let expand = CONV_RULE (RAND_CONV EXPAND_CASES_CONV) (REFL(at `!r. r<k ==> P r`)) in
  let norm = RV32_KEYPAIR_LOCAL_NORM in
  let rec step r first = function
   | [] -> ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
   | site::more ->
      let i = (site-start)/4+1+r in
      RV32_KEYPAIR_LOCAL_CALL_TAC exec first i callee "mul"
        [ptr(if r=k then pub-512 else pub+512*r);ptr(if r=k then tt else mat+512*k*r);ptr sec;ptr 32;
         (if r=k then `t:num->int16` else mk_comb(`x:num->num->int16`,mk_small_numeral r));`y:num->int16`;`c:num->int16`;
         `pc:num`;`mc:num`;`mf:num`;`mr:num`;`sp:int32`;`read RA s`] THEN
      step (r+1) (i+2) more in
  prove(rhs(concl(norm claim)),
    X_CHOOSE_THEN(mk_var("mul",type_of(fst(dest_exists(concl full))))) (LABEL_TAC "mul") full THEN
    W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;NONOVERLAPPING_CLAUSES;expand] THEN CONV_TAC norm THEN
    STRIP_TAC THEN RV32_KEYPAIR_LOCAL_INIT_TAC THEN step 0 1 sites THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN CONV_TAC norm THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST
     [RV32_KEYPAIR_LOCAL_TRACE_TAC; MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_ENC_ROWS_K2 = assuming_proofs (fun () -> RV32_INDCPA_ENC_ROWS_RULE 2 MLKEM_NATIVE_BASEMUL_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
let RV32_INDCPA_ENC_ROWS_K3 = assuming_proofs (fun () -> RV32_INDCPA_ENC_ROWS_RULE 3 MLKEM_NATIVE_BASEMUL_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
let RV32_INDCPA_ENC_ROWS_K4 = assuming_proofs (fun () -> RV32_INDCPA_ENC_ROWS_RULE 4 MLKEM_NATIVE_BASEMUL_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
