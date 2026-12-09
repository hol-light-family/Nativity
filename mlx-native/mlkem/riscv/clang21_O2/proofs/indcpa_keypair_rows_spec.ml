(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_product_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_calls.ml";;

let RV32_KEYPAIR_ROWS_RULE k full =
  let mat = 32+1792*k and depth = 16*(k-1) in
  let ptr off = vsubst[mk_small_numeral off,`off:num`] `word_add sp (word off):int32` in
  let start,sites,reg,live = match k with
    | 2 -> 0x8a48,[0x8a64;0x8a80],`S3`,[`S4`,ptr(mat+1024)]
    | 3 -> 0xbdf8,[0xbe20;0xbe44;0xbe64],`S3`,[`S6`,ptr mat]
    | 4 -> 0x34cc,[0x34f4;0x3510;0x3530;0x3550],`S7`,
           map2 (fun r j -> r,ptr(mat+2048*j)) [`S4`;`S5`;`S6`] [1;2;3]
    | _ -> failwith "RV32_KEYPAIR_ROWS_RULE" in
  let live = mk_abs(`s:riscvstate`,list_mk_conj(map(fun (r,p) -> mk_eq(list_mk_icomb "read" [r;`s:riscvstate`],p)) live)) in
  let at = vsubst([live,`live:riscvstate->bool`;reg,`saved:(riscvstate,int32)component`] @
    map(fun (v,n) -> mk_small_numeral n,mk_var(v,`:num`))
      ["k",k;"vsize",512*k;"n",256*k;"cn",128*k;"mat",mat;"total",depth+mat+512*k*k;"depth",depth;
       "pub",32+768*k;"sec",32+256*k;"start",start;"finish",last sites+4]) in
  let body = at `aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\ aligned 16 sp /\
     nonoverlapping (word_sub sp (word depth),total) (word pc,libmlkem_size) ==>
     ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
            read PC s = word(pc+start) /\ read SP s = sp /\ live s /\
            (!r. r<k ==> !i. i<n ==> read(memory :> bytes16(word_add sp (word(mat+vsize*r+2*i)))) s = x r i) /\
            (!i. i<n ==> read(memory :> bytes16(word_add sp (word(sec+2*i)))) s = y i) /\
            (!i. i<cn ==> read(memory :> bytes16(word_add sp (word(32+2*i)))) s = c i) /\ read events s = e)
       (\s. read PC s = word(pc+finish) /\ read saved s = word_add sp (word pub) /\
            (!r. r<k ==> !p. p<128 ==> rv32_basemul_ok k (x r) y c p
                (read(memory :> bytes16(word_add sp (word(pub+512*r+4*p)))) s)
                (read(memory :> bytes16(word_add sp (word(pub+512*r+4*p+2)))) s)) /\
            (?es. read events s = APPEND es e /\ es = f sp pc /\
             memaccess_inbounds es [word_sub sp (word depth),depth;word_add sp (word mat),vsize*k;
              word_add sp (word sec),vsize;word_add sp (word 32),n]
              [word_sub sp (word depth),depth;word_add sp (word pub),vsize]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [saved] ,,
        MAYCHANGE [memory :> bytes(word_sub sp (word depth),depth);memory :> bytes(word_add sp (word pub),vsize)])` in
  let claim = mk_exists(`f:int32->num->(32 address_uarch_event)list`,
    list_mk_forall([`e:(32 address_uarch_event)list`;`sp:int32`;`x:num->num->int16`;
                    `y:num->int16`;`c:num->int16`;`pc:num`;`mc:num`;`mf:num`;`mr:num`],body)) in
  let sym = "mlkem" ^ string_of_int(256*k) in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC (sym ^ "_indcpa_keypair_derand") in
  let callee = sym ^ "_polyvec_basemul_acc_montgomery_cached" in
  let expand = CONV_RULE (RAND_CONV EXPAND_CASES_CONV) (REFL(at `!r. r<k ==> P r`)) in
  let norm = RV32_KEYPAIR_LOCAL_NORM in
  let rec step r first = function
   | [] -> ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
   | site::more ->
      let i = (site-start)/4+1+r in
      RV32_KEYPAIR_LOCAL_CALL_TAC exec first i callee "mul"
        [ptr(32+768*k+512*r);ptr(mat+512*k*r);ptr(32+256*k);ptr 32;
         mk_comb(`x:num->num->int16`,mk_small_numeral r);`y:num->int16`;`c:num->int16`;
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

let RV32_KEYPAIR_ROWS_K2 = assuming_proofs (fun () -> RV32_KEYPAIR_ROWS_RULE 2 MLKEM_NATIVE_BASEMUL_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
let RV32_KEYPAIR_ROWS_K3 = assuming_proofs (fun () -> RV32_KEYPAIR_ROWS_RULE 3 MLKEM_NATIVE_BASEMUL_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
let RV32_KEYPAIR_ROWS_K4 = assuming_proofs (fun () -> RV32_KEYPAIR_ROWS_RULE 4 MLKEM_NATIVE_BASEMUL_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
