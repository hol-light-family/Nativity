(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_copy_poly_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_norm_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_poly_add_sub_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_pointwise_montgomery_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_invntt_tomont_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_reduce_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

(* Each unrolled row copies its s1hat polynomial and its sampled y to
   temporary buffers. The chknorm branch discloses just the resulting
   bit. Rows two and three reload both source pointers from the frame. *)
let mldsa_signing_z44 row entry sites gate setup =
  let n = mk_small_numeral in
  let stop = last sites + 4 in
  let at tm = rhs(concl(DEPTH_CONV BETA_CONV (vsubst
    [n row,`row:num`;n entry,`entry:num`;n(stop+32),`next:num`;n(0x2020+1024*row),`s1off:num`;
     n(0x9c20+1024*row),`yoff:num`;setup,`setup:int32->riscvstate->bool`] tm))) in
  let exec = MLDSA_SIGNING_EXEC ("sign_zrow_" ^ string_of_int row) (entry,stop) in
  let ptr k = vsubst[n k,`k:num`] `word_add sp (word k):int32` in
  let dst = ptr 0x7120 and tmp = ptr 0x8c20 and ch = ptr 0x7520 in
  let sx = at `mld_poly_of s1hat row` and yy = at `mld_poly_of y row` in
  let mul = list_mk_icomb "mld_poly_pointwise_montgomery" [sx;`cphat:num->int32`] in
  let inv = list_mk_icomb "mld_poly_invntt_tomont" [mul] in
  let sum = list_mk_icomb "mld_poly_add" [inv;yy] in
  let imports = [`val(mc:int32)`;`mf:num`;`rb:num`] in
  let witness label th = X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let call k va label args =
    let at = el k sites and prev = if k=0 then entry-4 else el (k-1) sites in
    let step va = (va-entry)/4+k+1 in
    RV32_IMAGE_STEPS_TAC exec ((step(prev+4))--(step at-1)) THEN
    RV32_JALR_STEP_TAC exec (vsubst[n va,`va:num`] `word(pc+va):int32`) (step at) THEN
    MLDSA_SPONGE_CALL_TAC exec label args (step at+1) in
  let copy k d a x = call k (layout "plt_memcpy") "copy"
    [`read events s`;d;a;x;`pc:num`;`mf:num`;`rb:num`;`sp:int32`;`read RA s`] in
  let after = (stop-entry)/4+6 in
  prove(at `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
    !pc sp bad mf rb. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\
      ALLPAIRS nonoverlapping [word_add sp (word 0x7120),1024;word_add sp (word 0x8c20),1024;word_sub sp (word 48),48]
                              [word pc,libmldsa_size;ea,el]
      ==> ?delta. !e s1hat cphat y. (bad <=> ~(mld_poly_chknorm (mld_sign_z s1hat cphat y row) (word 130994) = word 0)) ==>
        ensures riscv
        (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) mf rb) /\
             read PC s = word(pc+entry) /\ read SP s = sp /\ read S6 s = word 130994 /\ setup sp s /\
             (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word s1off)) (word(4*j)))) s = mld_poly_of s1hat row j) /\
             (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word yoff)) (word(4*j)))) s = mld_poly_of y row j) /\
             (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x7520)) (word(4*j)))) s = cphat j) /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = word(if bad then pc+0xa918 else pc+next) /\ read S10 s = word 0xffffffff /\
             (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x7120)) (word(4*j)))) s =
                               mld_sign_z s1hat cphat y row j) /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [word_add sp (word s1off),1024;word_add sp (word yoff),1024;
               word_add sp (word 0x7520),1024;word_add sp (word 0x7120),1024;word_add sp (word 0x8c20),1024;
               word_sub sp (word 48),48;word_add sp (word 12),16;word(pc + rodata_mld_zetas),1024;word(pc + got_memcpy),4;ea,el]
              [word_add sp (word 0x7120),1024;word_add sp (word 0x8c20),1024;word_sub sp (word 48),48])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S10] ,,
         MAYCHANGE [memory :> bytes(word_add sp (word 0x7120),1024);memory :> bytes(word_add sp (word 0x8c20),1024);
                    memory :> bytes(word_sub sp (word 48),48)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun h -> witness "copy" (MATCH_MP (SPEC_ALL MLDSA_SIGNING_COPY_POLY_FULL) h)) THEN
    witness "mul" MLDSA_NATIVE_POLY_POINTWISE_MONTGOMERY_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    witness "inv" MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    witness "add" MLDSA_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    witness "reduce" MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN witness "gate" gate THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "decision") THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MLDSA_SPONGE_INIT_TAC ~imports [] THEN
    copy 0 dst (ptr(0x2020+1024*row)) sx THEN
    call 1 (layout "mldsa_poly_pointwise_montgomery") "mul" ([`read events s`;dst;ch;
      sx;`cphat:num->int32`;`pc:num`;`read RA s`] @ imports) THEN
    call 2 (layout "mldsa_poly_invntt_tomont") "inv" ([`read events s`;dst;mul;`pc:num`] @
      imports @ [`sp:int32`;`read RA s`]) THEN
    copy 3 tmp (ptr(0x9c20+1024*row)) yy THEN
    call 4 (layout "mldsa_poly_add") "add" ([`read events s`;dst;tmp;inv;
      yy;`pc:num`;`read RA s`] @ imports) THEN
    call 5 (layout "mldsa_poly_reduce") "reduce" ([`read events s`;dst;
      sum;`pc:num`;`read RA s`] @ imports) THEN
    MLDSA_SPONGE_CALL_TAC ~simps:[mld_sign_z;LET_DEF;LET_END_DEF] exec "gate"
      ([`read events s`;`pc:num`;`sp:int32`;dst;at `mld_sign_z s1hat cphat y row`] @ imports) (after+1) THEN
    REMOVE_THEN "decision" (fun h -> let pub = SYM(REWRITE_RULE[mld_sign_z] h) in
      RULE_ASSUM_TAC(REWRITE_RULE[pub]) THEN REWRITE_TAC[mld_sign_z;pub]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_sign_z] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z0_AND_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_z44 0 0xa3c0 [0xa3e0;0xa400;0xa414;0xa438;0xa458;0xa46c]
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z0_NORM_GATE `\(sp:int32) (s:riscvstate). T`);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z1_AND_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_z44 1 0xa4ac [0xa4c4;0xa4e4;0xa4f8;0xa51c;0xa53c;0xa550]
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z1_NORM_GATE
    `\sp s. read S11 s = word_add sp (word 0x2420)`);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z2_AND_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_z44 2 0xa590 [0xa5a8;0xa5c8;0xa5dc;0xa5f8;0xa618;0xa62c]
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z2_NORM_GATE
    `\sp s. read(memory :> bytes32(word_add sp (word 24))) s = word_add sp (word 0x2820) /\
            read(memory :> bytes32(word_add sp (word 20))) s = word_add sp (word 0xa420)`);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z3_AND_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_z44 3 0xa66c [0xa684;0xa6a4;0xa6b8;0xa6d4;0xa6f4;0xa708]
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z3_NORM_GATE
    `\sp s. read(memory :> bytes32(word_add sp (word 16))) s = word_add sp (word 0x2c20) /\
            read(memory :> bytes32(word_add sp (word 12))) s = word_add sp (word 0xa820)`);;
