(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_copy_poly_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_poly_add_sub_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_pointwise_montgomery_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_invntt_tomont_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_reduce_spec.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

let mldsa_signing_hint_norm name low entry sites tmpoff choff lo statement gate =
  let stop=last sites+4 in
  let exec=MLDSA_SIGNING_EXEC name (entry,stop) in
  let ptr k=vsubst[mk_small_numeral k,`k:num`] `word_add sp (word k):int32` in
  let tmp=ptr tmpoff and ch=ptr choff in
  let src = `mld_poly_of khat row` and w0 = mk_comb(lo,`mld_poly_of w row`) in
  let mul = list_mk_icomb "mld_poly_pointwise_montgomery" [src;`cphat:num->int32`] in
  let inv = list_mk_icomb "mld_poly_invntt_tomont" [mul] in
  let out,value,model,definition = if low then
      `d:int32`,list_mk_icomb "mld_poly_sub" [w0;inv],list_mk_icomb "mld_sign_r0" [lo;`w:num->int32`;`khat:num->int32`;`cphat:num->int32`;`row:num`],mld_sign_r0
    else tmp,inv,`mld_sign_ct0 khat cphat row`,mld_sign_ct0 in
  let imports = [`val(mc:int32)`;`mf:num`;`rb:num`] in
  let witness label th = X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let call k target label args =
    let at = el k sites and prev = if k=0 then entry-4 else el (k-1) sites in
    let step va = (va-entry)/4+k+1 in
    RV32_IMAGE_STEPS_TAC exec ((step(prev+4))--(step at-1)) THEN
    RV32_JALR_STEP_TAC exec (vsubst[mk_small_numeral target,`va:num`] `word(pc+va):int32`) (step at) THEN
    MLDSA_SPONGE_CALL_TAC exec label args (step at+1) in
  prove(statement,
    REPEAT GEN_TAC THEN DISCH_THEN(fun h -> witness "copy" (MATCH_MP (SPEC_ALL MLDSA_SIGNING_COPY_POLY_FULL) h)) THEN
    witness "mul" MLDSA_NATIVE_POLY_POINTWISE_MONTGOMERY_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    witness "inv" MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    witness "sub" MLDSA_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    witness "reduce" MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN witness "gate" gate THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "decision") THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN MLDSA_SPONGE_INIT_TAC ~imports [] THEN
    call 0 (layout "plt_memcpy") "copy" [`read events s`;tmp;`src:int32`;
      src;`pc:num`;`mf:num`;`rb:num`;`sp:int32`;`read RA s`] THEN
    call 1 (layout "mldsa_poly_pointwise_montgomery") "mul" ([`read events s`;tmp;ch;
      src;`cphat:num->int32`;`pc:num`;`read RA s`] @ imports) THEN
    call 2 (layout "mldsa_poly_invntt_tomont") "inv" ([`read events s`;tmp;mul;`pc:num`] @
      imports @ [`sp:int32`;`read RA s`]) THEN
    (if low then call 3 (layout "mldsa_poly_sub") "sub" ([`read events s`;out;tmp;w0;
      inv;`pc:num`;`read RA s`] @ imports) else ALL_TAC) THEN
    call (length sites-1) (layout "mldsa_poly_reduce") "reduce" ([`read events s`;out;
      value;`pc:num`;`read RA s`] @ imports) THEN
    MLDSA_SPONGE_CALL_TAC ~simps:[definition;LET_DEF;LET_END_DEF] exec "gate"
      ([`read events s`;`pc:num`;`sp:int32`;out;model] @ imports) ((stop-entry)/4 + length sites+1) THEN
    REMOVE_THEN "decision" (fun h -> let pub = SYM(REWRITE_RULE[definition] h) in
      RULE_ASSUM_TAC(REWRITE_RULE[pub]) THEN REWRITE_TAC[definition;pub]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[definition] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
