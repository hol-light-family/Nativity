(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "lib/riscv/steps.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sampling.ml";;

(* The first lane processes the low nibble before the high nibble. A
   byte value, its nibble, and the coefficient do not occur in the
   trace. The branch discloses acceptance and the indexed store. *)
let MLDSA_ETA_LOW_STMT =
 `!(b:num->byte) j. mld_rej_eta_nibble b (2*j) = word_and (word_zx(b j)) (word 15)`;;

let MLDSA_ETA_LOW = assume_spec MLDSA_ETA_LOW_STMT;;

let MLDSA_ETA_LOW_VALID2_STMT =
 `!(v:byte). mld_rej_eta_valid 2 (word_and (word_zx v) (word 15)) <=>
             ~(word_and (word_zx v) (word 15):int32 = word 15)`;;

let MLDSA_ETA_LOW_VALID2 = assume_spec MLDSA_ETA_LOW_VALID2_STMT;;

let MLDSA_ETA_LOW_COEFF2_STMT =
 `!(v:byte). let t = word_and (word_zx v) (word 15):int32 in
   let q = word_ushr (word_mul t (word 205)) 10 in
   word_add (word_sub (word_or (word_shl q 2) q) t) (word 2) = mld_rej_eta_coeff 2 t`;;

let MLDSA_ETA_LOW_COEFF2 = assume_spec MLDSA_ETA_LOW_COEFF2_STMT;;

let MLDSA_ETA4_VALID_STMT =
 `!t. mld_rej_eta_valid 4 t <=> ~(8 < val t)`;;

let MLDSA_ETA4_VALID = assume_spec MLDSA_ETA4_VALID_STMT;;

let MLDSA_ETA4_COEFF_STMT =
 `!t. mld_rej_eta_coeff 4 t = word_sub (word 4) t`;;

let MLDSA_ETA4_COEFF = assume_spec MLDSA_ETA4_COEFF_STMT;;

let mldsa_eta_low_rule level first eta =
  let num = mk_small_numeral in
  let ip n = vsubst[num n,`off:num`] `word(pc+off):int32` in
  let short = eta=4 in
  let count = if short then 8 else 13 in
  let raw,out,extra,regs = if short then `A6`,`S3`,`read A0 s = word 8 /\ read A1 s = word 4`,
           [`PC`;`A6`;`A7`;`T0`;`S8`]
    else `A5`,`S4`,`read A0 s = word 15 /\ read A2 s = word 205`,[`PC`;`A5`;`A6`;`A7`;`T0`;`S8`] in
  let pc0 = ip first and pc1 = ip(first+8) and pc2 = ip(first+12) and pc3 = ip(first+4*count) in
  let sub = vsubst[raw,`raw:(riscvstate,int32)component`;out,`out:(riscvstate,int32)component`;
                   mk_abs(`s:riscvstate`,extra),`EXTRA:riscvstate->bool`;num eta,`eta:num`;
                   pc0,`start:int32`;pc1,`branch:int32`;pc2,`accept:int32`;pc3,`finish:int32`;
                   mk_list(regs,`:(riscvstate,int32)component`),`regs:((riscvstate,int32)component)list`] in
  let template =
   `!e pc p a n (b:num->byte) j old.
      n<256 /\ aligned 4 a /\ aligned 4 (word pc:int32) /\
      nonoverlapping (word_add a (word(4*n)),4) (word pc,libmldsa_size)
      ==> ensures riscv
        (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
             read PC s = start /\ read raw s = p /\ read S8 s = word n /\ read out s = a /\ EXTRA s /\
             read(memory :> bytes8 p) s = b j /\ read(memory :> bytes32(word_add a (word(4*n)))) s = old /\
             read events s = e)
        (\s. let t = mld_rej_eta_nibble b (2*j) in let keep = mld_rej_eta_valid eta t in
             let dst = word_add a (word(4*n)) in
             read PC s = finish /\ read raw s = word_zx(b j) /\
             read S8 s = (if keep then word(n+1) else word n) /\
             read(memory :> bytes32 dst) s = (if keep then mld_rej_eta_coeff eta t else old) /\
             read events s = APPEND
               (if keep then [EventStore(dst,4);EventJump(branch,accept,F)]
                        else [EventJump(branch,finish,T)]) (CONS (EventLoad(p,1)) e))
        (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes32(word_add a (word(4*n)))])` in
  let vs,body = strip_forall template in
  let stm = list_mk_forall(vs,sub body) in
  let exec = MLDSA_SIGNING_EXEC ("mldsa" ^ string_of_int level ^ "_eta_low") (first,first+4*count) in
  let rejected = if short then `8 < val(word_and (word_zx((b:num->byte) j)) (word 15):int32)`
    else `word_and (word_zx((b:num->byte) j)) (word 15):int32 = word 15` in
  prove(stm, REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;MLDSA_ETA_LOW] THEN
    REWRITE_TAC[if short then MLDSA_ETA4_VALID else MLDSA_ETA_LOW_VALID2] THEN
    SUBGOAL_THEN `aligned 4 (word_add a (word(4*n)):int32)` ASSUME_TAC THENL
     [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--2) THEN ASM_CASES_TAC rejected THEN
    RV32_IMAGE_STEPS_TAC exec [3] THENL [ALL_TAC;
      RV32_IMAGE_STEPS_TAC exec (4--(count-1)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[WORD_SHL_WORD;ARITH_RULE `2 EXP 2=4`]) THEN RV32_IMAGE_STEPS_TAC exec [count]] THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[APPEND;ARITH_RULE `n<9 <=> ~(8<n)`; GSYM WORD_ADD;
      REWRITE_RULE[LET_DEF;LET_END_DEF] MLDSA_ETA_LOW_COEFF2;
      (if short then MLDSA_ETA4_COEFF else TRUTH)] THEN
    TRY (ASM_CASES_TAC `val(word_and (word_zx((b:num->byte) j)) (word 15):int32)<=8` THEN
         ASM_REWRITE_TAC[APPEND] THEN ASM_ARITH_TAC));;

let MLDSA44_ETA_FIRST_LOW_NIBBLE  = assuming_proofs (fun () ->
  mldsa_eta_low_rule 44 0x80c4 2);;

let MLDSA65_ETA_FIRST_LOW_NIBBLE  = assuming_proofs (fun () ->
  mldsa_eta_low_rule 65 0xc798 4);;

let MLDSA87_ETA_FIRST_LOW_NIBBLE  = assuming_proofs (fun () ->
  mldsa_eta_low_rule 87 0x10bd0 2);;

let MLDSA_ETA_HIGH_STMT =
 `!(b:num->byte) j. mld_rej_eta_nibble b (2*j+1) = word_ushr (word_zx(b j)) 4`;;

let MLDSA_ETA_HIGH = assume_spec MLDSA_ETA_HIGH_STMT;;

let MLDSA_ETA_HIGH_VALID2_STMT =
 `!(v:byte). mld_rej_eta_valid 2 (word_ushr (word_zx v) 4) <=>
             ~(word_ushr (word_zx v) 4:int32 = word 15)`;;

let MLDSA_ETA_HIGH_VALID2 = assume_spec MLDSA_ETA_HIGH_VALID2_STMT;;

let MLDSA_ETA_HIGH_VALID4_STMT =
 `!(v:byte). mld_rej_eta_valid 4 (word_ushr (word_zx v) 4) <=> ~(143 < val v)`;;

let MLDSA_ETA_HIGH_VALID4 = assume_spec MLDSA_ETA_HIGH_VALID4_STMT;;

let MLDSA_ETA_HIGH_COEFF2_STMT =
 `!(v:byte). let t = word_ushr (word_zx v) 4:int32 in
   let q = word_ushr (word_mul t (word 205)) 10 in
   word_add (word_sub (word_or (word_shl q 2) q) t) (word 2) = mld_rej_eta_coeff 2 t`;;

let MLDSA_ETA_HIGH_COEFF2 = assume_spec MLDSA_ETA_HIGH_COEFF2_STMT;;

let mldsa_eta_high_rule level first eta =
  let num = mk_small_numeral in
  let ip n = vsubst[num n,`off:num`] `word(pc+off):int32` in
  let short = eta=4 in
  let count = if short then 8 else 13 and guard = if short then 1 else 2 in
  let raw,out,extra,regs = if short then `A6`,`S3`,
    `read A2 s = word 143 /\ read A3 s = word 255 /\ read A1 s = word 4`,[`PC`;`A6`;`A7`;`S8`]
    else `A5`,`S4`,`read A0 s = word 15 /\ read A1 s = word 255 /\ read A2 s = word 205`,
      [`PC`;`A5`;`A6`;`A7`;`S8`] in
  let sub = vsubst[raw,`raw:(riscvstate,int32)component`;out,`out:(riscvstate,int32)component`;
      mk_abs(`s:riscvstate`,extra),`EXTRA:riscvstate->bool`;num eta,`eta:num`;
      ip first,`start:int32`;ip(first+4*(guard-1)),`branch:int32`;ip(first+4*guard),`limit:int32`;
      ip(first+4*(guard+1)),`body:int32`;ip(first+4*count),`finish:int32`;
      mk_list(regs,`:(riscvstate,int32)component`),`regs:((riscvstate,int32)component)list`] in
  let template =
   `!e pc a n (b:num->byte) j old.
      n<=256 /\ aligned 4 a /\ aligned 4 (word pc:int32) /\
      nonoverlapping (word_add a (word(4*n)),4) (word pc,libmldsa_size)
      ==> ensures riscv
        (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
             read PC s = start /\ read raw s = (word_zx(b j):int32) /\ read S8 s = word n /\ read out s = a /\
             EXTRA s /\ read(memory :> bytes32(word_add a (word(4*n)))) s = old /\ read events s = e)
        (\s. let t = mld_rej_eta_nibble b (2*j+1) in let valid = mld_rej_eta_valid eta t in
             let dst = word_add a (word(4*n)) in
             read PC s = finish /\ read S8 s = (if valid /\ n<256 then word(n+1) else word n) /\
             read(memory :> bytes32 dst) s = (if valid /\ n<256 then mld_rej_eta_coeff eta t else old) /\
             read events s = APPEND
               (if valid then
                  if n<256 then [EventStore(dst,4);EventJump(limit,body,F);EventJump(branch,limit,F)]
                  else [EventJump(limit,finish,T);EventJump(branch,limit,F)]
                else [EventJump(branch,finish,T)]) e)
        (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes32(word_add a (word(4*n)))])` in
  let vs,body = strip_forall template in
  let stm = list_mk_forall(vs,sub body) in
  let exec = MLDSA_SIGNING_EXEC ("mldsa" ^ string_of_int level ^ "_eta_high") (first,first+4*count) in
  let rejected = if short then `143 < val((b:num->byte) j)`
    else `word_ushr (word_zx((b:num->byte) j)) 4:int32 = word 15` in
  prove(stm, REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;MLDSA_ETA_HIGH;
                (if short then MLDSA_ETA_HIGH_VALID4 else MLDSA_ETA_HIGH_VALID2)] THEN
    SUBGOAL_THEN `aligned 4 (word_add a (word(4*n)):int32) /\ val(word n:int32) = n`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;
        MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC];ALL_TAC] THEN
    (if short then SUBGOAL_THEN `val(word_zx((b:num->byte) j):int32) = val(b j)` ASSUME_TAC THENL
       [MATCH_MP_TAC VAL_WORD_ZX THEN REWRITE_TAC[DIMINDEX_8;DIMINDEX_32;ARITH];ALL_TAC] else ALL_TAC) THEN
    ENSURES_INIT_TAC "s0" THEN (if short then ALL_TAC else RV32_IMAGE_STEPS_TAC exec [1]) THEN
    ASM_CASES_TAC rejected THEN RV32_IMAGE_STEPS_TAC exec [guard] THENL [ALL_TAC;
      ASM_CASES_TAC `255 < n` THEN RV32_IMAGE_STEPS_TAC exec [guard+1] THENL [ALL_TAC;
        RV32_IMAGE_STEPS_TAC exec ((guard+2)--(count-1)) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[WORD_SHL_WORD;ARITH_RULE `2 EXP 2=4`]) THEN RV32_IMAGE_STEPS_TAC exec [count]]] THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[APPEND;GSYM WORD_ADD;ARITH_RULE `n<256 <=> ~(255<n)`;
      REWRITE_RULE[LET_DEF;LET_END_DEF] MLDSA_ETA_HIGH_COEFF2;MLDSA_ETA4_COEFF] THEN
    (if short then ASM_CASES_TAC `val((b:num->byte) j) <= 143` THEN
       ASM_REWRITE_TAC[APPEND] THEN ASM_ARITH_TAC else ALL_TAC));;

let MLDSA44_ETA_FIRST_HIGH_NIBBLE  = assuming_proofs (fun () ->
  mldsa_eta_high_rule 44 0x80f8 2);;

let MLDSA65_ETA_FIRST_HIGH_NIBBLE  = assuming_proofs (fun () ->
  mldsa_eta_high_rule 65 0xc7b8 4);;

let MLDSA87_ETA_FIRST_HIGH_NIBBLE  = assuming_proofs (fun () ->
  mldsa_eta_high_rule 87 0x10c04 2);;
