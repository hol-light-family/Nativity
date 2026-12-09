(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keccak_permute_x4_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keccak_bytes_x4_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sampling.ml";;

let mldsa_rv32_squeeze_blocks = new_definition
 `mldsa_rv32_squeeze_blocks rate (S:1600 word) n =
   nsum {j | j<n} (\j. 2 EXP (8*rate*j) * (val(keccak_squeeze (j+1) S) MOD 2 EXP (8*rate)))`;;

let MLDSA_X4_SQUEEZE_BLOCKS_STEP_STMT =
 `!r (S:1600 word) i. mldsa_rv32_squeeze_blocks r S (i+1) = mldsa_rv32_squeeze_blocks r S i +
     2 EXP (8*(r*i)) * (val(keccak_f1600(keccak_squeeze i S)) MOD 2 EXP (8*r))`;;

let MLDSA_X4_SQUEEZE_BLOCKS_STEP = assume_spec MLDSA_X4_SQUEEZE_BLOCKS_STEP_STMT;;

let MLDSA_X4_OUTPUT_SIZE_STMT =
 `!a p:int32. !n. nonoverlapping (a,800) (p,n) ==> n<=4294967296`;;

let MLDSA_X4_OUTPUT_SIZE = assume_spec MLDSA_X4_OUTPUT_SIZE_STMT;;

let mldsa_rv32_squeeze_x4_iteration = new_definition
 `mldsa_rv32_squeeze_x4_iteration perm ext loop rate (a:int32) (d:num->int32) n pc (sp:int32) i =
   let ip = \k. word(pc+(loop+k)):int32 in
   let out = \j. word_add (d j) (word(rate*i)):int32 in
   CONS (EventJump(ip 68,(if i+1<n then ip 0 else ip 72),(i+1<n)))
    (APPEND (ext a out 0 rate pc (ip 48))
     (CONS (EventJump(ip 44,word(pc + mldsa_keccakf1600x4_extract_bytes),T))
      (APPEND (perm a pc sp (ip 12)) [EventJump(ip 8,word(pc + mldsa_keccakf1600x4_permute),T)])))`;;

(* One permutation and one full-rate extraction per iteration, with all
   four outputs extended before the public block counter is tested. *)
let mldsa_rv32_squeezeblocks_x4_loop r loop =
  let num = mk_small_numeral in
  let bind = vsubst[num r,`r:num`;num loop,`loop:num`;num(loop+72),`leave:num`] in
  let exec = MLDSA_SIGNING_EXEC ("mldsa_x4_squeeze_loop_" ^ string_of_int r) (loop,loop+72) in
  let perm = MLDSA_NATIVE_KECCAKF1600X4_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  and ext = MLDSA_NATIVE_KECCAKF1600X4_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL in
  let fvar name th = mk_var(name,type_of(fst(dest_exists(concl th)))) in
  let witness name th = X_CHOOSE_THEN (fvar name th)
    (LABEL_TAC name o CONV_RULE(DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV NUM_MULT_CONV)) th in
  let phi = list_mk_icomb "mldsa_rv32_squeeze_x4_iteration" [fvar "perm" perm;fvar "ext" ext;num loop;num r] in
  let hist stack i = list_mk_icomb "ENUMERATEL" [i;list_mk_comb(phi,[`a:int32`;`d:num->int32`;`n:num`;`pc:num`;stack])] in
  let sp = `word_add sp (word 304):int32` in
  let ptr i = mk_comb(`d:num->int32`,num i) and local i = mk_var("p" ^ string_of_int i,`:int32`) in
  let dnext = bind `\j. word_add ((d:num->int32) j) (word(r*i)):int32` in
  let states = `\j. keccak_squeeze i ((S:num->1600 word) j)` in
  let rstates = `\j. keccak_f1600(keccak_squeeze i ((S:num->1600 word) j))` in
  let stackrule = WORD_RULE `word_sub (word_add sp (word 304)) (word 304):int32 = sp` in
  let scalarize = DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV NUM_MULT_CONV in
  let inv = bind(vsubst[hist sp `i:num`,`h:(32 address_uarch_event)list`]
   `read SP s = word_add sp (word 304) /\ read S0 s = a /\ read S1 s = word(n-i) /\
     read S5 s = word_add (d 0) (word(r*i)) /\ read S4 s = word_add (d 1) (word(r*i)) /\
     read S3 s = word_add (d 2) (word(r*i)) /\ read S2 s = word_add (d 3) (word(r*i)) /\
     (!j. j<4 ==> read(memory :> bytes(word_add a (word(200*j)),200)) s = val(keccak_squeeze i ((S:num->1600 word) j))) /\
     (!j. j<4 ==> read(memory :> bytes(d j,r*i)) s = mldsa_rv32_squeeze_blocks r (S j) i) /\
     read events s = APPEND h e /\ memaccess_inbounds h
       [a,800;sp,304;word(pc + rodata_mld_KeccakF_RoundConstants),192;d 0,r*n;d 1,r*n;d 2,r*n;d 3,r*n]
       [a,800;sp,304;d 0,r*n;d 1,r*n;d 2,r*n;d 3,r*n]`) in
  let inv = rhs(concl((scalarize THENC REWRITE_CONV[WORD_ADD_0]) inv)) in
  let inv = subst (map (fun i -> local i,ptr i) (0--3)) inv in
  let rstep = ARITH_RULE(bind `r*(i+1) = r*i+r`) in
  let pstep = prove(bind `word_add (word_add p (word(r*i))) (word r):int32 = word_add p (word(r*(i+1)))`,
     REWRITE_TAC[rstep;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) in
  let initial = `s0:riscvstate` in
  prove
   (bind `?trace. !e a d n S pc cp ms rb stackpointer.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 4 a /\ aligned 16 stackpointer /\
     0<n /\ n<2 EXP 32 /\
     PAIRWISE nonoverlapping [a,800;word_sub stackpointer (word 304),304;d 0,r*n;d 1,r*n;d 2,r*n;d 3,r*n;word pc,libmldsa_size]
     ==> ensures riscv
      (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s = word(pc+loop) /\ read SP s = stackpointer /\ read S0 s = a /\ read S1 s = word n /\
           read S5 s = d 0 /\ read S4 s = d 1 /\ read S3 s = d 2 /\ read S2 s = d 3 /\
           (!j. j<4 ==> read(memory :> wbytes(word_add a (word(200*j)))) s = (S:num->1600 word) j) /\ read events s = e)
      (\s. read PC s = word(pc+leave) /\
           (!j. j<4 ==> read(memory :> wbytes(word_add a (word(200*j)))) s = keccak_squeeze n (S j)) /\
           (!j. j<4 ==> read(memory :> bytes(d j,r*n)) s = mldsa_rv32_squeeze_blocks r (S j) n) /\
           (?e2. read events s = APPEND e2 e /\ e2 = trace a d n pc stackpointer /\
                memaccess_inbounds e2 [a,800;word_sub stackpointer (word 304),304;word(pc + rodata_mld_KeccakF_RoundConstants),192;d 0,r*n;d 1,r*n;d 2,r*n;d 3,r*n]
                                      [a,800;word_sub stackpointer (word 304),304;d 0,r*n;d 1,r*n;d 2,r*n;d 3,r*n]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S2;S3;S4;S5] ,,
       MAYCHANGE [memory :> bytes(a,800);memory :> bytes(word_sub stackpointer (word 304),304);
                  memory :> bytes(d 0,r*n);memory :> bytes(d 1,r*n);memory :> bytes(d 2,r*n);memory :> bytes(d 3,r*n)])`,
    witness "perm" perm THEN witness "ext" ext THEN
    EXISTS_TAC(list_mk_abs([`a:int32`;`d:num->int32`;`n:num`;`pc:num`;`stackpointer:int32`],hist `stackpointer:int32` `n:num`)) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`a:int32`;`d:num->int32`;`n:num`;`S:num->1600 word`;
                         `pc:num`;`cp:num`;`ms:num`;`rb:num`] THEN WORD_FORALL_OFFSET_TAC 304 THEN X_GEN_TAC `sp:int32` THEN
    CONV_TAC scalarize THEN MAP_EVERY(fun i -> ABBREV_TAC(mk_eq(local i,ptr i))) (0--3) THEN
    REWRITE_TAC[stackrule;WORD_ADD_0;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI;PAIRWISE;ALL;NONOVERLAPPING_CLAUSES] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`a:int32`;local 0;bind `r*n:num`] MLDSA_X4_OUTPUT_SIZE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ENSURES_WHILE_UP2_TAC `n:num` (bind `pc+loop:num`) (bind `pc+leave:num`) (list_mk_abs([`i:num`;`s:riscvstate`],inv)) THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[keccak_squeeze;SUB_0;MULT_CLAUSES;WORD_ADD_0;ENUMERATEL;APPEND;memaccess_inbounds_def;ALL;
        mldsa_rv32_squeeze_blocks;NSUM_CLAUSES_NUMSEG_LT;READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL] THEN ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN (bind `r*i+r<=r*n /\ r*i<=r*n /\ r*i+r<=4294967296 /\ 1<=n-i /\ n-(i+1)<2 EXP 32`)
        STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      MAP_EVERY(fun j -> SUBGOAL_THEN (vsubst[local j,`p:int32`] (bind
        `nonoverlapping (p:int32,r*i) (word_add p (word(r*i)),r)`)) ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC]) (0--3) THEN
      SUBGOAL_THEN `word_sub (word(n-i)) (word 1):int32 = word(n-(i+1))`
       (fun th -> ASSUME_TAC th THEN ASSUME_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
        (REWRITE_RULE[WORD_RULE `word_sub x y:int32 = word_add x (word_neg y)`] th))) THENL
       [REWRITE_TAC[ARITH_RULE `n-(i+1) = (n-i)-1`] THEN GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      SUBGOAL_THEN `(word(n-(i+1)):int32=word 0 <=> ~(i+1<n))` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0;VAL_WORD;DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC;ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
       [MATCH_MP_TAC(SPECL [initial;`pc:num`;`cp:num`;`ms:num`;`rb:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
        ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
      RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
      RV32_IMAGE_STEPS_TAC exec [1;2] THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_keccakf1600x4_permute):int32` 3 THEN
      MLDSA_SPONGE_CALL_TAC ~simps:[stackrule;KECCAK_READ_STATE;WORD_ADD_0] exec "perm"
       [`read events s`;`a:int32`;states;`pc:num`;`cp:num`;`ms:num`;`rb:num`;sp;`read RA s`] 4 THEN
      RV32_IMAGE_STEPS_TAC exec (5--12) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_keccakf1600x4_extract_bytes):int32` 13 THEN
      MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;MULT_CLAUSES;WORD_ADD_0;DIV_1;EXP] exec "ext"
       [`read events s`;`a:int32`;dnext;`0`;num r;rstates;`pc:num`;`cp:num`;`ms:num`;`rb:num`;`read RA s`] 14 THEN
      RV32_IMAGE_STEPS_TAC exec (15--19) THEN ASM_CASES_TAC `i+1<n` THEN RV32_IMAGE_STEPS_TAC exec [20] THEN
      RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s20:riscvstate` THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[ENUMERATEL_ADD1;mldsa_rv32_squeeze_x4_iteration;LET_DEF;LET_END_DEF;APPEND;GSYM APPEND_ASSOC;
        pstep;REWRITE_RULE[ADD1] (CONJUNCT2 keccak_squeeze);ADD_CLAUSES;GSYM ADD_ASSOC] THEN
      CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      (W(fun (_,w) -> if is_eq w then
        REWRITE_TAC[rstep;READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE] THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
        ASM_REWRITE_TAC[MLDSA_X4_SQUEEZE_BLOCKS_STEP] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[]
        else DISCHARGE_MEMACCESS_INBOUNDS_TAC));
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`]]);;

let MLDSA_SHAKE128X4_SQUEEZE_LOOP  = assuming_proofs (fun () ->
  mldsa_rv32_squeezeblocks_x4_loop 168 0x4c2c);;

let MLDSA_SHAKE256X4_SQUEEZE_LOOP  = assuming_proofs (fun () ->
  mldsa_rv32_squeezeblocks_x4_loop 136 0x4d94);;
