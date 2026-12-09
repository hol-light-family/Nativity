(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/keccak_short_padding.ml";;
needs "lib/riscv/steps.ml";;
needs "lib/riscv/calls.ml";;
needs "lib/riscv/full.ml";;

(* Matrix expansion and noise both absorb a short, nonempty input. The
   domain byte and the terminal bit occupy separate positions in the block. *)
let rv32_keccak_x4_absorb_short_rule ?(short_frame=false) segment exec xor rate len =
  let num = mk_small_numeral in
  let depth,saved,first,second,third,ret =
    if short_frame then 32,3,18,29,41,48 else 48,7,29,41,54,65 in
  let sizes = vsubst[num depth,`depth:num`;num rate,`rate:num`;num len,`len:num`;num(rate-1),`last:num`;
                     num(8*len),`bits:num`;num(8*(rate-1)),`lastbits:num`] in
  let bit_sizes = EQT_ELIM(NUM_REDUCE_CONV (sizes `8*len=bits /\ 8*last=lastbits`)) in
  let padding=rv32_keccak_short_padding rate len in
  let all f = map f (0--3) in
  let d j = mk_var("d"^string_of_int j,`:int32`) in
  let a j = if j=0 then `a:int32` else vsubst[mk_small_numeral(200*j),`n:num`] `word_add a (word n):int32` in
  let m j = mk_comb(`m:num->num`,mk_small_numeral j) in
  let data j = vsubst[a j,`p:int32`;d j,`d:int32`;m j,`v:num`] in
  let ds = mk_list(all(fun j->mk_pair(d j,num len)),`:int32#num`) in
  let at tm = sizes(vsubst[ds,`ds:(int32#num)list`] tm) in
  let writes = sizes `[(a:int32),800; word_sub sp (word depth),depth]` in
  let req = at `aligned 4 (word pc:int32) /\ aligned 16 (sp:int32) /\ aligned 4 (ra:int32) /\
                PAIRWISE nonoverlapping [(a:int32),800;word_sub sp (word depth),depth;word(pc+load1),load1_size] /\
                ALLPAIRS nonoverlapping [(a:int32),800;word_sub sp (word depth),depth] ds` in
  let args = mk_list([`a:int32`;sizes `word rate:int32`] @ all d @ [sizes `word len:int32`],`:int32`) in
  let pred l = mk_abs(`s:riscvstate`,list_mk_conj l) in
  let pre = pred([vsubst[segment,`segment:byte list`] `aligned_bytes_loaded s (word(pc+load1)) segment`;
     `read PC s=word(pc+mlk_keccak_absorb_once_x4)`;`read SP s=sp`;`read RA s=ra`;
     vsubst[args,`args:int32 list`] `C_ARGUMENTS args s`;`read events s=e`] @
     all(fun j->data j (sizes `read(memory :> bytes(p:int32,200)) s=0 /\ read(memory :> bytes(d:int32,len)) s=v`))) in
  let public = [`a:int32`] @ all d @ [`pc:num`;sizes `word_sub sp (word depth):int32`;`ra:int32`] in
  let f = mk_var("f",itlist mk_fun_ty (map type_of public) `:(32 address_uarch_event)list`) in
  let post = pred([`read PC s=ra`] @
    all(fun j->data j (sizes `read(memory :> bytes(p:int32,200)) s=val(keccak_absorb_once_state rate 31 len v)`)) @
    [vsubst[list_mk_comb(f,public),`tr:(32 address_uarch_event)list`;writes,`ws:(int32#num)list`]
      (at `?es. read events s=APPEND es e /\ es=tr /\ memaccess_inbounds es (APPEND ds ws) ws`)]) in
  let intro = [`e:(32 address_uarch_event)list`;`a:int32`] @ all d @ [`m:num->num`;`pc:num`] in
  let stmt = mk_exists(f,list_mk_forall(intro@[`sp:int32`;`ra:int32`],
    mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;post;
       sizes `MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(a:int32,800);
                                                      memory :> bytes(word_sub sp (word depth):int32,depth)]`]))) in
  let target = `word(pc+mlkem_keccakf1600x4_xor_bytes):int32` in
  let norm = REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;WORD_XOR_0;VAL_WORD_0;
                          MULT_CLAUSES;EXP;READ_COMPONENT_COMPOSE] in
  let call n inputs x v off len =
    let s = mk_var("s"^string_of_int(n-1),`:riscvstate`) in
    MP_TAC(BETA_RULE(SPECL([mk_comb(`read events`,s);`a:int32`] @ inputs @
      [x;v;mk_small_numeral off;mk_small_numeral len;`pc:num`;mk_comb(`read RA`,s)]) xor)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;ARITH] THEN
      REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;WORD_XOR_0;VAL_WORD_0;MULT_CLAUSES;EXP;
      bit_sizes] THEN
    RISCV_BIGSTEP_TAC exec ("s"^string_of_int n) THEN
    TRY (CONV_TAC norm THEN ASM_REWRITE_TAC[READ_BYTES_BYTES8;GSYM READ_COMPONENT_COMPOSE] THEN
         CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) in
  let pad = replicate `word_add sp (word 15):int32` 4 in
  let step = RV32_IMAGE_STEPS_TAC exec and jump = RV32_JALR_STEP_TAC exec target in
  prove(stmt,W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN MAP_EVERY X_GEN_TAC intro THEN
    WORD_FORALL_OFFSET_TAC depth THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS;ALLPAIRS;PAIRWISE;ALL;APPEND;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY(fun j->ENSURES_PRESERVED_TAC ("saved"^string_of_int j) (parse_term("S"^string_of_int j))) (0--(saved-1)) THEN
    ENSURES_INIT_TAC "s0" THEN MAP_EVERY(fun j->
      SUBGOAL_THEN (data j (sizes `v<2 EXP bits`)) ASSUME_TAC THENL
       [MP_TAC(ISPECL [d j;num len;`read memory (s0:riscvstate)`] READ_BYTES_BOUND) THEN
        ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;bit_sizes];ALL_TAC]) (0--3) THEN
    step(1--(first-1)) THEN jump first THEN call (first+1) (all d) `\j:num. word 0:1600 word` `m:num->num` 0 len THEN
    step(first+2--(second-1)) THEN jump second THEN call (second+1) pad `\j. word((m:num->num) j):1600 word` `\j:num. 31` len 1 THEN
    step(second+2--(third-1)) THEN jump third THEN
    call (third+1) pad (sizes `\j. word_xor (word((m:num->num) j):1600 word) (word(2 EXP bits * 31))`)
      `\j:num. 128` (rate-1) 1 THEN
    step(third+2--ret) THEN ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[padding] THEN
    W(fun (_,w) -> let _,b=dest_exists w in
      EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
    REWRITE_TAC[APPEND_NIL;APPEND;GSYM APPEND_ASSOC] THEN CONJ_TAC THENL
     [UNIFY_REFL_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
