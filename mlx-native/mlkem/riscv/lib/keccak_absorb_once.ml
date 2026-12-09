(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/keccak_absorb_state.ml";;
needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "spec/fips202/properties/keccak_fips202.ml";;
needs "lib/riscv/calls.ml";;
needs "lib/riscv/image_exec.ml";;
needs "lib/riscv/full.ml";;
needs "lib/riscv/image_memory.ml";;
needs "lib/riscv/image_lift.ml";;
needs "lib/riscv/keccak_xor.ml";;
needs "lib/layout.ml";;

module Rv32_keccak_absorb_once (Image : sig
  val image_def : thm
  val segment_def : thm
  val mc : thm
  val reads : thm
  val loaded : thm
  val got_memset : thm
  val xor_full : thm
  val permute_full : thm
end) = struct

let () =
  let entry = layout "mlk_keccak_absorb_once" in
  install_layout (map (fun (label,off) -> label,entry+off)
  ["absorb_clear_call",0x40; "absorb_header",0x44; "absorb_loop",0x48;
   "absorb_xor_block_call",0x5c; "absorb_xor_block_return",0x60; "absorb_permute_call",0x68;
   "absorb_permute_return",0x6c; "absorb_loop_test",0x74; "absorb_tail",0x78;
   "absorb_tail_copy",0x7c; "absorb_xor_tail_call",0x90; "absorb_pad_test",0x94;
   "absorb_pad_branch",0x98; "absorb_pad_combined",0x9c; "absorb_pad_jump",0xa0;
   "absorb_pad_domain",0xa4; "absorb_xor_domain_call",0xb8; "absorb_pad_terminal",0xbc;
   "absorb_pad_store",0xc4; "absorb_xor_final_call",0xdc; "absorb_restore",0xe0;
   "absorb_ret",0xfc]);;

let with_image =
  let fn = fst(strip_comb(lhs(snd(strip_forall(concl Image.image_def))))) in
  vsubst [fn,`image:num->num->num->num->(int32#byte list)list`;
          lhs(concl Image.segment_def),`segment:byte list`];;

let KECCAK_IMAGE_CALL_TAC ?rewrites = RV32_RESTORED_IMAGE_CALL_TAC Image.reads ?rewrites;;

let KECCAK_ABSORB_EXEC = RISCV_IMAGE_EXEC_RULE Image.segment_def (layout "load1")
  Image.mc (layout_range "mlk_keccak_absorb_once");;

(* One complete rate block. The following test decides whether execution
   returns to the block header or proceeds to the partial block and padding. *)
let RV32_KECCAK_ABSORB_BLOCK_STMT =
 (with_image `?f. !e st m r left (S:1600 word) D pc cp ms rb sp.
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 st /\
    0<r /\ r<=200 /\ r<=left /\ left<2 EXP 32 /\
    nonoverlapping (m,r) (st,200) /\
    PAIRWISE nonoverlapping [st,200; word_sub sp (word 288),288; word pc,libmlkem_size]
    ==> ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs) ((image:num->num->num->num->(int32#byte list)list) pc cp ms rb) /\
          read PC s = word(pc+absorb_loop) /\ read SP s = sp /\ read S0 s = st /\ read S1 s = word left /\
          read S3 s = word r /\ read S4 s = m /\ read (memory :> wbytes st) s = S /\
          read (memory :> bytes(m,r)) s = D /\ read events s = e)
     (\s. read PC s = word(if r<=left-r then pc+absorb_loop else pc+absorb_tail) /\
          read S1 s = word(left-r) /\ read S4 s = word_add m (word r) /\
          read (memory :> wbytes st) s = keccak_f1600(word_xor S (word D)) /\
          (?ev. read events s = APPEND ev e /\ ev = f st m r left pc sp /\
                memaccess_inbounds ev [m,r;st,200;word_sub sp (word 288),288;
                                       word(pc+rodata_mlk_KeccakF_RoundConstants),192]
                                      [st,200;word_sub sp (word 288),288]))
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S4] ,,
      MAYCHANGE [memory :> bytes(st,200); memory :> bytes(word_sub sp (word 288),288)])`);;

let RV32_ABSORB_BLOCK_TRACE =
 `\(st:int32) (m:int32) r left pc (sp:int32).
   CONS (EventJump((word(pc+absorb_loop_test):int32),word(if r<=left-r then pc+absorb_loop else pc+absorb_tail),(r<=left-r)))
    (APPEND (fperm st pc (word_sub sp (word 288)) (word(pc+absorb_permute_return):int32))
     (CONS (EventJump(word(pc+absorb_permute_call),word(pc+mlkem_keccakf1600_permute),T))
      (APPEND (fx st m 0 r pc (word(pc+absorb_xor_block_return):int32))
       [EventJump(word(pc+absorb_xor_block_call),word(pc+mlkem_keccakf1600_xor_bytes),T)])))`;;

let RV32_ABSORB_BLOCK_INIT_TAC =
  let witness name th = let v,_ = dest_exists(concl th) in
    X_CHOOSE_THEN (mk_var(name,type_of v)) (LABEL_TAC name) th in
  witness "fx" Image.xor_full THEN
  witness "fperm" Image.permute_full THEN
  EXISTS_TAC RV32_ABSORB_BLOCK_TRACE THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[PAIRWISE; ALL; NONOVERLAPPING_CLAUSES; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP Image.loaded
    (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
  RISCV_TRACK_IMAGE_TAC Image.reads;;

let RV32_ABSORB_BLOCK_CALLS_TAC =
  let imports = [`pc:num`;`cp:num`;`ms:num`;`rb:num`] in
  RV32_IMAGE_STEPS_TAC KECCAK_ABSORB_EXEC (1--5) THEN
  RV32_JALR_STEP_TAC KECCAK_ABSORB_EXEC `word(pc+mlkem_keccakf1600_xor_bytes):int32` 6 THEN
  USE_THEN "fx" (fun th -> KECCAK_IMAGE_CALL_TAC ~rewrites:[ADD_CLAUSES; MULT_CLAUSES; EXP; WORD_ADD_0] KECCAK_ABSORB_EXEC th
    ([`read events s`; `st:int32`; `m:int32`; `0`; `r:num`; `S:1600 word`; `D:num`] @ imports @ [`read RA s`]) 7) THEN
  RV32_IMAGE_STEPS_TAC KECCAK_ABSORB_EXEC [8;9] THEN
  RV32_JALR_STEP_TAC KECCAK_ABSORB_EXEC `word(pc+mlkem_keccakf1600_permute):int32` 10 THEN
  USE_THEN "fperm" (fun th -> KECCAK_IMAGE_CALL_TAC KECCAK_ABSORB_EXEC th
    ([`read events s`; `st:int32`; `word_xor (S:1600 word) (word D)`] @ imports @ [`sp:int32`; `read RA s`]) 11) THEN
  RV32_IMAGE_STEPS_TAC KECCAK_ABSORB_EXEC (12--14) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let RV32_ABSORB_BLOCK_END_TAC =
  SUBGOAL_THEN `word_sub (word left) (word r):int32 = word(left-r)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[WORD_SUB]; ALL_TAC] THEN
  ASM_SIMP_TAC[ VAL_WORD_EQ; DIMINDEX_32; GE;
               ARITH_RULE `r<=200 ==> r<2 EXP 32`;
               ARITH_RULE `left<2 EXP 32 ==> left-r<2 EXP 32`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts b)))) THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;;

let RV32_KECCAK_ABSORB_BLOCK = prove
 (RV32_KECCAK_ABSORB_BLOCK_STMT,
  RV32_ABSORB_BLOCK_INIT_TAC THEN RV32_ABSORB_BLOCK_CALLS_TAC THEN RV32_ABSORB_BLOCK_END_TAC);;
(* From the loop exit to the first restore. The suffix is shorter than
   the rate. At the last byte of the rate the two padding bytes coincide. *)
let rv32_absorb_tail = new_definition
 `rv32_absorb_tail (S:1600 word) D t r p =
    let B = word_xor S (word D) in
    if t=r-1 then word_xor B (word(2 EXP (8*t)*(p+128)))
    else word_xor (word_xor B (word(2 EXP (8*t)*p))) (word(2 EXP (8*(r-1))*128))`;;

let RV32_KECCAK_ABSORB_TAIL_STMT =
 (with_image `?f. !e st m r t p (S:1600 word) D pc cp ms rb sp.
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 4 st /\
    t<r /\ r<=200 /\ p<128 /\ nonoverlapping (m,t) (st,200) /\
    PAIRWISE nonoverlapping [st,200;word_add sp (word 7),1;word pc,libmlkem_size]
    ==> ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs) ((image:num->num->num->num->(int32#byte list)list) pc cp ms rb) /\
          read PC s = word(pc+absorb_tail) /\ read SP s = sp /\ read S0 s = st /\ read S1 s = word t /\
          read S2 s = word p /\ read S3 s = word r /\ read S4 s = m /\
          read (memory :> bytes8(word_add sp (word 7))) s = word p /\ read (memory :> wbytes st) s = S /\
          read (memory :> bytes(m,t)) s = D /\ read events s = e)
     (\s. read PC s = word(pc+absorb_restore) /\ read (memory :> wbytes st) s = rv32_absorb_tail S D t r p /\
          (?ev. read events s = APPEND ev e /\ ev = f st m r t pc sp /\
                memaccess_inbounds ev [m,t;st,200;word_add sp (word 7),1] [st,200;word_add sp (word 7),1]))
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S3] ,,
      MAYCHANGE [memory :> bytes(st,200);memory :> bytes(word_add sp (word 7),1)])`);;

let RV32_ABSORB_TAIL_TRACE =
 `\(st:int32) (m:int32) r t pc (sp:int32).
    let b = word_add sp (word 7) in
    let front = if t=0 then [EventJump((word(pc+absorb_tail):int32),word(pc+absorb_pad_test),T)]
      else APPEND (fx st m 0 t pc (word(pc+absorb_pad_test):int32))
       [EventJump(word(pc+absorb_xor_tail_call),word(pc+mlkem_keccakf1600_xor_bytes),T);
        EventJump(word(pc+absorb_tail),word(pc+absorb_tail_copy),F)] in
    let pad = if t=r-1 then
       [EventJump((word(pc+absorb_pad_jump):int32),word(pc+absorb_pad_store),T);
        EventJump(word(pc+absorb_pad_branch),word(pc+absorb_pad_combined),F)]
      else APPEND (fx st b t 1 pc (word(pc+absorb_pad_terminal):int32))
       [EventJump(word(pc+absorb_xor_domain_call),word(pc+mlkem_keccakf1600_xor_bytes),T);
        EventJump(word(pc+absorb_pad_branch),word(pc+absorb_pad_domain),T)] in
    APPEND (fx st b (r-1) 1 pc (word(pc+absorb_restore):int32))
     (CONS (EventJump(word(pc+absorb_xor_final_call),word(pc+mlkem_keccakf1600_xor_bytes),T))
      (CONS (EventStore(b,1)) (APPEND pad front)))`;;

let RV32_ABSORB_TAIL_INIT_TAC =
  let th = Image.xor_full in
  let fv,_ = dest_exists(concl th) in
  X_CHOOSE_THEN (mk_var("fx",type_of fv)) (LABEL_TAC "fx") th THEN
  EXISTS_TAC RV32_ABSORB_TAIL_TRACE THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[PAIRWISE; ALL; NONOVERLAPPING_CLAUSES; MAYCHANGE_REGS_PERMITTED_BY_ABI;
              LET_DEF; LET_END_DEF; rv32_absorb_tail; KECCAK_READ_STATE] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP Image.loaded
    (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
  RISCV_TRACK_IMAGE_TAC Image.reads THEN
  SUBGOAL_THEN `(word t:int32 = word 0 <=> t=0) /\
                word_add (word r) (word 4294967295):int32 = word(r-1) /\
                (word t:int32 = word(r-1) <=> t=r-1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL
     [SUBGOAL_THEN `1<=r` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[WORD_SUB; WORD_RULE `word_sub x y:int32 = word_add x (word_neg y)`] THEN CONV_TAC WORD_REDUCE_CONV];
      ALL_TAC]] THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `t<r /\ r<=200 ==> t<2 EXP 32`;
                        ARITH_RULE `r<=200 ==> r-1<2 EXP 32`];
    ALL_TAC];;


let RV32_ABSORB_BYTE_NUM = prove
 (`!a s:riscvstate. read (memory :> bytes(a,1)) s = val(read (memory :> bytes8 a) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BYTES8]);;
let RV32_ABSORB_OR_BYTE = prove
 (`!p. p<128 ==> word_zx (word_or (word p:int32) (word 4294967168)):byte = word(p+128)`,
  REPEAT STRIP_TAC THEN MP_TAC (SPEC `word p:int32` (BITBLAST_RULE
   `!x:int32. word_ult x (word 128) ==> word_zx (word_or x (word 4294967168)):byte =
            word_zx(word_add x (word 128))`)) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD; WORD_ZX_WORD; DIMINDEX_32; word_ult; relational2; VAL_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT; ARITH_RULE `p<128 ==> p<4294967296 /\ p+128<4294967296`]);;
let RV32_ABSORB_TAIL_XOR_TAC off len src bytes s_word n =
  USE_THEN "fx" (fun th -> KECCAK_IMAGE_CALL_TAC
    ~rewrites:[ADD_CLAUSES; MULT_CLAUSES; EXP; WORD_ADD_0; KECCAK_READ_STATE] KECCAK_ABSORB_EXEC th
    [`read events s`; `st:int32`;src;off;len;s_word;bytes;`pc:num`;`cp:num`;`ms:num`;`rb:num`;`read RA s`] n);;
let RV32_ABSORB_STACK_BYTE_TAC s n =
  SUBGOAL_THEN (vsubst [s,`s:riscvstate`;n,`n:num`]
   `read (memory :> bytes(word_add sp (word 7),1)) s = n`) ASSUME_TAC THENL
   [REWRITE_TAC[RV32_ABSORB_BYTE_NUM] THEN ASM_SIMP_TAC[RV32_ABSORB_OR_BYTE; WORD_ZX_WORD; DIMINDEX_32] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT; ARITH_RULE `p<128 ==> p+128<256 /\ p<256 /\ 128<256`;
       ARITH_RULE `128<256`]; ALL_TAC];;
let RV32_ABSORB_TAIL_FIRST_TAC empty =
  if empty then
    SUBGOAL_THEN `D=0` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `D:num` then
        ACCEPT_TAC(SYM (REWRITE_RULE[ASSUME `t=0`; READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] th)) else failwith "data"); ALL_TAC]
  else
    RV32_IMAGE_STEPS_TAC KECCAK_ABSORB_EXEC (2--6) THEN
    RV32_JALR_STEP_TAC KECCAK_ABSORB_EXEC `word(pc+mlkem_keccakf1600_xor_bytes):int32` 7 THEN
    RV32_ABSORB_TAIL_XOR_TAC `0` `t:num` `m:int32` `D:num` `S:1600 word` 8;;

let RV32_ABSORB_GUARD_TAC empty same =
  let z = if empty then `0` else `t:num` in
  let eqtm = vsubst [z,`z:num`] `word z:int32 = word(r-1)` in
  SUBGOAL_THEN (if same then eqtm else mk_neg eqtm) (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[if same then EQT_INTRO th else EQF_INTRO th])) THENL
   [ASM_MESON_TAC[]; ALL_TAC];;

let RV32_ABSORB_PAD_TAC empty same =
  let src = `word_add sp (word 7):int32` in
  let s0 = if empty then `S:1600 word` else `word_xor (S:1600 word) (word D)` in
  let off = if empty then `0` else `t:num` in
  let spad = vsubst [s0,`B:1600 word`;off,`j:num`]
      `word_xor (B:1600 word) (word(2 EXP (8*j)*p))` in
  RV32_ABSORB_GUARD_TAC empty same THEN
  (if empty && same then SUBGOAL_THEN `r-1=0` SUBST_ALL_TAC THENL [ASM_ARITH_TAC;ALL_TAC]
   else if empty then SUBGOAL_THEN `~(0=r-1)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC]
   else ALL_TAC) THEN
  SUBGOAL_THEN (vsubst [off,`j:num`] `j+1<=200`) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `(r-1)+1<=200` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  (if same then RV32_IMAGE_STEPS_TAC KECCAK_ABSORB_EXEC [11;12] else
     RV32_IMAGE_STEPS_TAC KECCAK_ABSORB_EXEC (11--15) THEN
     RV32_JALR_STEP_TAC KECCAK_ABSORB_EXEC `word(pc+mlkem_keccakf1600_xor_bytes):int32` 16 THEN
     RV32_ABSORB_STACK_BYTE_TAC `s16:riscvstate` `p:num` THEN
     RV32_ABSORB_TAIL_XOR_TAC off `1` src `p:num` s0 17 THEN
     RV32_IMAGE_STEPS_TAC KECCAK_ABSORB_EXEC [18;19]) THEN
  RV32_IMAGE_STEPS_TAC KECCAK_ABSORB_EXEC (21--26) THEN
  RV32_JALR_STEP_TAC KECCAK_ABSORB_EXEC `word(pc+mlkem_keccakf1600_xor_bytes):int32` 27 THEN
  RV32_ABSORB_STACK_BYTE_TAC `s27:riscvstate` (if same then `p+128` else `128`) THEN
  RV32_ABSORB_TAIL_XOR_TAC (if empty && same then `0` else `r-1`) `1` src
       (if same then `p+128` else `128`) (if same then s0 else spad) 28 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_0; MULT_CLAUSES; EXP; ADD_CLAUSES] THEN
  W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts b)))) THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;;

let RV32_KECCAK_ABSORB_TAIL = prove
 (RV32_KECCAK_ABSORB_TAIL_STMT,
  let branch empty = RV32_ABSORB_TAIL_FIRST_TAC empty THEN ASM_CASES_TAC `t=r-1` THEN
    RV32_IMAGE_STEPS_TAC KECCAK_ABSORB_EXEC [9;10] THENL
     [RV32_ABSORB_PAD_TAC empty true; RV32_ABSORB_PAD_TAC empty false] in
  RV32_ABSORB_TAIL_INIT_TAC THEN
  SUBGOAL_THEN `t<=200` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `t=0` THEN RV32_IMAGE_STEPS_TAC KECCAK_ABSORB_EXEC [1] THENL
   [branch true; branch false]);;
let rv32_absorb_blocks = define
 `rv32_absorb_blocks r M (S:1600 word) 0 = S /\
  rv32_absorb_blocks r M S (SUC i) = keccak_f1600
   (word_xor (rv32_absorb_blocks r M S i) (word(M DIV 2 EXP (8*(r*i)) MOD 2 EXP (8*r))))`;;

let RV32_ABSORB_SLICE = prove
 (`!a:int32 n x k l s:riscvstate. read (memory :> bytes(a,n)) s=x /\ k+l<=n ==>
     read (memory :> bytes(word_add a (word k),l)) s = (x DIV 2 EXP (8*k)) MOD 2 EXP (8*l)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let RV32_ABSORB_DIVISION = prove
 (`!n r. 0<r ==> r*(n DIV r) + n MOD r = n /\ n MOD r < r /\
                   (n DIV r=0 <=> n<r)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`n:num`;`r:num`] DIVISION) THEN
  ASM_SIMP_TAC[ARITH_RULE `0<r ==> ~(r=0)`; DIV_EQ_0] THEN ARITH_TAC);;

let RV32_KECCAK_ABSORB_CORE_STMT =
 (with_image `?f. !e st m r n p (S:1600 word) M pc cp ms rb sp.
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 st /\
    0<r /\ r<=200 /\ n<2 EXP 32 /\ p<128 /\
    PAIRWISE nonoverlapping [st,200;m,n;word_sub sp (word 288),288;word_add sp (word 7),1] /\
    ALL (nonoverlapping (word pc,libmlkem_size)) [st,200;word_sub sp (word 288),288;word_add sp (word 7),1]
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc+load1)) (segment:byte list) /\
          read PC s = word(pc+absorb_header) /\
          ALL (\(a,bs). bytes_loaded s a bs) ((image:num->num->num->num->(int32#byte list)list) pc cp ms rb) /\
          read SP s = sp /\ read S0 s = st /\ read S1 s = word n /\
          read S2 s = word p /\ read S3 s = word r /\ read S4 s = m /\
          read (memory :> bytes8(word_add sp (word 7))) s = word p /\ read (memory :> wbytes st) s = S /\
          read (memory :> bytes(m,n)) s = M /\ read events s = e)
     (\s. read PC s = word(pc+absorb_restore) /\ read (memory :> wbytes st) s =
          rv32_absorb_tail (rv32_absorb_blocks r M S (n DIV r))
              (M DIV 2 EXP (8*(r*(n DIV r))) MOD 2 EXP (8*(n MOD r))) (n MOD r) r p /\
          (?ev. read events s = APPEND ev e /\ ev = f st m r n pc sp /\
                memaccess_inbounds ev [m,n;st,200;word_sub sp (word 288),288;word_add sp (word 7),1;
                                       word(pc+rodata_mlk_KeccakF_RoundConstants),192]
                                      [st,200;word_sub sp (word 288),288;word_add sp (word 7),1]))
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S3;S4] ,,
      MAYCHANGE [memory :> bytes(st,200);memory :> bytes(word_sub sp (word 288),288);
                 memory :> bytes(word_add sp (word 7),1)])`);;

let rv32_absorb_iter_trace = new_definition
 `rv32_absorb_iter_trace fb st m r n pc (sp:int32) i =
    fb (st:int32) (word_add m (word(r*i)):int32) r (n-r*i) (pc:num) sp : (32 address_uarch_event)list`;;
let rv32_absorb_before_tail = new_definition
 `rv32_absorb_before_tail fb st m r n pc sp i =
   APPEND (ENUMERATEL i (rv32_absorb_iter_trace fb st m r n pc sp))
    [EventJump((word(pc+absorb_header):int32),word(if n<r then pc+absorb_tail else pc+absorb_loop),(n<r))]`;;

let RV32_ABSORB_CORE_TRACE =
 `\(st:int32) (m:int32) r n pc (sp:int32).
    APPEND (ft st (word_add m (word(r*(n DIV r))):int32) r (n MOD r) pc sp)
           (rv32_absorb_before_tail fb st m r n pc sp (n DIV r))`;;

let RV32_ABSORB_INV =
 (with_image `\i s. ALL (\(a,bs). bytes_loaded s a bs) ((image:num->num->num->num->(int32#byte list)list) pc cp ms rb) /\
         read SP s=sp /\ read S0 s=st /\ read S1 s=word(n-r*i) /\ read S2 s=word p /\ read S3 s=word r /\
         read S4 s=word_add m (word(r*i)) /\ read (memory :> bytes8(word_add sp (word 7))) s=word p /\
         read (memory :> wbytes st) s=rv32_absorb_blocks r M S i /\ read (memory :> bytes(m,n)) s=M /\
         read events s=APPEND (rv32_absorb_before_tail fb st m r n pc sp i) e /\
         memaccess_inbounds (rv32_absorb_before_tail fb st m r n pc sp i)
            [m,n;st,200;word_sub sp (word 288),288;word_add sp (word 7),1;word(pc+rodata_mlk_KeccakF_RoundConstants),192]
            [st,200;word_sub sp (word 288),288;word_add sp (word 7),1]`);;

let RV32_ABSORB_CORE_INIT_TAC =
  let choose name th = let v,_ = dest_exists(concl th) in
    X_CHOOSE_THEN (mk_var(name,type_of v)) (LABEL_TAC name) th in
  choose "fb" RV32_KECCAK_ABSORB_BLOCK THEN choose "ft" RV32_KECCAK_ABSORB_TAIL THEN
  EXISTS_TAC RV32_ABSORB_CORE_TRACE THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[PAIRWISE; ALL; NONOVERLAPPING_CLAUSES; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`;`r:num`] RV32_ABSORB_DIVISION) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `q=n DIV r` THEN ABBREV_TAC `t=n MOD r` THEN
  ASM_CASES_TAC `q=0`;;


let RV32_ABSORB_HEADER_TAC short =
  SUBGOAL_THEN (if short then `n<r` else `~(n<r)`) ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN RISCV_TRACK_IMAGE_TAC Image.reads THEN
  RV32_IMAGE_STEPS_TAC KECCAK_ABSORB_EXEC [1] THEN
  RISCV_RESTORE_IMAGE_TAC Image.reads `s1:riscvstate` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[rv32_absorb_before_tail; rv32_absorb_blocks; ENUMERATEL;
    APPEND; WORD_ADD_0; MULT_CLAUSES; SUB_0] THEN
  ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_32; ARITH_RULE `r<=200 ==> r<2 EXP 32`] THEN
  DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;;

let RV32_ABSORB_LOOP_COND = prove
 (`!n r i. 0<r /\ r*i+r<=n ==> (r<=n-r*i-r <=> i+1<n DIV r)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ARITH_RULE `i+1<q <=> i+2<=q`; LE_RDIV_EQ;
    ARITH_RULE `0<r ==> ~(r=0)`] THEN ASM_ARITH_TAC);;

let RV32_ABSORB_TRACE_STEP = prove
 (`!fb st m r n pc sp i. rv32_absorb_before_tail fb st m r n pc sp (i+1) =
    APPEND (fb st (word_add m (word(r*i))) r (n-r*i) pc sp)
           (rv32_absorb_before_tail fb st m r n pc sp i)`,
  REWRITE_TAC[rv32_absorb_before_tail; ENUMERATEL_ADD1; rv32_absorb_iter_trace; GSYM APPEND_ASSOC]);;

let RV32_ABSORB_CORE_STEP_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  RISCV_TRACK_IMAGE_TAC Image.reads THEN
  SUBGOAL_THEN `r*i+r<=n` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `r*q:num` THEN CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `r*i+r = r*(i+1)`; LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `r<=n-r*i /\ n-r*i<2 EXP 32` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`m:int32`;`n:num`;`M:num`;`r*i:num`;`r:num`;`s0:riscvstate`] RV32_ABSORB_SLICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "fb" (fun th -> KECCAK_IMAGE_CALL_TAC KECCAK_ABSORB_EXEC th
   [`read events s`;`st:int32`;`word_add m (word(r*i)):int32`;`r:num`;`n-r*i:num`;
    `rv32_absorb_blocks r M S i`;`M DIV 2 EXP (8*(r*i)) MOD 2 EXP (8*r)`;
    `pc:num`;`cp:num`;`ms:num`;`rb:num`;`sp:int32`] 1) THEN
  RISCV_RESTORE_IMAGE_TAC Image.reads `s1:riscvstate` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(r<=n-r*i-r <=> i+1<q)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`;`r:num`;`i:num`] RV32_ABSORB_LOOP_COND) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `n-r*i-r = n-r*(i+1)`;
      WORD_RULE `word_add (word_add m (word(r*i))) (word r):int32 = word_add m (word(r*(i+1)))`;
      RV32_ABSORB_TRACE_STEP; REWRITE_RULE[ADD1] (CONJUNCT2 rv32_absorb_blocks);
      GSYM APPEND_ASSOC; APPEND] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;;

let RV32_ABSORB_CORE_TAIL_TAC =
  TRY(UNDISCH_THEN `q=0` (K ALL_TAC)) THEN
  ENSURES_INIT_TAC "s0" THEN RISCV_TRACK_IMAGE_TAC Image.reads THEN
  SUBGOAL_THEN `n-r*q=t` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`m:int32`;`n:num`;`M:num`;`r*q:num`;`t:num`;`s0:riscvstate`] RV32_ABSORB_SLICE) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  USE_THEN "ft" (fun th -> KECCAK_IMAGE_CALL_TAC KECCAK_ABSORB_EXEC th
   [`read events s`;`st:int32`;`word_add m (word(r*q)):int32`;`r:num`;`t:num`;`p:num`;
    `rv32_absorb_blocks r M S q`;`(M DIV 2 EXP (8*(r*q))) MOD 2 EXP (8*t)`;
    `pc:num`;`cp:num`;`ms:num`;`rb:num`;`sp:int32`] 1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts b)))) THEN
  REWRITE_TAC[GSYM APPEND_ASSOC] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;;

let RV32_KECCAK_ABSORB_CORE = prove
 (RV32_KECCAK_ABSORB_CORE_STMT,
  RV32_ABSORB_CORE_INIT_TAC THENL
   [ENSURES_SEQUENCE_TAC `pc+absorb_tail` (rhs(concl(BETA_CONV(mk_comb(RV32_ABSORB_INV,`q:num`))))) THEN
    CONJ_TAC THENL [RV32_ABSORB_HEADER_TAC true;RV32_ABSORB_CORE_TAIL_TAC];
    ENSURES_WHILE_UP2_TAC `q:num` `pc+absorb_loop` `pc+absorb_tail` RV32_ABSORB_INV THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;RV32_ABSORB_HEADER_TAC false;RV32_ABSORB_CORE_STEP_TAC;RV32_ABSORB_CORE_TAIL_TAC]]);;

let RV32_ABSORB_PADDED_BLOCKS = prove
 (`!i r n M pad. r*i<=n ==>
     rv32_absorb_blocks r M (word 0) i = keccak_absorb r (M+2 EXP (8*n)*pad) i`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[rv32_absorb_blocks;keccak_absorb];ALL_TAC] THEN
  REWRITE_TAC[rv32_absorb_blocks;keccak_absorb; ADD1] THEN DISCH_TAC THEN
  SUBGOAL_THEN `r*i<=n` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[KECCAK_BLOCK_FULL]);;

let RV32_ABSORB_PADDED_TAIL = prove
 (`!B:1600 word D t r p. t<r /\ p<128 /\ D<2 EXP (8*t) ==>
    rv32_absorb_tail B D t r p =
     word_xor B (word(D + 2 EXP (8*t) *
            (if t=r-1 then p+128 else p+2 EXP (8*(r-t-1))*128)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rv32_absorb_tail;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM WORD_XOR_ASSOC] THEN AP_TERM_TAC THENL
   [MATCH_MP_TAC WORD_XOR_DISJOINT_ADD THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `8*(r-1)=8*t+8*(r-t-1)` SUBST1_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`2 EXP (8*t)*p`;`128`;`8*t+8*(r-t-1)`]
      (INST_TYPE [`:1600`,`:N`] WORD_XOR_DISJOINT_ADD)) THEN
  REWRITE_TAC[EXP_ADD] THEN ANTS_TAC THENL
   [REWRITE_TAC[LT_MULT_LCANCEL;EXP_EQ_0;ARITH_EQ] THEN TRANS_TAC LTE_TRANS `2 EXP 8` THEN
    CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC];
    REWRITE_TAC[GSYM MULT_ASSOC] THEN DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM LEFT_ADD_DISTRIB] THEN MATCH_MP_TAC WORD_XOR_DISJOINT_ADD THEN ASM_REWRITE_TAC[]);;

let RV32_ABSORB_FIPS = prove
 (`!r n p M. 0<r /\ p<128 /\ M<2 EXP (8*n) ==>
    rv32_absorb_tail (rv32_absorb_blocks r M (word 0) (n DIV r))
        (M DIV 2 EXP (8*(r*(n DIV r))) MOD 2 EXP (8*(n MOD r))) (n MOD r) r p =
    keccak_absorb_once_state r p n M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[keccak_absorb_once_state;LET_DEF;LET_END_DEF] THEN
  MP_TAC(SPECL [`n:num`;`r:num`] RV32_ABSORB_DIVISION) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `r*(n DIV r)<=n` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `M DIV 2 EXP (8*(r*(n DIV r))) < 2 EXP (8*(n MOD r))` ASSUME_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ; GSYM EXP_ADD] THEN
    ASM_REWRITE_TAC[GSYM LEFT_ADD_DISTRIB; ADD_SYM] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT;RV32_ABSORB_PADDED_TAIL;KECCAK_BLOCK_LAST;KECCAK_PAD_BOUND] THEN
  MP_TAC(SPECL [`n DIV r`;`r:num`;`n:num`;`M:num`;`num_of_bytelist(keccak_pad r p n)`]
        RV32_ABSORB_PADDED_BLOCKS) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[KECCAK_PAD_NUM]);;

let RV32_ABSORB_ZERO = prove
 (`!n st s:riscvstate. (!i. i<n ==> read (memory :> bytes8(word_add st (word i))) s=word 0) ==>
      read (memory :> bytes(st,n)) s=0`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL [REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL];ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[ADD1;READ_MEMORY_BYTES_SNOC] THEN
  ASM_SIMP_TAC[LT_SUC_LE; LE_REFL; ARITH_RULE `n<SUC n`;VAL_WORD_0;MULT_CLAUSES;ADD_CLAUSES] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[ARITH_RULE `i<n ==> i<SUC n`]);;

let RV32_ABSORB_TRACE =
 `\(st:int32) (r:num) (m:int32) (n:num) (p:num) pc (lo:int32) (ra:int32).
    APPEND [EventJump(word(pc+absorb_ret),ra,T);
            EventLoad(word_add lo (word 296),4);EventLoad(word_add lo (word 300),4);
            EventLoad(word_add lo (word 304),4);EventLoad(word_add lo (word 308),4);
            EventLoad(word_add lo (word 312),4);EventLoad(word_add lo (word 316),4)]
     (APPEND (fcore st m r n pc (word_add lo (word 288)))
      (APPEND (fclear pc st (word 0:int32) (word 200:int32) (word(pc+absorb_header):int32))
       [EventJump(word(pc+absorb_clear_call),word(pc+plt_memset),T); EventStore(word_add lo (word 295),1);
        EventStore(word_add lo (word 296),4);EventStore(word_add lo (word 300),4);
        EventStore(word_add lo (word 304),4);EventStore(word_add lo (word 308),4);
        EventStore(word_add lo (word 312),4);EventStore(word_add lo (word 316),4)]))`;;

let RV32_ABSORB_WRAPPER_INIT_TAC safe traced memset =
  let witness name th = let v,_=dest_exists(concl th) in
    X_CHOOSE_THEN (mk_var(name,type_of v)) (LABEL_TAC name) th in
  MAP_EVERY X_GEN_TAC [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] THEN DISCH_TAC THEN
  witness "fcore" RV32_KECCAK_ABSORB_CORE THEN
  FIRST_ASSUM(fun lib -> let th=MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] memset) lib in
    if traced then witness "fclear" th else LABEL_TAC "clear" th) THEN
  (if traced then EXISTS_TAC RV32_ABSORB_TRACE THEN X_GEN_TAC `e:(32 address_uarch_event)list` else ALL_TAC) THEN
  MAP_EVERY X_GEN_TAC ([`st:int32`;`r:num`;`m:int32`;`n:num`;`p:num`] @ (if safe then [] else [`M:num`]) @
      [`pc:num`;`cp:num`;`rb:num`]) THEN WORD_FORALL_OFFSET_TAC 320 THEN
  MAP_EVERY X_GEN_TAC [`lo:int32`;`ra:int32`] THEN
  REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;PAIRWISE;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun i -> ENSURES_PRESERVED_TAC ("saved"^string_of_int i)
     (parse_term("S"^string_of_int i))) (0--4) THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP Image.loaded
    (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
  RISCV_TRACK_IMAGE_TAC Image.reads THEN
  (if safe then ALL_TAC else SUBGOAL_THEN `M<2 EXP (8*n)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th)=`M:num` then SUBST1_TAC(SYM th)
      else failwith "message") THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]; ALL_TAC]) THEN
  RV32_IMAGE_STEPS_TAC KECCAK_ABSORB_EXEC (1--16) THEN
  RV32_JALR_STEP_TAC KECCAK_ABSORB_EXEC `word(pc+plt_memset):int32` 17 THEN
  RISCV_RESTORE_IMAGE_TAC Image.reads `s17:riscvstate` THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(REWRITE_RULE[WORD_VAL] (MATCH_MP Image.got_memset th))) THEN
  USE_THEN (if traced then "fclear" else "clear") (fun th ->
   MP_TAC(SPECL ((if traced then [`read events s17`] else []) @
         [`pc:num`;`st:int32`;`word 0:int32`;`word 200:int32`;`word(pc+absorb_header):int32`]) th)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC (LAND_CONV WORD_REDUCE_CONV) THEN
    RISCV_BIGSTEP_TAC KECCAK_ABSORB_EXEC "s18" THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC]];;
let RV32_ABSORB_WRAPPER_BODY_TAC safe =
  (if safe then ALL_TAC else
   SUBGOAL_THEN `read (memory :> wbytes st) s18 = (word 0:1600 word)` ASSUME_TAC THENL
    [REWRITE_TAC[KECCAK_READ_STATE; VAL_WORD_0] THEN MATCH_MP_TAC RV32_ABSORB_ZERO THEN
     ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  USE_THEN "fcore" (fun th -> KECCAK_IMAGE_CALL_TAC
    ~rewrites:[WORD_RULE `word_sub (word_add lo (word 288)) (word 288):int32 = lo`;
               WORD_RULE `word_add (word_add lo (word 288)) (word 7):int32 = word_add lo (word 295)`]
    KECCAK_ABSORB_EXEC th [`read events s`;`st:int32`;`m:int32`;`r:num`;`n:num`;`p:num`;
      (if safe then `read (memory :> wbytes st) s:1600 word` else `word 0:1600 word`);
      (if safe then `read (memory :> bytes(m,n)) s` else `M:num`);`pc:num`;`cp:num`;`val(mf:int32)`;`rb:num`;
      `word_add lo (word 288):int32`] 19) THENL
   [REWRITE_TAC[WORD_ZX_WORD;DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT; ARITH_RULE `p<128 ==> p<2 EXP 32`];ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC KECCAK_ABSORB_EXEC (20--27) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[RV32_ABSORB_FIPS];;

let RV32_ABSORB_WRAPPER_TRACE_TAC =
  W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts b)))) THEN
  REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;;
end;;
