(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The theorems of the API functions in the form of the AArch64 builds.      *)
(*                                                                           *)
(* The proofs of the API functions of the RV32IM build give their results in *)
(* the form in which the simulation of the code states them (the "import"    *)
(* form, the theorems ..._IMPORT): the secret key and the messages as byte   *)
(* lists (skl, ml), the frame as several regions named by variables for the  *)
(* aligned buffers (buf, defined by a hypothesis), the events of SAFE as a   *)
(* function of the arguments that the simulation gives it, and some          *)
(* hypotheses and results in terms of the RV32 model (rv32_mldsa_mu,         *)
(* mldsa_verify44_ok, ...). The AArch64 builds state the same functions with *)
(* the inputs as the bytes read from memory (skb j, M, MU), one stack region *)
(* word_sub stackpointer (word N),N, the events as a function f_events of    *)
(* the public arguments, and the model of mldsa/model                         *)
(* (mldsa/arm/gcc12_O2/proofs/signature_internal_44_spec.ml, for example).   *)
(*                                                                           *)
(* The spec files of the RV32IM build state both, the AArch64 form with the  *)
(* differences that RV32 forces (see mldsa/riscv/README.md), and the proofs  *)
(* derive the AArch64 form from the import form with MLD_RV32_RESTATE_TAC:   *)
(*                                                                           *)
(*  - the variables of the import form are instantiated with terms in those  *)
(*    of the AArch64 form (skl := list_of_seq skb 2560, ml := bytelist_of_num *)
(*    mlen M, buf := the address of the buffer, ...);                        *)
(*  - the events of the import form are those of the AArch64 form for the    *)
(*    witness of f_events that the proof gives;                              *)
(*  - bounds such as M < 2 EXP (8 * mlen), which the AArch64 form leaves out *)
(*    since they follow from the precondition, are case splits, the other    *)
(*    case having an unsatisfiable precondition;                             *)
(*  - the hypotheses, the precondition and the frame of the import form      *)
(*    follow from those of the AArch64 form; the postcondition of the        *)
(*    AArch64 form follows from that of the import form by the lemmas that   *)
(*    each proof gives (MLD_RV32_POST_TAC).                                  *)
(*                                                                           *)
(* CORRECT and SAFE then follow from FULL as in the AArch64 builds           *)
(* (MLD_RV32_CORRECT_TAC and MLD_RV32_SAFE_TAC).                             *)
(* ========================================================================= *)

needs "lib/riscv/full.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mldsa/riscv/lib/mldsa_native.ml";;
needs "mldsa/model/mldsa_native_errors.ml";;
needs "mldsa/lib/mldsa_native_wrap.ml";;

(* ------------------------------------------------------------------------- *)
(* Byte strings in memory: as bytes and as a function of the index.          *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_DIVMOD_LEMMA = prove
 (`!B x y u v. x < B /\ y < B /\ x + B * u = y + B * v ==> x = y /\ u = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x + B * u) MOD B = (y + B * v) MOD B /\
                (x + B * u) DIV B = (y + B * v) DIV B` MP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(B = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; MOD_LT; DIV_LT; ADD_CLAUSES]);;

let MLD_RV32_NUM_OF_BYTELIST_APPEND = prove
 (`!l1 l2. num_of_bytelist (APPEND l1 l2) =
           num_of_bytelist l1 + 2 EXP (8 * LENGTH l1) * num_of_bytelist l2`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; num_of_bytelist; LENGTH; MULT_CLAUSES; EXP;
                  ADD_CLAUSES] THEN
  GEN_TAC THEN REWRITE_TAC[EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC NUM_RING);;

let MLD_RV32_READ_BYTES_OF_BYTES8 = prove
 (`!(a:int32) n (f:num->byte) (s:riscvstate).
        (!j. j < n ==> read(memory :> bytes8(word_add a (word j))) s = f j)
        ==> read(memory :> bytes(a,n)) s = num_of_bytelist(list_of_seq f n)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[list_of_seq; num_of_bytelist; READ_COMPONENT_COMPOSE;
                READ_BYTES_TRIVIAL];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ADD1; READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM ADD1; list_of_seq;
              MLD_RV32_NUM_OF_BYTELIST_APPEND; LENGTH_LIST_OF_SEQ] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:num->byte`; `s:riscvstate`]) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[num_of_bytelist; READ_MEMORY_BYTES_BYTES8; MULT_CLAUSES;
              ADD_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LT] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let MLD_RV32_BYTES8_OF_BYTES = prove
 (`!(a:int32) n (f:num->byte) (s:riscvstate).
        read(memory :> bytes(a,n)) s = num_of_bytelist(list_of_seq f n)
        ==> !j. j < n ==> read(memory :> bytes8(word_add a (word j))) s = f j`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT] THEN
  MAP_EVERY X_GEN_TAC [`f:num->byte`; `s:riscvstate`] THEN
  REWRITE_TAC[ADD1; READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM ADD1; list_of_seq;
              MLD_RV32_NUM_OF_BYTELIST_APPEND; LENGTH_LIST_OF_SEQ] THEN
  REWRITE_TAC[num_of_bytelist; READ_MEMORY_BYTES_BYTES8; MULT_CLAUSES;
              ADD_CLAUSES] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`2 EXP (8 * n)`;
                `read(memory :> bytes(a,n)) (s:riscvstate)`;
                `num_of_bytelist(list_of_seq (f:num->byte) n)`;
                `val(read(memory :> bytes8(word_add a (word n)))
                         (s:riscvstate))`;
                `val((f:num->byte) n)`] MLD_RV32_DIVMOD_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND];
      MP_TAC(ISPEC `list_of_seq (f:num->byte) n` NUM_OF_BYTELIST_BOUND) THEN
      REWRITE_TAC[LENGTH_LIST_OF_SEQ; EXP_MULT] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_EQ] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:num->byte`; `s:riscvstate`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let MLD_RV32_READ_BYTES_LT = prove
 (`!(a:int32) n x (s:riscvstate).
        read(memory :> bytes(a,n)) s = x ==> x < 2 EXP (8 * n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]);;

let MLD_RV32_BYTELIST_OF_NUM_INV = prove
 (`!n x. x < 2 EXP (8 * n) ==> num_of_bytelist(bytelist_of_num n x) = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM] THEN
  MATCH_MP_TAC MOD_LT THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let MLD_RV32_READ_BYTES_BYTELIST = prove
 (`!(a:int32) n x (s:riscvstate).
        read(memory :> bytes(a,n)) s = x
        ==> read(memory :> bytes(a,n)) s = num_of_bytelist(bytelist_of_num n x)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MLD_RV32_READ_BYTES_LT) THEN
  ASM_SIMP_TAC[MLD_RV32_BYTELIST_OF_NUM_INV]);;

let MLD_RV32_BYTELIST_OF_NUM_ADD = prove
 (`!m n x. bytelist_of_num (m + n) x =
           APPEND (bytelist_of_num m x) (bytelist_of_num n (x DIV 256 EXP m))`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; bytelist_of_num; APPEND; EXP; DIV_1] THEN
  REWRITE_TAC[DIV_DIV]);;

let MLD_RV32_SLICE_BYTELIST = prove
 (`!k n x. k <= n ==> mldsa_slice 0 k (bytelist_of_num n x) =
                      bytelist_of_num k x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[mldsa_slice; ADD_CLAUSES; MLD_RV32_BYTELIST_OF_NUM_ADD] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM LIST_OF_SEQ_EQ_SELF] THEN
  REWRITE_TAC[LENGTH_BYTELIST_OF_NUM] THEN MATCH_MP_TAC LIST_OF_SEQ_EQ THEN
  SIMP_TAC[EL_APPEND; LENGTH_BYTELIST_OF_NUM]);;

let MLD_RV32_NUM_OF_BYTELIST_ZERO = prove
 (`!n. num_of_bytelist(list_of_seq (\j. word 0:byte) n) = 0`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_of_seq; num_of_bytelist; MLD_RV32_NUM_OF_BYTELIST_APPEND;
                  VAL_WORD_0] THEN
  ARITH_TAC);;

let MLD_RV32_ZERO_BYTES8 = prove
 (`!(a:int32) n (s:riscvstate).
        read(memory :> bytes(a,n)) s = 0
        ==> !j. j < n ==> read(memory :> bytes8(word_add a (word j))) s =
                          word 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `n:num`; `\j:num. word 0:byte`; `s:riscvstate`]
         MLD_RV32_BYTES8_OF_BYTES) THEN
  ASM_REWRITE_TAC[MLD_RV32_NUM_OF_BYTELIST_ZERO]);;

let MLD_RV32_READ_BYTES_PREFIX = prove
 (`!(a:int32) n k x (s:riscvstate).
        read(memory :> bytes(a,n)) s = x /\ k <= n
        ==> read(memory :> bytes(a,k)) s = x MOD 2 EXP (8 * k)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let MLD_RV32_READ_BYTES_PREFIX_64 = prove
 (`!(a:int32) n x (s:riscvstate).
        read(memory :> bytes(a,n)) s = x /\ 64 <= n
        ==> read(memory :> bytes(a,64)) s = x MOD 2 EXP 512`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int32`; `n:num`; `64`; `x:num`; `s:riscvstate`]
         MLD_RV32_READ_BYTES_PREFIX) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* The inputs of the FIPS 204 theorems are byte lists l in memory, which the *)
(* import form reads as the bytes \i. EL i l, and the outcome of verifying   *)
(* is a 64-bit code, which the import form truncates to the return register. *)

let MLD_RV32_LIST_OF_SEQ_EL = prove
 (`!(l:A list) n. LENGTH l = n ==> list_of_seq (\i. EL i l) n = l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIST_EQ; LENGTH_LIST_OF_SEQ] THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ]);;

let MLD_RV32_BYTES8_OF_LIST = prove
 (`!(a:int32) n l (s:riscvstate).
        read(memory :> bytes(a,n)) s = num_of_bytelist l /\ LENGTH l = n
        ==> !j. j < n ==> read(memory :> bytes8(word_add a (word j))) s =
                          EL j l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `n:num`; `\i. EL i (l:byte list)`;
                 `s:riscvstate`] MLD_RV32_BYTES8_OF_BYTES) THEN
  ASM_SIMP_TAC[MLD_RV32_LIST_OF_SEQ_EL]);;

let MLD_RV32_BYTELIST_OF_LIST = prove
 (`!(l:byte list) n.
        LENGTH l = n ==> bytelist_of_num n (num_of_bytelist l) = l`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST]);;

let MLD_RV32_BYTELIST_PREFIX_64 = prove
 (`!l. 64 <= LENGTH l
       ==> bytelist_of_num 64 (num_of_bytelist l MOD 2 EXP 512) =
           mldsa_slice 0 64 l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP 512 = 256 EXP 64` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[BYTELIST_OF_NUM_MOD]] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
    [GSYM BYTELIST_OF_NUM_OF_BYTELIST] THEN
  ASM_SIMP_TAC[MLD_RV32_SLICE_BYTELIST]);;

let MLD_RV32_VERIFY_STATUS_ZX = prove
 (`!r. word_zx(word_zx(mld_verify_status r):int32):int64 =
       mld_verify_status r`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `r:mldsa_verify_result` (cases "mldsa_verify_result")) THEN
  REWRITE_TAC(mld_verify_status :: MLD_ERR_CONSTANTS) THEN
  CONV_TAC WORD_REDUCE_CONV);;

let MLD_RV32_NONOVERLAPPING_SHRINK = prove
 (`!(a:int32) b m m' n.
        (nonoverlapping (a,m) (b,n) \/ nonoverlapping (b,n) (a,m)) /\
        m' <= m
        ==> nonoverlapping (a,m') (b,n) /\ nonoverlapping (b,n) (a,m')`,
  REWRITE_TAC[nonoverlapping; nonoverlapping_modulo] THEN
  MESON_TAC[LTE_TRANS; CONG_SYM]);;

(* A region that does not overlap one of nonzero length is shorter than the
   address space: the import form states it for the lengths of the inputs. *)

let MLD_RV32_NONOVERLAPPING_LT = prove
 (`!(a:int32) m b n.
        nonoverlapping (a,m) (b,n) ==> 0 < m ==> n < 2 EXP 32`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nonoverlapping; DIMINDEX_32] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC(ISPECL [`2 EXP 32`; `val(a:int32)`; `m:num`; `val(b:int32)`;
                 `n:num`] NONOVERLAPPING_IMP_SMALL_2) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let MLD_RV32_NONOVERLAPPING_LT_SYM = prove
 (`!(a:int32) m b n.
        nonoverlapping (b,n) (a,m) ==> 0 < m ==> n < 2 EXP 32`,
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  REWRITE_TAC[MLD_RV32_NONOVERLAPPING_LT]);;

let MLD_RV32_SIZE_TAC =
  FIRST_ASSUM(fun th ->
    (MATCH_MP_TAC(MATCH_MP MLD_RV32_NONOVERLAPPING_LT th) ORELSE
     MATCH_MP_TAC(MATCH_MP MLD_RV32_NONOVERLAPPING_LT_SYM th)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The return codes. The functions return an int, a 32-bit register on RV32, *)
(* and the codes MLD_OK, MLD_ERR_... of mldsa/model/mldsa_native_errors.ml   *)
(* are 64-bit words, so the FIPS 204 theorems compare word_zx(C_RETURN s)    *)
(* with them.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_RET_ZX = prove
 (`(!x y:int32. word_zx x:int64 = word_zx y <=> x = y) /\
   (!x:int32. word_zx x:int64 = word 0 <=> x = word 0)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN BITBLAST_TAC);;

let MLD_RV32_RET_COND = prove
 (`!(x:int32) b (y:int64) z.
        word_zx x:int64 = (if b then y else z) <=>
        (if b then word_zx x:int64 = y else word_zx x = z)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let MLD_RV32_RET_CONV =
  REWRITE_CONV(MLD_RV32_RET_ZX :: MLD_RV32_RET_COND :: MLD_ERR_CONSTANTS) THENC
  WORD_REDUCE_CONV THENC REWRITE_CONV[];;

(* word_zx x = word n for a numeral n < 2 EXP 32 as x = word n. A code of
   a pair (MLD_ERR_..,0) in a branch of a condition is evaluated to such a
   numeral by MLD_RV32_RET_CONV before the case split on the condition. *)

let MLD_RV32_RET_LIT_CONV tm =
  match tm with
    Comb(Comb(Const("=",_),(Comb(Const("word_zx",_),x) as l)),
         (Comb(Const("word",_),k) as r))
      when type_of l = `:int64` && type_of x = `:int32` && is_numeral k &&
           dest_numeral k </ num_of_string "4294967296" ->
      let v = mk_var("x",`:int32`) in
      let th = prove
       (mk_forall(v,mk_iff(mk_eq(mk_comb(rator l,v),r),
                           mk_eq(v,mk_comb(`word:num->int32`,k)))),
        GEN_TAC THEN BITBLAST_TAC) in
      SPEC x th
  | _ -> failwith "MLD_RV32_RET_LIT_CONV";;

let MLD_RV32_RET_LIT_TAC =
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV MLD_RV32_RET_LIT_CONV));;

let MLD_RV32_RET_DISTINCT =
  let vs = map (fun n -> mk_comb(`word:num->int32`,mk_small_numeral n))
            [0; 4294967287; 4294967289; 4294967290; 4294967292;
             4294967293] in
  let tms = flat(map (fun a -> mapfilter (fun b ->
              if a = b then fail() else mk_neg(mk_eq(a,b))) vs) vs) in
  prove(list_mk_conj tms,CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Ensures with an unsatisfiable precondition, and the address of the stack  *)
(* region plus its size.                                                     *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_ENSURES_FALSE = prove
 (`!(step:A->A->bool) P Q C. (!s. P s ==> F) ==> ensures step P Q C`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let MLD_RV32_BASE = WORD_RULE
  `!x:int32 n. word_add (word_sub x (word n)) (word n) = x`;;

(* ------------------------------------------------------------------------- *)
(* The aligned buffers of the import form: (sp - a) AND NOT 31 for a stack   *)
(* pointer sp that is a multiple of 16, as sp - c1 or sp - c2 when sp is or  *)
(* is not a multiple of 32.                                                  *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_ALIGNED_16_32 = prove
 (`(!x:int32. aligned 16 x <=> word_and x (word 15) = word 0) /\
   (!x:int32. aligned 32 x <=> word_and x (word 31) = word 0)`,
  CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[aligned; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`x:int32`; `4`] (CONJUNCT1 WORD_AND_MASK_WORD));
    MP_TAC(ISPECL [`x:int32`; `5`] (CONJUNCT1 WORD_AND_MASK_WORD))] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIVIDES_MOD; GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_32] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `x MOD 16 < 16`; ARITH_RULE `x MOD 32 < 32`;
           ARITH_RULE `x < 16 ==> x < 2 EXP 32`;
           ARITH_RULE `x < 32 ==> x < 2 EXP 32`]);;

let MLD_RV32_BUFFER_RULE a =
  let c1 = if a mod 32 = 0 then a else a + 16
  and c2 = if a mod 32 = 0 then a + 16 else a in
  prove(vsubst [mk_small_numeral a,`a:num`; mk_small_numeral c1,`c1:num`;
                mk_small_numeral c2,`c2:num`]
   `!sp:int32. aligned 16 sp
               ==> word_and (word_sub sp (word a)) (word 4294967264) =
                   word_sub sp (word(if aligned 32 sp then c1 else c2))`,
    REWRITE_TAC[MLD_RV32_ALIGNED_16_32] THEN GEN_TAC THEN
    COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
    W(fun (_,w) -> ACCEPT_TAC(BITBLAST_RULE w)));;

let mld_rv32_is_buffer t =
  match t with
    Comb(Comb(Const("word_and",_),Comb(Comb(Const("word_sub",_),_),
         Comb(Const("word",_),_))),_) -> true
  | _ -> false;;

let mld_rv32_buffer_offset t = dest_small_numeral(rand(rand(rand(rator t))));;

let MLD_RV32_BUFFERS_TAC sp ts =
  let bufs = filter mld_rv32_is_buffer ts in
  if bufs = [] then ALL_TAC else
  let a16 = mk_comb(`aligned 16:int32->bool`,sp)
  and a32 = mk_comb(`aligned 32:int32->bool`,sp) in
  ASM_CASES_TAC a32 THEN
  POP_ASSUM(fun c -> ASSUME_TAC c THEN
    MAP_EVERY (fun t ->
      ASSUME_TAC(REWRITE_RULE[c]
        (MP (SPEC sp (MLD_RV32_BUFFER_RULE (mld_rv32_buffer_offset t)))
            (ASSUME a16)))) bufs);;

let MLD_RV32_BUFFER_REWRITE_TAC =
  ASSUM_LIST(fun ths -> REWRITE_TAC(filter (fun th ->
    is_eq(concl th) && mld_rv32_is_buffer(lhs(concl th))) ths));;

(* ------------------------------------------------------------------------- *)
(* Addresses below a base x, such as word_sub (word_sub x (word 112))        *)
(* (word 9200), as word_add x (word (2 EXP 32 - 9312)), the form in which    *)
(* the containment of regions with the same base is decided.                 *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_ADDR_CONV =
  let pth = WORD_RULE `word_sub (x:int32) y = word_add x (word_neg y)`
  and qth = WORD_RULE
    `word_add (word_add (x:int32) y) z = word_add x (word_add y z)` in
  let below t =
    match t with
      Comb(Comb(Const("word_sub",_),_),Comb(Const("word",_),n)) -> is_numeral n
    | _ -> false in
  fun tm ->
    if type_of tm <> `:int32` || not(below tm)
    then failwith "MLD_RV32_ADDR_CONV" else
    (GEN_REWRITE_CONV TOP_DEPTH_CONV [pth] THENC
     GEN_REWRITE_CONV TOP_DEPTH_CONV [qth] THENC WORD_REDUCE_CONV) tm;;

(* With mld_rv32_debug set, a step that fails prints its goal. *)

let mld_rv32_debug = ref false;;

let MLD_RV32_STEP name tac (asl,w) =
  try tac (asl,w) with Failure s ->
    (if !mld_rv32_debug then
      (Format.print_string("MLD_RV32 " ^ name ^ " failed: " ^ s);
       Format.print_newline(); print_goal (asl,w); Format.print_newline()));
    failwith(name ^ ": " ^ s);;

let MLD_RV32_MEMACCESS_TAC =
  FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      Const("memaccess_inbounds",_),[_;_;_] -> MP_TAC th
    | _ -> failwith "MLD_RV32_MEMACCESS_TAC") THEN
  REWRITE_TAC[LENGTH_BYTELIST_OF_NUM; LENGTH_LIST_OF_SEQ] THEN
  CONV_TAC(TOP_DEPTH_CONV MLD_RV32_ADDR_CONV) THEN
  MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
  DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN
  MLD_RV32_STEP "memaccess region" NO_TAC;;

let MLD_RV32_FRAME_TAC =
  REWRITE_TAC[GSYM subsumed; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[ETA_AX] THEN CONV_TAC(TOP_DEPTH_CONV MLD_RV32_ADDR_CONV) THEN
  SUBSUMED_MAYCHANGE_TAC;;

(* ------------------------------------------------------------------------- *)
(* The instance of the import form. inst lists (name, term) for variables    *)
(* of the import form with the term of the goal that they become; a          *)
(* variable defined by a hypothesis v = t (buf) becomes t, and the others    *)
(* the variable of the goal of the same name or, for sp, incoming, ra and    *)
(* rb, stackpointer, returnaddress and mr.                                   *)
(* ------------------------------------------------------------------------- *)

(* The terms of the instances name the variables of the goal. Some of them,
   PRE and C, are also constants of HOL Light (the predecessor and the
   combinator), so the quotations write the inputs PRE, C, M, PH, RND and MU
   as u_PRE, ..., and mld_rv32_vars renames them. *)

let mld_rv32_vars t =
  vsubst (map (fun n -> mk_var(n,`:num`),mk_var("u_" ^ n,`:num`))
              ["PRE"; "C"; "M"; "PH"; "RND"; "MU"]) t;;

(* A variable of the import form may have primes added (ml'), when an outer
   variable is instantiated with a term in a variable of the same name
   (mlen := LENGTH ml); its name is that without them. *)

let mld_rv32_unprime n =
  let k = ref (String.length n) in
  while !k > 1 && n.[!k - 1] = '\'' do decr k done;
  String.sub n 0 !k;;

let mld_rv32_alias n =
  match mld_rv32_unprime n with
    "sp" | "incoming" -> "stackpointer"
  | "ra" -> "returnaddress"
  | "rb" -> "mr"
  | m -> m;;

let mld_rv32_find ws v =
  let n = mld_rv32_alias(name_of v) in
  try find (fun u -> name_of u = n && type_of u = type_of v) ws
  with Failure _ -> failwith("mld_rv32_find: " ^ name_of v);;

let mld_rv32_locals vs hs =
  mapfilter (fun h -> let l,r = dest_eq h in
                      if mem r vs && not(vfree_in r l) then l,r
                      else failwith "mld_rv32_locals") hs;;

let mld_rv32_instance inst ws vs hyp =
  let locals = mld_rv32_locals vs (conjuncts hyp) in
  let direct v =
    try assoc (mld_rv32_unprime(name_of v)) inst
    with Failure _ -> mld_rv32_find ws v in
  let plain = map (fun v -> direct v,v)
                  (filter (fun v -> not(mem v (map snd locals))) vs) in
  map (fun v -> try assoc (mld_rv32_unprime(name_of v)) inst with Failure _ ->
                try vsubst plain (rev_assoc v locals)
                with Failure _ -> direct v) vs,
  map (vsubst plain o fst) locals;;

(* ------------------------------------------------------------------------- *)
(* Normal form of the import form after its contracts: |- ?f. !vs. H ==> E   *)
(* or |- !vs. H ==> E, where E is ensures .. or !e. ensures ...; an          *)
(* existential after H (?delta. !e. ensures ..) is moved before !vs.         *)
(* ------------------------------------------------------------------------- *)

let mld_rv32_skolem th =
  let vs,body = strip_forall(concl th) in
  if vs <> [] && is_imp body && is_exists(rand body) then
    CONV_RULE SKOLEM_CONV
      (GENL vs (GEN_REWRITE_RULE I [RIGHT_IMP_EXISTS_THM] (SPECL vs th)))
  else th;;

(* ------------------------------------------------------------------------- *)
(* Bounds: MLD_RV32_BOUNDS_TAC [b1; ...] splits on each bi, and proves the   *)
(* goal ensures .. for ~bi from the bounds that the reads of memory in the   *)
(* precondition give (read (memory :> bytes(a,n)) s = x, so x < 2 EXP 8n).   *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_FALSE_PRE_TAC =
  MATCH_MP_TAC MLD_RV32_ENSURES_FALSE THEN
  X_GEN_TAC `s:riscvstate` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) o
    MATCH_MP MLD_RV32_READ_BYTES_LT o
    check (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),_)),_) ->
          (match c with
             Comb(Comb(Const(":>",_),Const("memory",_)),
                  Comb(Const("bytes",_),_)) -> true
           | _ -> false)
      | _ -> false))) THEN
  W(fun (asl,_) ->
    let ths = map snd asl in
    let th = find (fun th -> exists (fun th' -> concl th' = mk_neg(concl th))
                                    ths) ths in
    let th' = find (fun th' -> concl th' = mk_neg(concl th)) ths in
    ACCEPT_TAC(MP (NOT_ELIM th') th));;

let MLD_RV32_BOUNDS_TAC bounds =
  MAP_EVERY (fun b ->
    ASM_CASES_TAC b THENL [ALL_TAC; MLD_RV32_FALSE_PRE_TAC]) bounds;;

(* ------------------------------------------------------------------------- *)
(* The hypotheses, the precondition and the frame of the import form.        *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_VAL_BOUND_32 = prove
 (`!x:int32. val x < 2 EXP 32`,
  REWRITE_TAC[GSYM DIMINDEX_32; VAL_BOUND]);;

let MLD_RV32_BASIC_THMS =
  [LENGTH_BYTELIST_OF_NUM; LENGTH_LIST_OF_SEQ; WORD_VAL; WORD_ZX_TRIVIAL;
   MLD_RV32_VAL_BOUND_32];;

let MLD_RV32_HYPS_TAC ths =
  REWRITE_TAC MLD_RV32_BASIC_THMS THEN
  REWRITE_TAC[PAIRWISE; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT CONJ_TAC THEN TRY COND_CASES_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC;
         NONOVERLAPPING_TAC;
         MLD_RV32_SIZE_TAC;
         ASM_SIMP_TAC ths THEN NO_TAC;
         GEN_MESON_TAC 0 20 1 (MLD_RV32_NONOVERLAPPING_SHRINK :: ths)];;

let MLD_RV32_PRE_TAC =
  X_GEN_TAC `s:riscvstate` THEN
  REWRITE_TAC MLD_RV32_BASIC_THMS THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY COND_CASES_TAC THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC MLD_RV32_READ_BYTES_OF_BYTES8 THEN
         FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC MLD_RV32_READ_BYTES_BYTELIST THEN
         FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC MLD_RV32_READ_BYTES_PREFIX_64 THEN ASM_MESON_TAC[];
         MATCH_MP_TAC MLD_RV32_BYTES8_OF_LIST THEN ASM_REWRITE_TAC[] THEN
         NO_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The postcondition. MLD_RV32_POST_TAC tac ths: the postcondition of the    *)
(* import form is split into assumptions, tac then rewrites them into the    *)
(* terms of the goal (or splits cases), and each conjunct of the goal is one *)
(* of them, follows from one by MLD_RV32_BYTES8_OF_BYTES, follows from them  *)
(* and ths by ASM_SIMP_TAC, or is the events, whose list is that of the      *)
(* import form and whose function is the witness (with ths), and whose       *)
(* memory accesses are within the regions of the goal.                       *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_EVENTS_TAC ths =
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const("events",_)),_)),
           Comb(Comb(Const("APPEND",_),x),_)) -> EXISTS_TAC x
    | _ -> failwith "MLD_RV32_EVENTS_TAC") THEN
  REWRITE_TAC[MLD_RV32_BASE] THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (fun (asl,w) ->
            if (match fst(strip_comb w) with
                  Const("memaccess_inbounds",_) -> true | _ -> false)
            then MLD_RV32_STEP "memaccess" MLD_RV32_MEMACCESS_TAC (asl,w)
            else MLD_RV32_STEP "events equation"
                  (ASM_REWRITE_TAC(MLD_RV32_BASE :: LENGTH_BYTELIST_OF_NUM ::
                                   LENGTH_LIST_OF_SEQ :: ths) THEN NO_TAC)
                  (asl,w))];;

(* The witness for ?x. P x in the goal: the free variable of the
   assumptions with the name n, or n followed by primes, and the type of x. *)

let MLD_RV32_EXISTS_NAMED_TAC n (asl,w) =
  let x,_ = dest_exists w in
  let fvs = itlist (union o frees o concl o snd) asl [] in
  let ok v = type_of v = type_of x &&
             (let s = name_of v in
              String.length s >= String.length n &&
              String.sub s 0 (String.length n) = n &&
              forall (fun c -> c = "'") (explode
                (String.sub s (String.length n)
                   (String.length s - String.length n)))) in
  EXISTS_TAC (find ok fvs) (asl,w);;

(* Or, for ?RND, the value num_of_bytelist rndl of the list rndl that the
   import form has in its place. *)

let MLD_RV32_EXISTS_TAC (asl,w) =
  let x,_ = dest_exists w in
  let n = String.lowercase_ascii(name_of x) in
  try MLD_RV32_EXISTS_NAMED_TAC n (asl,w) with Failure _ ->
  let fvs = itlist (union o frees o concl o snd) asl [] in
  let l = find (fun v -> name_of v = n ^ "l" && type_of v = `:byte list`)
               fvs in
  EXISTS_TAC (mk_comb(`num_of_bytelist`,l)) (asl,w);;

let mld_rv32_is_events w =
  is_exists w &&
  (let b = snd(dest_exists w) in
   let c = if is_conj b then lhand b else b in
   is_eq c &&
   (match lhand c with
      Comb(Comb(Const("read",_),Const("events",_)),_) -> true
    | _ -> false));;

(* The bytes of an output from its value: forwards from the assumption, as
   matching f j against the goal would give f the form \j. g j. *)

let MLD_RV32_POST_LEAF_TAC =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM(fun th ->
           ACCEPT_TAC(MATCH_MP MLD_RV32_BYTES8_OF_BYTES th));
         FIRST_ASSUM(fun th ->
           ACCEPT_TAC(MATCH_MP MLD_RV32_ZERO_BYTES8 th))];;

let rec MLD_RV32_POST_FINISH_TAC ths (asl,w) =
  (if is_conj w then
     CONJ_TAC THENL [MLD_RV32_POST_FINISH_TAC ths; MLD_RV32_POST_FINISH_TAC ths]
   else if mld_rv32_is_events w then
     MLD_RV32_STEP "events" (MLD_RV32_EVENTS_TAC ths)
   else if is_exists w then
     MLD_RV32_EXISTS_TAC THEN MLD_RV32_POST_FINISH_TAC ths
   else if is_disj w then
     FIRST [ASM_SIMP_TAC ths THEN NO_TAC;
            DISJ2_TAC THEN MLD_RV32_POST_FINISH_TAC ths;
            DISJ1_TAC THEN MLD_RV32_POST_FINISH_TAC ths]
   else
     MLD_RV32_STEP "postcondition conjunct"
      (FIRST [MLD_RV32_POST_LEAF_TAC;
              ASM_SIMP_TAC ths THEN NO_TAC;
              (if is_imp w then DISCH_TAC THEN MLD_RV32_POST_FINISH_TAC ths
               else NO_TAC);
              ASM_SIMP_TAC ths THEN MLD_RV32_POST_LEAF_TAC;
              MATCH_MP_TAC(TAUT `F ==> p`) THEN SIMPLE_ARITH_TAC])) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* A case split for the postcondition on a condition t of the code, such as  *)
(* ext = word 0, which the import form uses in the sizes of the regions      *)
(* that it reads: t, or ~t with its disjuncts, rewrites the assumptions.     *)
(* ------------------------------------------------------------------------- *)

let mld_rv32_mentions n tm =
  can (find_term (fun t -> match t with Const(m,_) -> m = n | _ -> false)) tm;;

let MLD_RV32_CASES_TAC t =
  ASM_CASES_TAC t THEN
  POP_ASSUM(fun th ->
    let ths = th :: mapfilter (fun r -> let th' = r th in
                                if concl th' = concl th then fail() else th')
                [REWRITE_RULE[NOT_LT]; REWRITE_RULE[GSYM NOT_LE];
                 REWRITE_RULE[NOT_LE]; REWRITE_RULE[GSYM NOT_LT]] in
    RULE_ASSUM_TAC(REWRITE_RULE(ths @ MLD_RV32_BASIC_THMS)) THEN
    REWRITE_TAC ths THEN MAP_EVERY ASSUME_TAC ths THEN
    (if is_neg(concl th)
     then STRIP_ASSUME_TAC(REWRITE_RULE[DE_MORGAN_THM] th)
     else ALL_TAC));;

(* ------------------------------------------------------------------------- *)
(* The return code in the FIPS 204 theorems: MLD_RV32_RET_TAC turns          *)
(* word_zx(C_RETURN s) = MLD_.. in the goal, and C_RETURN s = word_zx MLD_.. *)
(* or (word_zx(C_RETURN s),..) = (MLD_..,..) in the assumptions, into        *)
(* C_RETURN s = word k, and splits on the condition b of an assumption       *)
(* C_RETURN s = if b then .. else .. (or (..,..) = if b then ..).            *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_RET_ASM_TAC =
  RULE_ASSUM_TAC(fun th ->
    if mld_rv32_mentions "C_RETURN" (concl th)
    then CONV_RULE MLD_RV32_RET_CONV (PURE_REWRITE_RULE[PAIR_EQ] th)
    else th) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && mld_rv32_mentions "C_RETURN" (concl th)
    then CONJUNCTS_THEN ASSUME_TAC th
    else failwith "MLD_RV32_RET_ASM_TAC"));;

let MLD_RV32_RET_TAC =
  let rec splits n =
    if n = 0 then ALL_TAC else
    TRY(FIRST_ASSUM(fun th ->
          let l,r = dest_eq(concl th) in
          if mld_rv32_mentions "C_RETURN" l && is_cond r
          then MLD_RV32_CASES_TAC(fst(dest_cond r))
          else failwith "MLD_RV32_RET_TAC") THEN
        MLD_RV32_RET_ASM_TAC THEN splits (n - 1)) in
  MLD_RV32_RET_ASM_TAC THEN CONV_TAC MLD_RV32_RET_CONV THEN splits 4;;

(* ------------------------------------------------------------------------- *)
(* The postcondition of the signing functions. MLD_RV32_ASM_LEMMA_TAC        *)
(* rewrites the facts about the final state and the events, which are in     *)
(* the terms of the import form, with lemmas, under the other assumptions    *)
(* (bounds, hypotheses and cases). MLD_RV32_SIGN_POST_TAC then splits on     *)
(* the conditions of the result in                                           *)
(* (word_zx(C_RETURN s),read(memory :> bytes(sig,..)) s) = ..                *)
(* and turns it into C_RETURN s = word k and the bytes of sig.               *)
(* ------------------------------------------------------------------------- *)

let mld_rv32_is_state_fact th =
  let c = concl th in
  mld_rv32_mentions "read" c || mld_rv32_mentions "C_RETURN" c ||
  (is_eq c && is_var(lhs c));;

let MLD_RV32_ASM_LEMMA_TAC lemmas (asl,w) =
  let ctx = filter (not o mld_rv32_is_state_fact) (map snd asl) in
  RULE_ASSUM_TAC(fun th ->
    if mld_rv32_is_state_fact th then
      (try SIMP_RULE (lemmas @ ctx) th with Failure _ -> th)
    else th) (asl,w);;

let mld_rv32_is_status th =
  let c = concl th in
  is_eq c && is_pair(lhs c) && mld_rv32_mentions "C_RETURN" (lhs c);;

let rec MLD_RV32_SIGN_POST_TAC lemmas (asl,w) =
  (MLD_RV32_ASM_LEMMA_TAC lemmas THEN
   (fun (asl,w) ->
      match filter (mld_rv32_is_status o snd) asl with
        [] -> ALL_TAC (asl,w)
      | (_,th)::_ ->
          let r = rand(concl th) in
          let ty = type_of r in
          let rty = try fst(dest_fun_ty(type_of(find_term (fun t ->
                          match t with Const("mld_sign_status",_) -> true
                                     | _ -> false) r)))
                    with Failure _ -> ty in
          match (try Some(find_term (fun t -> is_cond t &&
                    (type_of t = ty || type_of t = rty)) r)
                 with Failure _ -> None) with
            Some t -> (MLD_RV32_CASES_TAC (fst(dest_cond t)) THEN
                       MLD_RV32_SIGN_POST_TAC lemmas) (asl,w)
          | None ->
              FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONV_RULE MLD_RV32_RET_CONV o
                REWRITE_RULE[mld_sign_status; PAIR_EQ] o
                check mld_rv32_is_status) (asl,w))) (asl,w);;

let MLD_RV32_POST_TAC tac ths =
  X_GEN_TAC `s:riscvstate` THEN REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    PURE_REWRITE_RULE[LENGTH_BYTELIST_OF_NUM; LENGTH_LIST_OF_SEQ] o
    CONV_RULE(TOP_DEPTH_CONV let_CONV)) THEN
  REWRITE_TAC[WORD_ZX_TRIVIAL] THEN
  tac THEN MLD_RV32_POST_FINISH_TAC ths;;

(* ------------------------------------------------------------------------- *)
(* The restatement. th is the import form, inst the instance of its          *)
(* variables (see mld_rv32_instance), witness None or Some w for the         *)
(* function of the events, with w a term \f. \x1 .. xn. f .. in which f      *)
(* stands for that of the import form, bounds the case splits, hths the      *)
(* lemmas for the hypotheses of the import form and post the tactic for the  *)
(* postcondition. A hypothesis v = t of the goal that names a term, such as  *)
(* HA = val hashalg or PRE = num_of_bytelist .., is substituted first, and   *)
(* so is LENGTH l = v (v := LENGTH l), the length of an input list; the      *)
(* variables of the import form with these names become these terms.        *)
(* ------------------------------------------------------------------------- *)

let mld_rv32_witness w tv =
  let f,body = dest_abs w in
  let tyin = type_match (type_of f) (type_of tv) [] in
  let f' = inst tyin f and body' = inst tyin body in
  vsubst [tv,f'] body';;

(* The import form below its contracts is !vs. H ==> X, where X is ensures
   .., or again !vs'. [H' ==>] ensures .. (with the events e, the byte lists
   of the inputs, ...): each level is instantiated and its hypotheses are
   proved by MLD_RV32_HYPS_TAC. *)

let rec MLD_RV32_DESCEND_TAC inst ws hths post th =
  let vs,body = strip_forall(concl th) in
  let hyp = if is_imp body then lhand body else `T` in
  let insts,_ = mld_rv32_instance inst ws vs hyp in
  let th1 = SPECL insts th in
  if is_imp(concl th1) then
    MP_TAC th1 THEN MLD_RV32_BUFFER_REWRITE_TAC THEN
    ANTS_TAC THENL [MLD_RV32_STEP "hypotheses" (MLD_RV32_HYPS_TAC hths);
                    DISCH_THEN(MLD_RV32_DESCEND_TAC inst ws hths post)]
  else if is_forall(concl th1) then
    MLD_RV32_DESCEND_TAC inst ws hths post th1
  else
    MATCH_MP_TAC(MATCH_MP ENSURES_MONO_ALL th1) THEN
    REPEAT CONJ_TAC THENL
     [MLD_RV32_STEP "precondition" MLD_RV32_PRE_TAC;
      MLD_RV32_STEP "postcondition" post;
      MLD_RV32_STEP "frame" MLD_RV32_FRAME_TAC];;

let MLD_RV32_INNER_TAC inst bounds hths post th (asl,w) =
  let ws0,_ = strip_forall w in
  let ws = ws0 @ subtract (frees w) ws0 in
  let vs,inner = strip_forall(concl th) in
  let hyp = lhand inner in
  let sp = try find (fun v -> name_of v = "stackpointer") ws
           with Failure _ -> failwith "MLD_RV32_INNER_TAC: stackpointer" in
  let subs = ref [] in
  let record v t g =
    subs := (v,t) :: map (fun (u,r) -> u,vsubst [t,v] r) (!subs); ALL_TAC g in
  let subst_tac th =
    let l,r = dest_eq(concl th) in
    if mem l ws0 && not(is_var r) && not(vfree_in l r)
    then SUBST_ALL_TAC th THEN record l r
    else if mem r ws0 && is_comb l && rator l = `LENGTH:byte list->num`
    then SUBST_ALL_TAC(SYM th) THEN record r l
    else failwith "MLD_RV32_INNER_TAC" in
  let rest (asl,w) =
    let theta = map (fun (v,t) -> t,v) (!subs) in
    let inst' = map (fun (n,t) -> n,vsubst theta t) inst @
                map (fun (v,t) -> name_of v,t) (!subs) in
    let _,defs = mld_rv32_instance inst' ws vs hyp in
    (MLD_RV32_BOUNDS_TAC (map (vsubst theta) bounds) THEN
     MLD_RV32_BUFFERS_TAC sp defs THEN
     MLD_RV32_DESCEND_TAC inst' ws hths post th) (asl,w) in
  (MAP_EVERY X_GEN_TAC ws0 THEN
   DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[WORD_ZX_TRIVIAL] o
     REWRITE_RULE[PAIRWISE; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES]) THEN
   REPEAT(FIRST_X_ASSUM subst_tac) THEN rest)
  (asl,w);;

let MLD_RV32_RESTATE_TAC th inst witness bounds hths post (asl,w) =
  let lib,_ = strip_forall(concl th) in
  let ls,_ = strip_forall w in
  (MAP_EVERY X_GEN_TAC ls THEN DISCH_THEN STRIP_ASSUME_TAC THEN
   MP_TAC(SPECL (map (mld_rv32_find ls) lib) th) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN(fun th1 ->
     let th2 = mld_rv32_skolem th1 in
     match witness with
       None ->
         if is_exists(concl th2) then
           X_CHOOSE_THEN (fst(dest_exists(concl th2)))
             (MLD_RV32_INNER_TAC inst bounds hths post) th2
         else MLD_RV32_INNER_TAC inst bounds hths post th2
     | Some wt ->
         let tv,_ = dest_exists(concl th2) in
         X_CHOOSE_THEN tv (fun th3 ->
           EXISTS_TAC(mld_rv32_witness wt tv) THEN
           MLD_RV32_INNER_TAC inst bounds hths post th3) th2))
  (asl,w);;

(* ------------------------------------------------------------------------- *)
(* CORRECT and SAFE from FULL. As MLD_WRAP_CORRECT_TAC and MLD_WRAP_SAFE_TAC *)
(* of the AArch64 builds: the projection, then MESON for the postconditions  *)
(* that drop conjuncts under an existential (?SEED. ...).                    *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_CORRECT_TAC fullth =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> RISCV_CORRECT_OF_FULL_TAC (MP (SPEC_ALL fullth) th)) THEN
  MESON_TAC[MLD_RV32_RET_DISTINCT];;

let MLD_RV32_SAFE_TAC fullth =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> RISCV_SAFE_OF_FULL_TAC (MP (SPEC_ALL fullth) th)) THEN
  MESON_TAC[MLD_RV32_RET_DISTINCT];;
