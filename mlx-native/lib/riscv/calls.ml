(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/steps.ml";;
needs "lib/riscv/image_memory.ml";;

(* JALR adds a signed displacement to the base register and clears bit zero.
   In position-independent code the base register commonly holds the result
   of AUIPC. Prove the addition and the four-byte alignment of the expected
   target before eliminating JALR's alignment guard. *)

let RV32_JALR_STEP_TAC =
  let unwind = prove (`(?s:A. t = s /\ P s) <=> P t`, MESON_TAC[]) in
  fun exec target n ((asl,w) as gl) ->
    let state = rand w in
    let pc_read = list_mk_icomb "read" [`PC`;state] in
    let pc_th = find (fun th -> is_eq (concl th) && lhs(concl th) = pc_read)
                     (map snd asl) in
    let pc = rand(rhs(concl pc_th)) in
    let offset = if is_var pc then 0 else dest_small_numeral(rand pc) in
    let decode = option_get ((snd exec).(offset)) in
    let op,args = strip_comb(rand(rand(snd(strip_forall(concl decode))))) in
    let base,imm = match name_of op,args with
      | "riscv_JALR",[_;base;imm] -> base,imm
      | _ -> failwith "RV32_JALR_STEP_TAC: expected a JALR decode" in
    let address = list_mk_icomb "word_add" [list_mk_icomb "read" [base;state];imm] in
    let aligned = list_mk_icomb "aligned" [`4`;target] in
    let step address_th aligned_th =
      let mask = MATCH_MP RISCV_JALR_ALIGNED_MASK_WORD aligned_th in
      let convert decodes ths tm =
        let th = RISCV_CONV decodes (address_th::aligned_th::ths) tm in
        CONV_RULE (RAND_CONV
          (REWRITE_CONV[address_th; aligned_th; mask; seq; unwind] THENC
           TOP_DEPTH_CONV COMPONENT_WRITE_OVER_WRITE_CONV)) th in
      let basic = GEN_BASIC_STEP_TAC "RISCV" `riscv` `:riscvstate` convert ALL_TAC in
      let single = GEN_STEP_TAC basic ALL_TAC aligned_bytes_loaded_update (fun _ _ -> ()) in
      RV32_SINGLE_STEP_TAC single exec ("s" ^ string_of_int n) in
    (SUBGOAL_THEN (mk_eq(address,target)) (fun address_th ->
       SUBGOAL_THEN aligned (step address_th) THENL
        [REWRITE_TAC[WORD_ADD] THEN ALIGNED_WORD_EXTENDED_TAC; ALL_TAC]) THENL
      [ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
       CONV_TAC (ONCE_DEPTH_CONV RV32_OFFSET_CONV) THEN REFL_TAC; ALL_TAC]) gl;;

(* Apply a callee's subroutine contract at the current machine state.
   The segment theorem discharges the callee's instruction-loading premise.
   Instantiate state-dependent arguments before discarding the old state,
   including its event trace when composing FULL contracts. *)

let RV32_IMAGE_CALL_TAC exec code th args next ((_,w) as gl) =
  let state = rand w in
  let actuals = map (vsubst [state,`s:riscvstate`]) args in
  (MP_TAC (SPECL actuals th) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[ALL; PAIRWISE; ALLPAIRS; NONOVERLAPPING_CLAUSES; WORD_ADD] THEN
     REPEAT CONJ_TAC THEN
     ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
     ALL_TAC] THEN
   ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
   RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int next) THENL
    [MATCH_MP_TAC code THEN ASM_REWRITE_TAC[]; ALL_TAC]) gl;;

let RV32_RESTORED_IMAGE_CALL_TAC image_reads ?(rewrites=[]) exec th args next = W(fun (_,w) ->
  let state = rand w in
  let actual = REWRITE_RULE rewrites (SPECL (map (vsubst [state,`s:riscvstate`]) args) th) in
  RISCV_RESTORE_IMAGE_TAC image_reads state THEN
  MP_TAC actual THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL; PAIRWISE; ALLPAIRS; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    ASM_REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int next)]);;
