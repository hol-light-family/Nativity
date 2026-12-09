(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/calls.ml";;

needs "lib/riscv/image_exec.ml";;

needs "lib/riscv/image_lift.ml";;

needs "lib/mlkem_native_image.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_polyvec.ml";;

needs "mldsa/riscv/clang21_O2/image_code.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_chknorm_spec.ml";;

let mldsa_norm_params l frame entry =
  vsubst (map (fun (n,t) -> mk_small_numeral n,t)
    [l,`l:num`; l*256,`nwords:num`; l*1024,`nbytes:num`;
     frame,`frame:num`; entry,`entry:num`]);;

let mldsa_polyvecl_chknorm_full_stmt l frame entry =
  mldsa_norm_params l frame entry
   `?f_events. !e a b x pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
     aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
     aligned 16 stackpointer /\ aligned 4 a /\ aligned 4 returnaddress /\
     ALL (nonoverlapping (word_sub stackpointer (word frame),frame))
         [(a,nbytes); (word pc,libmldsa_size)]
     ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                   (rv32im_mldsa_multilevel_O2_image
                      pc addr_memcpy addr_memset addr_randombytes) /\
               read PC s = word (pc + entry) /\ read SP s = stackpointer /\
               read RA s = returnaddress /\ C_ARGUMENTS [a;b] s /\
               (!i. i < nwords ==> read (memory :> bytes32
                     (word_add a (word (4 * i)))) s = x i) /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               read A0 s = mld_polyvec_chknorm l x b /\
               (?e2. read events s = APPEND e2 e /\
                     e2 = f_events a pc (word_sub stackpointer (word frame)) returnaddress /\
                     memaccess_inbounds e2
                       [a,nbytes; word_sub stackpointer (word frame),frame]
                       [word_sub stackpointer (word frame),frame]))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word frame),frame)])`;;

let mldsa_polyvecl_chknorm_correct_stmt l frame entry =
  mldsa_norm_params l frame entry
   `!a b x pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
     aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
     aligned 16 stackpointer /\ aligned 4 a /\ aligned 4 returnaddress /\
     ALL (nonoverlapping (word_sub stackpointer (word frame),frame))
         [(a,nbytes); (word pc,libmldsa_size)]
     ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                   (rv32im_mldsa_multilevel_O2_image
                      pc addr_memcpy addr_memset addr_randombytes) /\
               read PC s = word (pc + entry) /\ read SP s = stackpointer /\
               read RA s = returnaddress /\ C_ARGUMENTS [a;b] s /\
               (!i. i < nwords ==> read (memory :> bytes32
                     (word_add a (word (4 * i)))) s = x i))
          (\s. read PC s = returnaddress /\
               read A0 s = mld_polyvec_chknorm l x b)
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word frame),frame)])`;;

let mldsa_polyvecl_chknorm_safe_stmt l frame entry =
  mldsa_norm_params l frame entry
   `?f_events. !e a b pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
     aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
     aligned 16 stackpointer /\ aligned 4 a /\ aligned 4 returnaddress /\
     ALL (nonoverlapping (word_sub stackpointer (word frame),frame))
         [(a,nbytes); (word pc,libmldsa_size)]
     ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                   (rv32im_mldsa_multilevel_O2_image
                      pc addr_memcpy addr_memset addr_randombytes) /\
               read PC s = word (pc + entry) /\ read SP s = stackpointer /\
               read RA s = returnaddress /\ C_ARGUMENTS [a;b] s /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (?e2. read events s = APPEND e2 e /\
                     e2 = f_events a pc (word_sub stackpointer (word frame)) returnaddress /\
                     memaccess_inbounds e2
                       [a,nbytes; word_sub stackpointer (word frame),frame]
                       [word_sub stackpointer (word frame),frame]))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word frame),frame)])`;;

let MLDSA_RV32_CHKNORM_SEGMENT_CODE =
  RISCV_SEGMENT_CODE_RULE rv32im_mldsa_multilevel_O2_load1 0x4440
    rv32im_mldsa_multilevel_O2_mldsa_poly_chknorm_mc (layout_range "mldsa_poly_chknorm");;

(* Events are prepended. Each JALR pushes its jump before the scalar
   trace, and all saved registers are reloaded before returning. *)
let mldsa_norm_trace sites slots ret =
  let at n = vsubst [mk_small_numeral n,`n:num`] `word(pc+n):int32` in
  let addr n = vsubst [mk_small_numeral n,`n:num`] `word_add a (word n):int32` in
  let pushes es tail = itlist (fun h t -> list_mk_icomb "CONS" [h;t]) es tail in
  let stack op = map (fun n -> vsubst [mk_small_numeral n,`n:num`] op) slots in
  let call prior (j,site) =
    let f = vsubst [addr(1024*j),`p:int32`; at(site+4),`next:int32`]
                   `f (p:int32) (pc + mldsa_poly_chknorm) (next:int32):(32 address_uarch_event)list`
    and jump = vsubst [at site,`src:int32`]
                      `EventJump(src,word(pc + mldsa_poly_chknorm):int32,T)` in
    list_mk_icomb "APPEND" [f;pushes [jump] prior] in
  let stores = stack `EventStore(word_add sp (word n):int32,4)`
  and loads = stack `EventLoad(word_add sp (word n):int32,4)`
  and jump = vsubst [at ret,`src:int32`] `EventJump(src,ra:int32,T)` in
  let calls = itlist (fun item prior -> call prior item)
    (rev(zip (0--(length sites-1)) sites))
    (pushes stores `[]:(32 address_uarch_event)list`) in
  list_mk_abs([`a:int32`;`pc:num`;`sp:int32`;`ra:int32`],
              pushes (jump::loads) calls);;

let MLDSA_RV32_POLYVECL_CHKNORM_TAC exec entry sites ret slots saved frame =
  let l = length sites in
  let offsets = map (fun j -> SPEC (mk_small_numeral(1024*j))
    (WORD_RULE `!n. word_add a (word(n + 4*i)):int32 =
                   word_add (word_add a (word n)) (word(4*i))`)) (1--(l-1)) in
  let rec steps j start = function
    | [] -> RV32_IMAGE_STEPS_TAC exec (start--((ret-entry)/4+1+j))
    | site::more ->
      let jump = (site-entry)/4 + 1 + j in
      let xs = if j=0 then `x:num->int32` else
        vsubst [mk_small_numeral(256*j),`n:num`] `\i. (x:num->int32)(n+i)` in
      RV32_IMAGE_STEPS_TAC exec (start--(jump-1)) THEN
      RV32_JALR_STEP_TAC exec `word(pc + mldsa_poly_chknorm):int32` jump THEN
      USE_THEN "scalar" (fun th -> RV32_IMAGE_CALL_TAC exec
        MLDSA_RV32_CHKNORM_SEGMENT_CODE th
        [`read events s`; `read A0 s`; `read A1 s`; xs;
         `pc + mldsa_poly_chknorm`; `read RA s`] (jump+1)) THEN
      steps (j+1) (jump+2) more in
  X_CHOOSE_THEN `f:int32->num->int32->(32 address_uarch_event)list`
    (LABEL_TAC "scalar") MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_SUBROUTINE_FULL THEN
  EXISTS_TAC (mldsa_norm_trace sites slots ret) THEN
  MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`; `a:int32`; `b:int32`;
    `x:num->int32`; `pc:num`; `addr_memcpy:num`; `addr_memset:num`; `addr_randombytes:num`] THEN
  WORD_FORALL_OFFSET_TAC frame THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; ALL;
              NONOVERLAPPING_CLAUSES; WORD_ADD_0] THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC ("init_" ^ name_of r) r) saved THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
    `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`addr_memcpy:num`;
     `addr_memset:num`;`addr_randombytes:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
    ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  POLYVEC_SPLIT_TAC l THEN RULE_ASSUM_TAC(REWRITE_RULE offsets) THEN
  steps 0 1 sites THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
  CONJ_TAC THENL
   [MAP_EVERY (fun n -> ONCE_REWRITE_TAC[num_CONV(mk_small_numeral n)] THEN
      REWRITE_TAC[mld_polyvec_chknorm]) (rev(1--l)) THEN
    REWRITE_TAC[mld_poly_of; WORD_OR_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ADD_CLAUSES; ETA_AX; WORD_EQ_BITS_ALT; BIT_WORD_OR] THEN
    MESON_TAC[];
    W(fun (_,w) -> let _,body = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts body)))) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; APPEND; WORD_ADD_0] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC];;
