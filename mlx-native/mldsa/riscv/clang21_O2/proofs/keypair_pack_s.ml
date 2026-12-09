(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_44_layout_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

(* Each call packs a sampled polynomial. The group with nonce 255
   skips the dummy lane. The input addresses follow the actual order
   of the call sites, including the high s1 buffers. *)
let mldsa_keypair_pack_s_group entry target off bufs live model size depth callee =
  let num=mk_small_numeral and sp=`sp:int32` and sk=`sk:int32` and base=`base:int32` and s=`s:riscvstate` in
  let addr p n=if n=0 then p else list_mk_icomb "word_add" [p;mk_icomb(`word:num->int32`,num n)] in
  let lanes=0--(length bufs-1) and bytes=length bufs*size and extent=depth+itlist max bufs 0+1024 in
  let poly j=mk_comb(`X:num->num->int32`,num j) in
  let regions=list_mk_conj(map (fun j->vsubst[addr sp (el j bufs),`a:int32`;poly j,`x:num->int32`]
        `read(memory :> bytes(a,1024)) (s:riscvstate)=num_of_wordlist(list_of_seq (x:num->int32) 256)`) lanes) in
  let out j=let value=list_mk_comb(model,[poly j;`i:num`]) in
    vsubst[addr sk (off+size*j),`p:int32`;num size,`size:num`]
      (mk_forall(`i:num`,mk_imp(`i<size`,mk_eq(`read(memory :> bytes8(word_add p (word i))) (s:riscvstate)`,value)))) in
  let bind=vsubst[mk_abs(s,list_mk_conj(map (fun (r,v)->mk_eq(list_mk_icomb "read" [r;s],v)) live)),`live:riscvstate->bool`;
    mk_abs(s,regions),`inputs:riscvstate->bool`;mk_abs(s,list_mk_conj(map out lanes)),`outputs:riscvstate->bool`;
    num entry,`entry:num`;num(entry+16*length bufs),`exit:num`;num depth,`depth:num`;num extent,`extent:num`;
    num off,`off:num`;num bytes,`bytesout:num`] in
  let template=`aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    nonoverlapping (word_sub sp (word depth),extent) (word_add sk (word off),bytesout) /\
    ALL (nonoverlapping (word pc,libmldsa_size)) [word_sub sp (word depth),extent;word_add sk (word off),bytesout] ==>
    ?delta. !e mc ms rb. ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc mc ms rb) /\
          read PC s=word(pc+entry) /\ read SP s=sp /\ read S1 s=sk /\ live s /\ inputs s /\ read events s=e)
     (\s. read PC s=word(pc+exit) /\ outputs s /\ read events s=APPEND delta e /\
           memaccess_inbounds delta [word_sub sp (word depth),extent;word_add sk (word off),bytesout]
                                   [word_sub sp (word depth),depth;word_add sk (word off),bytesout])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word depth),depth);
                                                   memory :> bytes(word_add sk (word off),bytesout)])` in
  let guard,rest=dest_imp template in
  let de,rest=dest_exists rest in let args,run=strip_forall rest in
  let stmt=list_mk_forall([sp;`pc:num`;sk],mk_imp(bind guard,
    mk_exists(de,list_mk_forall(args@[`X:num->num->int32`],bind run)))) in
  let top=addr base depth and buf j=addr base (depth+el j bufs) and dst j=addr sk (off+size*j) in
  let stack=WORD_RULE(vsubst[top,`p:int32`;num depth,`depth:num`] `word_sub p (word depth):int32=base`) in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES;MULT_CLAUSES;stack] in
  let exec=MLDSA_SIGNING_EXEC ("keypair_pack_s_"^string_of_int entry)(entry,entry+16*length bufs) in
  let call j=let k=1+5*j in RV32_IMAGE_STEPS_TAC exec(k--(k+2)) THEN
    RV32_JALR_STEP_TAC exec (vsubst[num target,`target:num`] `word(pc+target):int32`) (k+3) THEN
    MLDSA_SPONGE_CALL_TAC ~simps:ar exec "pack" [`read events s`;dst j;buf j;poly j;`pc:num`;top;`read RA s`;`mc:num`;`ms:num`;`rb:num`] (k+4) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith ("open secret packing interface " ^
    String.concat ", " (map (fun t->string_of_term t ^ " " ^ string_of_type(type_of t)) (frees stmt) @ map string_of_type (type_vars_in_term stmt))) in
  prove(stmt,X_CHOOSE_THEN(mk_var("pack",type_of(fst(dest_exists(concl callee))))) (LABEL_TAC "pack")callee THEN
    WORD_FORALL_OFFSET_TAC depth THEN X_GEN_TAC base THEN REPEAT GEN_TAC THEN
    REWRITE_TAC(ar@[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`mc:num`;`ms:num`;`rb:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    MAP_EVERY(fun j->SUBGOAL_THEN(vsubst[buf j,`p:int32`;poly j,`x:num->int32`]
      `!i. i<256 ==> read(memory :> bytes32(word_add p (word(4*i)))) s0=x i`)
      (fun th->ASSUME_TAC th THEN ASSUME_TAC(REWRITE_RULE ar th)) THENL
      [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MLDSA_RV32_READ_POLY_COEFF THEN ASM_REWRITE_TAC[ETA_AX];ALL_TAC])lanes THEN
    MAP_EVERY call lanes THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
