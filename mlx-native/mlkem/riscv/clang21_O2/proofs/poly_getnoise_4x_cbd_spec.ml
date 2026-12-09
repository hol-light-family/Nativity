(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/poly_cbd_fips_spec.ml";;

(* Start after SHAKE256x4 returns. Each lane receives the prefix of the
   stream required by its eta. The mixed 512 function unconditionally
   processes lanes 2 and 3 with CBD2. *)
let RV32_NOISE_CBD_RULE symbol size mixed skip =
  let n = mk_small_numeral and entry = layout symbol in
  let lanes = if skip then 0--2 else 0--3 in
  let eta j = if size=128 || (mixed && j>=2) then 2 else 3 in
  let out j = mk_comb(`out:num->int32`,n j) and data j = mk_comb(`d:num->byte list`,n j) in
  let src j = vsubst[n(288+size*j),`off:num`] `word_add sp (word off):int32` in
  let pre,post = `s:riscvstate`,`e:(32 address_uarch_event)list` in
  let stmt = vsubst[n(entry+(if mixed then 0x264 else 0x25c)),`first:num`;
                    n(entry+(if mixed then 0x2a4 else 0x2a0)),`last:num`;
                    (if skip then `out 3 = word 0:int32` else if mixed then `T` else `~(out 3 = word 0:int32)`),
                    `TEST:bool`; n(288+4*size),`total:num`]
    `TEST /\ aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\ aligned 32 sp /\
      ALIGN /\ LENS /\ PAIRWISE nonoverlapping WRITES /\
      ALLPAIRS nonoverlapping WRITES [word pc,libmlkem_size; sp,total]
      ==> ensures riscv
         (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
              read PC s = word(pc+first) /\ read SP s = sp /\ LIVE s /\ INPUT s /\ read events s = e)
         (\s. read PC s = word(pc+last) /\ OUTPUT s /\
              (?es. read events s = APPEND es e /\ es = f (out 0:int32) (out 1) (out 2) (out 3) sp pc /\
                    memaccess_inbounds es [sp,total] WRITES))
         FRAME` in
  let registers = if mixed then [`S4`,out 0;`S3`,out 1;`S2`,out 2;`S5`,src 1;`S6`,src 2;`S7`,src 3]
                  else [`S4`,out 0;`S3`,out 1;`S2`,out 3;`S6`,src 1;`S7`,src 2;`S5`,src 3] in
  let live = list_mk_conj((vsubst[out(if mixed then 3 else 2),`p:int32`]
                       `read(memory :> bytes32(word_add sp (word 28))) s = p:int32`)::
     map (fun (r,p) -> vsubst[r,`reg:(riscvstate,int32)component`;p,`p:int32`]
                             `read reg (s:riscvstate) = p:int32`) registers) in
  let input j = vsubst[src j,`p:int32`;n(64*eta j),`size:num`;data j,`l:byte list`]
                     `read(memory :> bytes(p,size)) s = num_of_bytelist l` in
  let output j = vsubst[out j,`p:int32`;n(eta j),`eta:num`;data j,`l:byte list`]
    `!i. i < 256 ==> let x = ival(read(memory :> bytes16(word_add p (word(2*i)))) s) in
                       (x == coeff i (mlkem_cbd eta l)) (mod &3329) /\ abs x <= &eta` in
  let pred fn = mk_abs(pre,list_mk_conj(map fn lanes)) in
  let writes = mk_list(map (fun j -> mk_pair(out j,`512`)) lanes,`:int32#num`) in
  let cell = `\p:int32. memory :> bytes(p,512)` in
  let may = vsubst[mk_list(map (fun j -> rand(concl(BETA_CONV(mk_comb(cell,out j))))) lanes,
                           `:(riscvstate,num)component`),`cs:((riscvstate,num)component)list`]
                   `MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (cs:((riscvstate,num)component)list)` in
  let stmt = vsubst [mk_abs(pre,live),`LIVE:riscvstate->bool`;pred input,`INPUT:riscvstate->bool`;
    pred output,`OUTPUT:riscvstate->bool`;writes,`WRITES:(int32#num)list`;
    list_mk_conj(map(fun j -> mk_comb(`aligned 2:int32->bool`,out j)) lanes),`ALIGN:bool`;
    list_mk_conj(map(fun j -> mk_eq(mk_comb(`LENGTH:(byte list)->num`,data j),n(64*eta j))) lanes),`LENS:bool`;
    may,`FRAME:riscvstate->riscvstate->bool`] stmt in
  let regs = map (fun j -> mk_var("r"^string_of_int j,`:int32`)) (0--3) in
  let stmt = subst (zip regs (map out (0--3))) stmt in
  let out j = el j regs in
  let f = find (fun v -> fst(dest_var v)="f") (frees stmt) in
  let claim = mk_exists(f,list_mk_forall([post;`sp:int32`] @ regs @ [`d:num->byte list`;
                                             `pc:num`;`mc:num`;`mf:num`;`mr:num`],stmt)) in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC symbol in
  let bind label th = X_CHOOSE_THEN(mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let call j =
    let jump = 4+5*j+(if j=3 && not mixed then 1 else 0) in
    let begin_at = if j=3 && not mixed then jump-4 else jump-3 in
    RV32_IMAGE_STEPS_TAC exec (begin_at--(jump-1)) THEN
    RV32_JALR_STEP_TAC exec (vsubst[n(layout("mlkem_poly_cbd" ^ string_of_int(eta j))),`off:num`]
                                     `word(pc+off):int32`) jump THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (mk_var("s"^string_of_int jump,`:riscvstate`)) THEN
    RV32_RANDOM_CALL_TAC ~simps:[LET_DEF;LET_END_DEF] exec ("cbd" ^ string_of_int(eta j))
       [`read events s`;out j;src j;data j;`pc:num`;`mc:num`;`mf:num`;`mr:num`;`read RA s`] (jump+1) in
  prove(claim,
    bind "cbd2" MLKEM_NATIVE_POLY_CBD2_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    bind "cbd3" MLKEM_NATIVE_POLY_CBD3_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; ALL; PAIRWISE; ALLPAIRS; NONOVERLAPPING_CLAUSES;
                MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
                         MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN MAP_EVERY call lanes THEN
    (if skip then RV32_IMAGE_STEPS_TAC exec [16] else ALL_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    REPEAT CONJ_TAC THEN FIRST
     [W(fun (_,w) -> let _,b = dest_exists w in
        EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,post] (lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND; GSYM APPEND_ASSOC; APPEND_NIL] THEN CONJ_TAC THENL
       [UNIFY_REFL_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC];
      MONOTONE_MAYCHANGE_TAC]);;

let MLKEM512_NOISE4_CBD = assuming_proofs (fun () -> RV32_NOISE_CBD_RULE "mlkem512_poly_getnoise_eta1_4x" 192 false false);;
let MLKEM512_NOISE4_CBD_THREE = assuming_proofs (fun () -> RV32_NOISE_CBD_RULE "mlkem512_poly_getnoise_eta1_4x" 192 false true);;
let MLKEM768_NOISE4_CBD = assuming_proofs (fun () -> RV32_NOISE_CBD_RULE "mlkem768_poly_getnoise_eta1_4x" 128 false false);;
let MLKEM768_NOISE4_CBD_THREE = assuming_proofs (fun () -> RV32_NOISE_CBD_RULE "mlkem768_poly_getnoise_eta1_4x" 128 false true);;
let MLKEM1024_NOISE4_CBD = assuming_proofs (fun () -> RV32_NOISE_CBD_RULE "mlkem1024_poly_getnoise_eta1_4x" 128 false false);;
let MLKEM1024_NOISE4_CBD_THREE = assuming_proofs (fun () -> RV32_NOISE_CBD_RULE "mlkem1024_poly_getnoise_eta1_4x" 128 false true);;
let MLKEM512_NOISE1122_CBD = assuming_proofs (fun () -> RV32_NOISE_CBD_RULE "mlkem512_poly_getnoise_eta1122_4x" 192 true false);;
