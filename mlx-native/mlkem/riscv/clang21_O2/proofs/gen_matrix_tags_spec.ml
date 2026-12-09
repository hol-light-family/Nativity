(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;

(* Each group writes only four 16-bit suffixes. The same prefix can
   therefore be used by successive groups without another seed copy. *)
let RV32_GEN_MATRIX_TAGS_RULE k group transposed =
  let entry,branch,taken,join,call = match k,group with
    | 3,0 -> 0xb9f4,0xb9f4,0xba14,0xba2c,0xba48
    | 3,1 -> 0xba4c,0xba50,0xba70,0xba88,0xbaac
    | 4,0 -> 0x2d9c,0x2d9c,0x2dbc,0x2dd4,0x2df0
    | 4,1 -> 0x2df4,0x2df4,0x2e18,0x2e34,0x2e54
    | 4,2 -> 0x2e58,0x2e58,0x2e7c,0x2e98,0x2ed0
    | 4,3 -> 0x2ed4,0x2ed4,0x2ef0,0x2f04,0x2f4c
    | _ -> failwith "No such group of four matrix entries" in
  let n=1+(branch-entry)/4+(call-join)/4+
        (if transposed then (taken-branch-4)/4 else (join-taken)/4) in
  let exec=MLKEM_RANDOM_WRAPPER_EXEC ("mlkem"^string_of_int(256*k)^"_gen_matrix") in
  let num=mk_small_numeral and state=`s:riscvstate` in
  let addr p n = if n=0 then p else vsubst[p,`p:int32`;num n,`n:num`] `word_add p (word n):int32` in
  let pc n=vsubst[num n,`n:num`] `word(pc+n):int32` in
  let equal r p=mk_eq(list_mk_icomb "read" [r;state],p) in
  let inputs=mk_list(map(fun j->addr `a:int32` (512*(4*group+j))) (0--3)@[`sp:int32`],`:int32`) in
  let tag j=let idx=4*group+j in let i=idx/k and h=idx mod k in if transposed then i+256*h else h+256*i in
  let loc j=addr `sp:int32` (32+64*j) in
  let tags=map(fun j -> vsubst[loc j,`p:int32`;num(tag j),`tag:num`]
                  `read(memory :> bytes16 p) s=word tag`) (0--3) in
  let changed=if (k,group)=(3,1) then [`S2`] else if (k,group)=(4,3) then [`S1`] else [] in
  let regs=mk_list([`PC`;`RA`;`A0`;`A1`;`A2`;`A3`;`A4`]@changed,type_of `PC`) in
  let writes=mk_list(map(fun j -> vsubst[loc j,`p:int32`] `memory :> bytes(p,2)`) (0--3),
                     type_of `memory :> bytes(sp:int32,2)`) in
  let frame=vsubst[regs,`rs:((riscvstate,int32)component)list`;writes,`ws:((riscvstate,num)component)list`]
    `MAYCHANGE (rs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,,
     MAYCHANGE (ws:((riscvstate,num)component)list)` in
  let pre=mk_abs(state,list_mk_conj[`aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1`;
    equal `PC` (pc entry);`read SP s=sp`;`read S1 s=a`;`read S2 s=v`;`read events s=e`]) in
  let post=mk_abs(state,list_mk_conj([equal `PC` `word(pc+mlkem_poly_rej_uniform_x4):int32`; equal `RA` (pc(call+4));
    list_mk_icomb "C_ARGUMENTS" [inputs;state]] @ map(fun r->equal r `sp:int32`) changed @ tags @
    [`?es. read events s=APPEND es e /\ es=f sp (pc:num) /\ memaccess_inbounds es [] [sp:int32,226]`])) in
  let domain=list_mk_conj[(if transposed then `~(v=word 0:int32)` else `v=word 0:int32`);
    `aligned 4 (word pc:int32)`;`aligned 2 (sp:int32)`;`nonoverlapping (sp:int32,226) (word pc,libmlkem_size)`] in
  let stmt=mk_exists(`f:int32->num->(32 address_uarch_event)list`,
     list_mk_forall([`e:(32 address_uarch_event)list`;`sp:int32`;`a:int32`;`v:int32`;`pc:num`],
         mk_imp(domain,list_mk_icomb "ensures" [`riscv`;pre;post;frame]))) in
  if frees stmt <> [] || type_vars_in_term stmt <> [] then failwith "Open matrix tag statement";
  prove(stmt, W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--n) THEN
    RV32_JALR_STEP_TAC exec `word(pc+mlkem_poly_rej_uniform_x4):int32` (n+1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[C_ARGUMENTS;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
    W(fun (_,w)->let _,b=dest_exists w in EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,
       `e:(32 address_uarch_event)list`](lhs(hd(conjuncts b))))) THEN
    REWRITE_TAC[APPEND] THEN CONJ_TAC THENL [UNIFY_REFL_TAC;DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;

let RV32_GEN_MATRIX_TAGS_K3 = assuming_proofs (fun () -> map (fun g -> map (RV32_GEN_MATRIX_TAGS_RULE 3 g) [false;true]) (0--1));;
let RV32_GEN_MATRIX_TAGS_K4 = assuming_proofs (fun () -> map (fun g -> map (RV32_GEN_MATRIX_TAGS_RULE 4 g) [false;true]) (0--3));;
