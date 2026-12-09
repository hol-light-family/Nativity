(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/dec_select_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_pk.ml";;
needs "mlkem/riscv/clang21_O2/proofs/shake256_32_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_spec.ml";;
needs "mlkem/riscv/lib/dec_fallback.ml";;
needs "mlkem/riscv/clang21_O2/proofs/dec_copy_z_spec.ml";;

let dec_fallback_terms k =
  let first = el(k-2) [0x9d40;0xd08c;0x4a84] and ctlen = el(k-2) [768;1088;1568] in
  let buf = if k=2 then 0 else 32 and off = el(k-2) [1600;321;1089] in
  let key = buf+ctlen+32 in
  let regs = zip (if k=2 then [`S3`;`S4`;`S6`] else [`S6`;`S3`;`S5`])
       (map(fun s -> mk_var(s,type_of `A0`)) ["zreg";"limitreg";"statusreg"]) in
  let nums = ["entry",first;"zoff",off;"boff",buf;"ctlen",ctlen;"slen",ctlen+32;
    "keyoff",key;"limit",key+32;"fallback",key+64;"ctoff",buf+32;
    "copy1",first+372;"after1",first+376;"shake",first+400;"aftershake",first+404;
    "loop",first+416;"br",first+456;"exit",first+460;"copy2",first+476;"after2",first+480;
    "last",first+484;"common",el(k-2) [0x9c78;0xcfc4;0x49bc]] in
  vsubst((`[S4;S5;S6;S7;S8;S9;S10;S11]`,mk_var("savedregs",type_of `[S4]`))::
         (`S2`,mk_var("ctreg",type_of `S2`))::regs @ map(fun (s,n) -> mk_small_numeral n,mk_var(s,`:num`)) nums);;

let dec_fallback_stmt k = rv32_dec_fallback_stmt (dec_fallback_terms k) `rv32im_mlkem_multilevel_O2_image`;;
let dec_fallback_safe_stmt k = dec_safe_stmt (dec_fallback_stmt k) ["c";"z";"key"]
  (fun post -> [hd post;el 1 post;last post]);;

let dec_seed_trace k =
  let at = dec_fallback_terms k in
  list_mk_abs([`p:int32`;`sp:int32`;`pc:num`],
    dec_copy_z_events (dest_small_numeral(at `zoff:num`)) (dest_small_numeral(at `boff:num`)));;

let dec_fallback_trace k = rv32_dec_fallback_trace (dec_fallback_terms k) (dec_seed_trace k);;

let RV32_DEC_VAL256_STMT =
 `!a (s:riscvstate). val(read(memory :> bytes256 a) s) = read(memory :> bytes(a,32)) s`;;

let RV32_DEC_VAL256 = assume_spec RV32_DEC_VAL256_STMT;;

let dec_stage_seed k exec functional _ =
  let at = dec_fallback_terms k and rank xs = el(k-2) xs in
  let source = at `word_add p (word zoff):int32` in
  MP_TAC(SPECL [`read events s0`;`sp:int32`;`p:int32`;vsubst[source,`zaddr:int32`] `read(memory :> bytes256 zaddr) s0`;
                  `read A0 s0`;`read A1 s0`;`pc:num`] (rank [MLKEM512_DEC_COPY_Z;MLKEM768_DEC_COPY_Z;MLKEM1024_DEC_COPY_Z])) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[WORD_ADD_0] THEN REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
    ASM_REWRITE_TAC[WORD_ADD_0] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
    (if functional then FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[RV32_DEC_VAL256] o AP_TERM `val:int256->num` o
        check(fun th -> is_eq(concl th) && type_of(lhs(concl th))= `:int256` && free_in `s1:riscvstate` (lhs(concl th)))) else ALL_TAC);;

let DEC_FALLBACK_RULE mode k =
  let exec = rv32_dec_exec k in
  rv32_dec_fallback_rule mode (dec_fallback_terms k) exec
    `rv32im_mlkem_multilevel_O2_load1` `rv32im_mlkem_multilevel_O2_image`
    MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED MLKEM_NATIVE_CLANG21_O2_IMAGE_READS MLKEM_NATIVE_CLANG21_O2_GOT_MEMCPY
    (MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_FULL,
     MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT,
     MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_SAFE)
    (MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL,
     MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT,
     MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE)
    (el(k-2) [MLKEM512_DEC_SELECT;MLKEM768_DEC_SELECT;MLKEM1024_DEC_SELECT])
    (dec_seed_trace k) 1 (dec_stage_seed k exec);;

let MLKEM512_DEC_FALLBACK = assuming_proofs (fun () -> DEC_FALLBACK_RULE Dec_joint 2);;
let MLKEM768_DEC_FALLBACK = assuming_proofs (fun () -> DEC_FALLBACK_RULE Dec_joint 3);;
let MLKEM1024_DEC_FALLBACK = assuming_proofs (fun () -> DEC_FALLBACK_RULE Dec_joint 4);;

let MLKEM512_DEC_FALLBACK_CORRECT = assuming_proofs (fun () -> DEC_FALLBACK_RULE Dec_functional 2);;
let MLKEM768_DEC_FALLBACK_CORRECT = assuming_proofs (fun () -> DEC_FALLBACK_RULE Dec_functional 3);;
let MLKEM1024_DEC_FALLBACK_CORRECT = assuming_proofs (fun () -> DEC_FALLBACK_RULE Dec_functional 4);;

let MLKEM512_DEC_FALLBACK_SAFE = assuming_proofs (fun () -> DEC_FALLBACK_RULE Dec_safety 2);;
let MLKEM768_DEC_FALLBACK_SAFE = assuming_proofs (fun () -> DEC_FALLBACK_RULE Dec_safety 3);;
let MLKEM1024_DEC_FALLBACK_SAFE = assuming_proofs (fun () -> DEC_FALLBACK_RULE Dec_safety 4);;
