(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/indcpa_dec_spec.ml";;
needs "mlkem/riscv/lib/check_pk.ml";;
needs "mlkem/riscv/lib/dec_slices.ml";;
needs "mlkem/riscv/lib/basemul_spec.ml";;
needs "mlkem/lib/mlkem_native_indcpa_dec.ml";;
needs "lib/layout.ml";;

module Rv32_indcpa_dec (Image : sig
  val segment : thm
  val code : thm list
  val loaded : thm
  val reads : thm
  val got_memset : thm
  val memset_safe : thm
  val memset_correct : thm
  val callees : int -> (string * thm) list
  (* Scratch below the vector decoder, scalar decoder and base multiplication. *)
  val frames : int -> int * int * int
end) = struct

(* Each row gives the JALR sites of the ten polynomial operations and
   the five calls that erase the temporaries. K4 needs extra instructions
   to materialize local addresses and the 2048-byte wipe size. *)
let indcpa_dec_sites k =
  let entry = layout("mlkem" ^ string_of_int(256*k) ^ "_indcpa_dec") in
  let offsets = match k with
    | 2 -> [0x50;0x64;0x78;0x88;0xa0;0xc0;0xcc;0xdc;0xe8;0xf8;
            0x10c;0x120;0x134;0x148;0x160]
    | 3 -> [0x54;0x68;0x7c;0x8c;0xa4;0xc4;0xd0;0xe0;0xec;0xfc;
            0x110;0x124;0x138;0x14c;0x164]
    | 4 -> [0x60;0x74;0x90;0xa4;0xc0;0xe8;0xf4;0x104;0x110;0x120;
            0x134;0x148;0x15c;0x17c;0x198]
    | _ -> failwith "indcpa_dec_sites" in
  map ((+) entry) offsets;;

let indcpa_dec_targets k =
  let name s = "mlkem" ^ string_of_int(256*k) ^ "_" ^ s in
  [name "polyvec_decompress_du"; (if k=4 then "mlkem_poly_decompress_d5" else "mlkem_poly_decompress_d4");
   name "polyvec_frombytes";name "polyvec_ntt";name "polyvec_mulcache_compute";
   name "polyvec_basemul_acc_montgomery_cached";"mlkem_poly_invntt_tomont";"mlkem_poly_sub";
   "mlkem_poly_reduce";"mlkem_poly_tomsg"] @ replicate "plt_memset" 5;;

let indcpa_dec_exec k =
  RISCV_IMAGE_EXEC_RULE Image.segment (layout "load1") (el (k-2) Image.code)
    (layout_range("mlkem" ^ string_of_int(256*k) ^ "_indcpa_dec"));;

let indcpa_dec_address k =
  let du,_,base = Image.frames k in
  let extra = 32+256*k in
  vsubst (map (fun (n,v) -> mk_small_numeral n,mk_var(v,`:num`))
    [extra,"poff";extra+512,"voff";extra+1024,"soff";extra+1024+512*k,"uoff";
     1280*k+1088,"localdepth";base,"baseframe";du,"duframe";
     512*k,"vecsize";256*k,"cachesize"]);;

let indcpa_dec_trace k =
  let at t = indcpa_dec_terms k (indcpa_dec_address k t) in
  let sites = indcpa_dec_sites k in
  let head = mk_var("work",`:int32`) in
  let local n = mk_comb(mk_comb(`word_add:int32->int32->int32`,head),mk_comb(`word:num->int32`,n))
  and below n = mk_comb(mk_comb(`word_sub:int32->int32->int32`,head),mk_comb(`word:num->int32`,n)) in
  let _,dv,_ = Image.frames k in
  let traces = [
    "du_trace",[`c:int32`;local `uoff:num`;`pc:num`;below `duframe:num`];
    "dv_trace",([`word_add c (word ubytes):int32`;local `voff:num`;`pc:num`] @
                (if dv=0 then [] else [below(mk_small_numeral dv)]));
    "decode",[`sk:int32`;local `soff:num`;`pc:num`;below `16:num`];
    "ntt",[local `uoff:num`;`pc:num`;below `48:num`];
    "cache",[local `32:num`;local `uoff:num`;`pc:num`;below `16:num`];
    "basemul",[local `poff:num`;local `soff:num`;local `uoff:num`;local `32:num`;`pc:num`;below `baseframe:num`];
    "invntt",[local `poff:num`;`pc:num`;below `48:num`];
    "subtract",[local `poff:num`;local `voff:num`;`pc:num`];
    "reduce",[local `voff:num`;`pc:num`];
    "tomsg",[local `voff:num`;`m:int32`;`pc:num`]] in
  let wipes = map (fun (off,len) -> "wipe",[`pc:num`;local off;`word 0:int32`;mk_comb(`word:num->int32`,len)])
     [`32`,`cachesize:num`;`poff:num`,`512`;`voff:num`,`512`;`soff:num`,`vecsize:num`;`uoff:num`,`vecsize:num`] in
  let evt = `:32 address_uarch_event` in
  let target q = vsubst [mk_small_numeral q,`q:num`] `word(pc+q):int32` in
  let regs op = mk_list(map (fun i -> vsubst [mk_small_numeral(4*i),`off:num`] op) (rev(1--8)),evt) in
  let enter = regs `EventStore(word_sub sp (word off):int32,4)`
  and leave = regs `EventLoad(word_sub sp (word off):int32,4)` in
  let jump src dst = list_mk_comb(`EventJump:int32#int32#bool->32 address_uarch_event`,
     [mk_pair(target src,mk_pair(dst,`T`))]) in
  let part site (name,(label,args)) =
    let args = map at args @ [target(site+4)] in
    let f = mk_var(label,itlist (mk_fun_ty o type_of) args `:(32 address_uarch_event)list`) in
    [list_mk_comb(f,args);mk_list([jump site (target(layout name))],evt)] in
  let pairs = map2 part sites (zip (indcpa_dec_targets k) (traces @ wipes)) in
  let ret = jump (last sites+48) `ra:int32` in
  let all = list_mk_icomb "CONS" [ret;leave] :: flat(rev pairs) @ [enter] in
  let body = vsubst [mk_list(all,type_of enter),`parts:((32 address_uarch_event)list)list`]
                    `ITLIST APPEND parts []:(32 address_uarch_event)list` in
  list_mk_abs([`m:int32`;`c:int32`;`sk:int32`;`pc:num`;`sp:int32`;`ra:int32`],
    vsubst[at `word_and (word_sub sp (word localdepth)) (word 4294967264):int32`,head] body);;

let RV32_DEC_CIPHERTEXT_TAC k =
  let at = indcpa_dec_terms k in
  FIRST_ASSUM(fun th -> if can (term_match [`c:int32`;`ct:byte list`]
      (at `read(memory :> bytes(c,ctlen)) s = num_of_bytelist ct`)) (concl th)
    then ASSUME_TAC(REWRITE_RULE[GSYM READ_COMPONENT_COMPOSE]
         (REWRITE_RULE[READ_COMPONENT_COMPOSE;READ_BYTES_MOD;ARITH_RULE(at `MIN ctlen ubytes=ubytes`)]
           (AP_THM(AP_TERM `(MOD):num->num->num` (REWRITE_RULE[READ_COMPONENT_COMPOSE] th))
                   (at `2 EXP (8*ubytes)`)))) else NO_TAC) THEN
  MP_TAC(SPECL [`c:int32`;`ct:byte list`;at `ubytes:num`;at `vbytes:num`;`s0:riscvstate`]
               RV32_DEC_CT_SLICE) THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC;;

let RV32_DEC_ALIGN = prove
 (`!sp:int32. aligned 16 sp ==> word_and (word_add sp (word 64)) (word 4294967264) =
               word_add sp (word(if aligned 32 sp then 64 else 48))`,
  REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN GEN_TAC THEN COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
  W(fun (_,w) -> ACCEPT_TAC(BITBLAST_RULE w)));;

let RV32_DEC_INIT_TAC trace k exec =
  let depth = 1280*k+1152 in
  MAP_EVERY X_GEN_TAC [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] THEN
  DISCH_THEN(fun th ->
    let put,contract = if trace then CHECKPK_CHOOSE_TAC "wipe", Image.memset_safe
                       else LABEL_TAC "wipe", Image.memset_correct in
    put (MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] contract) th)) THEN
  MAP_EVERY (fun (n,th) -> CHECKPK_CHOOSE_TAC n th) (Image.callees k) THEN
  (if trace then EXISTS_TAC(indcpa_dec_trace k) THEN X_GEN_TAC `e:(32 address_uarch_event)list` else ALL_TAC) THEN
  MAP_EVERY X_GEN_TAC [`m:int32`;`c:int32`;`sk:int32`;`dk:byte list`;`ct:byte list`;`pc:num`;`mc:num`;`mr:num`] THEN
  WORD_FORALL_OFFSET_TAC depth THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
  REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC ("initial_" ^ name_of r) r) [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`] THEN
  ENSURES_INIT_TAC "s0" THEN RV32_DEC_CIPHERTEXT_TAC k THEN
  SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP Image.got_memset) THEN
  SUBGOAL_THEN (vsubst[lhs(concl Image.segment),`code:byte list`]
      `aligned_bytes_loaded s0 (word(pc+load1)) (code:byte list)`) ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
                        Image.loaded) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
    MESON_TAC[DIVIDES_TRANS;EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC Image.reads THEN
  RV32_IMAGE_STEPS_TAC exec (1--(10+k)) THEN
  FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP RV32_DEC_ALIGN th])) THEN
  ABBREV_TAC `b = if aligned 32 (sp:int32) then 64 else 48` THEN
  SUBGOAL_THEN `b<=64 /\ 48<=b /\ 16 divides b` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
  SUBGOAL_THEN `aligned 16 (word_add sp (word b):int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC DIVIDES_CONV; ALL_TAC];;

(* The symbolic state index advances once for each concrete instruction
   and once for each call summarized by its subroutine theorem. *)
let indcpa_dec_step k j =
  let entry = layout("mlkem" ^ string_of_int(256*k) ^ "_indcpa_dec") in
  (el j (indcpa_dec_sites k) - entry)/4 + 1 + j;;

let RV32_DEC_JUMP_TAC k exec j =
  let i = indcpa_dec_step k j in
  let first = if j=0 then 11+k else indcpa_dec_step k (j-1)+2 in
  let state = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let off = mk_small_numeral(layout(el j (indcpa_dec_targets k))) in
  RV32_IMAGE_STEPS_TAC exec (first--(i-1)) THEN
  RV32_JALR_STEP_TAC exec (vsubst [off,`off:num`] `word(pc+off):int32`) i THEN
  (if j>=10 then ALL_TAC else RISCV_RESTORE_IMAGE_TAC Image.reads state);;

let RV32_DEC_INVOKE_TAC k exec j data =
  let i = indcpa_dec_step k j in
  let state = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let imports = [`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`] in
  let _,dv,_ = Image.frames k in
  let args = match j with
    | 8 -> data @ [`pc:num`;`read RA s`;`mc:num`;`val(mf:int32)`;`mr:num`]
    | 0 | 2 | 3 | 4 | 5 | 6 -> data @ imports @ [`read SP s`;`read RA s`]
    | 1 when dv > 0 -> data @ imports @ [`read SP s`;`read RA s`]
    | 1 | 7 | 9 -> data @ imports @ [`read RA s`]
    | _ -> [`pc:num`;`read A0 s`;`read A1 s`;`read A2 s`;`read RA s`] in
  let label = if j<10 then fst(el j (Image.callees k)) else "wipe" in
  USE_THEN label (fun th ->
    let args = if name_of(fst(dest_forall(concl th))) = "e" then `read events s`::args else args in
    MP_TAC(SPECL (map (vsubst[state,`s:riscvstate`]) args) th)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALLPAIRS; PAIRWISE; ALL; NONOVERLAPPING_CLAUSES; WORD_ADD] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
  ASM_REWRITE_TAC(C_ARGUMENTS::C_RETURN::MAYCHANGE_REGS_PERMITTED_BY_ABI::
    (if j<10 then [] else map (fun n -> WORD_REDUCE_CONV(vsubst [mk_small_numeral n,`n:num`] `val(word n:int32)`))
                            [256*k;512;512*k])) THEN
  RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(i+1));;

let indcpa_dec_decode_args k =
  let at = indcpa_dec_terms k in
  map (fun v -> [`read A0 s`;`read A1 s`;at v])
      [`num_of_bytelist ct MOD 2 EXP (8*ubytes)`;
       `num_of_bytelist(mlkem_slice ubytes vbytes ct)`;`num_of_bytelist dk`];;

let RV32_DEC_UNPACK_TAC k exec j =
  RV32_DEC_JUMP_TAC k exec j THEN RV32_DEC_INVOKE_TAC k exec j (el j (indcpa_dec_decode_args k));;

let indcpa_dec_polys k = map (indcpa_dec_terms k)
 [`\i. word((3329 * (((num_of_bytelist ct MOD 2 EXP (8*ubytes)) DIV 2 EXP (du*i)) MOD ufields)
             + uhalf) DIV ufields):int16`;
  `\i. word((3329 * ((num_of_bytelist(mlkem_slice ubytes vbytes ct) DIV 2 EXP (dv*i)) MOD vfields)
             + vhalf) DIV vfields):int16`;
  `\i. word((num_of_bytelist dk DIV 2 EXP (12*i)) MOD 2 EXP 12):int16`];;

let RV32_DEC_GHOST_TAC k name j off count =
  let v = mk_var(name,`:num->int16`) in
  let state = mk_var("s" ^ string_of_int(indcpa_dec_step k j + 1),`:riscvstate`) in
  let p = indcpa_dec_address k (vsubst [off,`off:num`]
           `word_add (word_add sp (word b)) (word off):int32`) in
  let readtm = vsubst [p,`p:int32`;state,`s:riscvstate`]
               `read(memory :> bytes16(word_add p (word(2*i)))) s` in
  let fn = mk_abs(`i:num`,readtm) in
  let fact = mk_forall(`i:num`,mk_imp(vsubst [mk_small_numeral count,`count:num`] `i<count`,
                                    mk_eq(readtm,mk_comb(v,`i:num`)))) in
  SUBGOAL_THEN (mk_exists(v,fact)) (X_CHOOSE_TAC v) THENL [EXISTS_TAC fn THEN REWRITE_TAC[];ALL_TAC];;

let RV32_DEC_TRANSFORM_TAC k exec j =
  let ud,vd,ss = match indcpa_dec_polys k with [u;v;s] -> u,v,s | _ -> fail() in
  let data,ghost = match j with
   | 3 -> [`read A0 s`;ud], Some("UH",`uoff:num`,256*k)
   | 4 -> [`read A0 s`;`read A1 s`;`UH:num->int16`], Some("MC",`32`,128*k)
   | 5 -> [`read A0 s`;`read A1 s`;`read A2 s`;`read A3 s`;ss;`UH:num->int16`;`MC:num->int16`],
          Some("WP",`poff:num`,256)
   | 6 -> [`read A0 s`;`WP:num->int16`], Some("WI",`poff:num`,256)
   | 7 -> [`read A0 s`;`read A1 s`;vd;`WI:num->int16`], None
   | 8 -> [`read A0 s`;vsubst [vd,`vd:num->int16`] `\i. word_sub (vd i) ((WI:num->int16)i)`],
          Some("VR",`voff:num`,256)
   | 9 -> [`read A0 s`;`read A1 s`;`VR:num->int16`], None
   | _ -> failwith "RV32_DEC_TRANSFORM_TAC" in
  RV32_DEC_JUMP_TAC k exec j THEN RV32_DEC_INVOKE_TAC k exec j data THEN
  match ghost with None -> ALL_TAC | Some(name,off,count) -> RV32_DEC_GHOST_TAC k name j off count;;

let indcpa_dec_result k =
  let th = el (k-2) [MLKEM_KPKE_DECRYPT_K2_RESULT;MLKEM_KPKE_DECRYPT_K3_RESULT;MLKEM_KPKE_DECRYPT_K4_RESULT] in
  BETA_RULE(SPECL ([`dk:byte list`;`ct:byte list`] @ indcpa_dec_polys k @
           [`UH:num->int16`;`MC:num->int16`;`WP:num->int16`;`WI:num->int16`;`VR:num->int16`]) th);;

let indcpa_dec_fact k j = el j (conjuncts(lhand(concl(indcpa_dec_result k))));;

let RV32_DEC_U_BOUND k =
  let at = indcpa_dec_terms k in
  prove(at `!v. abs(ival(word((3329*(v MOD ufields)+uhalf) DIV ufields):int16)) <= &8191`,
    GEN_TAC THEN SUBGOAL_THEN (at `v MOD ufields < ufields`) ASSUME_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN (at `(3329*(v MOD ufields)+uhalf) DIV ufields < 3329`) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[IVAL_WORD_SMALL; ARITH_RULE `x<3329 ==> x<32768`;INT_ABS_NUM;INT_OF_NUM_LE] THEN ASM_ARITH_TAC);;

let RV32_DEC_NTT_POST_TAC k =
  let at = indcpa_dec_terms k in
  SUBGOAL_THEN (indcpa_dec_fact k 3) ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`;`i:num`] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) && can(find_term ((=) `forward_ntt`)) (concl th)
      && free_in `sp:int32` (concl th) then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RV32_DEC_U_BOUND k]; DISCH_THEN(MP_TAC o SPEC `i:num`)] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN (at `256*j+i<count`) ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LET_DEF;LET_END_DEF; ARITH_RULE `512*j+2*i=2*(256*j+i)`]; ALL_TAC];;

let RV32_DEC_CACHE_POST_TAC k =
  SUBGOAL_THEN (indcpa_dec_fact k 4) ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`;`p:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN (vsubst [mk_small_numeral(128*k),`n:num`] `128*j+p<n`) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) && can(find_term ((=) `mulcache`)) (concl th)
      && free_in `sp:int32` (concl th) then
      let row = MATCH_MP (SPEC `j:num` th) (ASSUME(vsubst [mk_small_numeral k,`k:num`] `j<k`)) in
      MP_TAC(CONJUNCT1(REWRITE_RULE[LET_DEF;LET_END_DEF;mulcache;INT_CONG_RREM]
              (MATCH_MP (SPEC `p:num` row) (ASSUME `p<128`)))) else NO_TAC) THEN
    ASM_SIMP_TAC[ARITH_RULE `256*j+2*p=2*(128*j+p)`;GSYM ADD_ASSOC];ALL_TAC];;

let RV32_DEC_SS_BOUND = prove
 (`!v. abs(ival(word(v MOD 4096):int16)) <= &4096`,
  GEN_TAC THEN SUBGOAL_THEN `v MOD 4096 < 4096` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  ASM_SIMP_TAC[IVAL_WORD_SMALL; ARITH_RULE `x<4096 ==> x<32768`; INT_ABS_NUM;INT_OF_NUM_LE] THEN ASM_ARITH_TAC);;

let RV32_DEC_PRODUCT_POST_TAC k =
  SUBGOAL_THEN (indcpa_dec_fact k 5) ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `2*p<256 /\ 2*p+1<256` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) && can(find_term((=) `rv32_basemul_ok`)) (concl th)
       && free_in `sp:int32` (concl th) then
       MP_TAC(REWRITE_RULE[rv32_basemul_ok;RV32_DEC_SS_BOUND;NUM_REDUCE_CONV `2 EXP 12`]
                (MATCH_MP (SPEC `p:num` th) (ASSUME `p<128`))) else NO_TAC) THEN
    REWRITE_TAC[rv32_basemul_sum;rv32_basemul_slice;el (k-2) [ISUM_LT_2;ISUM_LT_3;ISUM_LT_4]] THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV NUM_DIV_CONV THENC
             DEPTH_CONV NUM_MOD_CONV THENC DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[ADD_CLAUSES;MULT_CLAUSES;GSYM ADD_ASSOC] THEN
    ASM_SIMP_TAC[ARITH_RULE `4*p=2*(2*p)`; ARITH_RULE `4*p+2=2*(2*p+1)`;NUM_REDUCE_CONV `2 EXP 12`;
                 INT_ADD_AC]; ALL_TAC];;

let RV32_DEC_POLY_POST_TAC k fact j marker =
  let state = mk_var("s" ^ string_of_int(indcpa_dec_step k j+1),`:riscvstate`) in
  SUBGOAL_THEN (indcpa_dec_fact k fact) ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) && free_in state (concl th) && can(find_term ((=) marker)) (concl th)
      then MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF;o_DEF]
              (MATCH_MP (SPEC `i:num` th) (ASSUME `i<256`))) else NO_TAC) THEN
    ASM_SIMP_TAC[]; ALL_TAC];;

let RV32_DEC_MESSAGE_TAC k =
  let at = indcpa_dec_terms k and result = indcpa_dec_result k in
  FIRST_X_ASSUM(fun th -> if is_imp(concl th) && free_in `VR:num->int16` (concl th) &&
    can(find_term (fun t -> is_const t && fst(dest_const t)="nsum")) (concl th) then MP_TAC th else NO_TAC) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC VAL_LT_OF_IVAL_REM THEN
    EXISTS_TAC(vsubst [el 1 (indcpa_dec_polys k),`v:num->int16`] `ival(word_sub (v i) ((WI:num->int16)i))`) THEN
    ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC result THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM(NUM_REDUCE_CONV(at `2 EXP du`));
       GSYM(NUM_REDUCE_CONV(at `2 EXP dv`)); GSYM ADD_ASSOC] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[DIV_MOD_EXP_LOW; ARITH_RULE(at `i<count ==> du*i+du<=8*ubytes`)];
    DISCH_TAC];;

let RV32_DEC_WIPE_TAC k exec j =
  RV32_DEC_JUMP_TAC k exec j THEN RV32_DEC_INVOKE_TAC k exec j [];;

let RV32_DEC_SUB_OFFSET_CONV tm =
  match tm with
  | Comb(Comb(Const("word_sub",_),Comb(Comb(Const("word_add",_),p),Comb(Const("word",_),m))),Comb(Const("word",_),n))
    when is_numeral m && is_numeral n && dest_small_numeral n <= dest_small_numeral m ->
      let off = mk_small_numeral(dest_small_numeral m - dest_small_numeral n) in
      WORD_RULE(mk_eq(tm,mk_comb(mk_comb(`word_add:int32->int32->int32`,p),mk_comb(`word:num->int32`,off))))
  | _ -> failwith "RV32_DEC_SUB_OFFSET_CONV";;

let RV32_DEC_NORMALIZE_TAC =
  let norm = REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THENC DEPTH_CONV NUM_ADD_CONV THENC
             DEPTH_CONV RV32_DEC_SUB_OFFSET_CONV THENC REWRITE_CONV[WORD_ADD_0] in
  RULE_ASSUM_TAC(CONV_RULE norm) THEN CONV_TAC norm;;

let RV32_DEC_FINAL_TAC k exec =
  let ret = indcpa_dec_step k 14 in
  RV32_IMAGE_STEPS_TAC exec ((ret+2)--(ret+13)) THEN ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN ASM_REWRITE_TAC[];;

let RV32_DEC_BOUNDS_TAC =
  ASM_CASES_TAC `aligned 32 (sp:int32)` THEN
  FIRST_ASSUM(fun alignment -> if concl alignment = `aligned 32 (sp:int32)` ||
                                 concl alignment = `~aligned 32 (sp:int32)` then
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o REWRITE_RULE[alignment] o check(fun th ->
      is_eq(concl th) && rhs(concl th) = `b:num`)) else NO_TAC) THEN
  RV32_DEC_NORMALIZE_TAC;;

let RV32_DEC_TRACE_TAC =
  W(fun (_,w) -> let _,body=dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts body)))) THEN
  REWRITE_TAC[ITLIST;GSYM APPEND_ASSOC;APPEND;APPEND_NIL] THEN
  RV32_DEC_BOUNDS_TAC THEN ASM_SIMP_TAC[RV32_DEC_ALIGN] THEN RV32_DEC_NORMALIZE_TAC THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC;;
let RV32_INDCPA_DEC_TAC trace k =
  let exec = indcpa_dec_exec k in
  RV32_DEC_INIT_TAC trace k exec THEN MAP_EVERY (RV32_DEC_UNPACK_TAC k exec) (0--2) THEN
  RV32_DEC_TRANSFORM_TAC k exec 3 THEN RV32_DEC_NTT_POST_TAC k THEN
  RV32_DEC_TRANSFORM_TAC k exec 4 THEN RV32_DEC_CACHE_POST_TAC k THEN
  RV32_DEC_TRANSFORM_TAC k exec 5 THEN RV32_DEC_PRODUCT_POST_TAC k THEN
  RV32_DEC_TRANSFORM_TAC k exec 6 THEN RV32_DEC_POLY_POST_TAC k 6 6 `inverse_ntt` THEN
  RV32_DEC_TRANSFORM_TAC k exec 7 THEN
  RV32_DEC_TRANSFORM_TAC k exec 8 THEN RV32_DEC_POLY_POST_TAC k 7 8 `(rem):int->int->int` THEN
  RV32_DEC_TRANSFORM_TAC k exec 9 THEN RV32_DEC_MESSAGE_TAC k THEN
  MAP_EVERY (RV32_DEC_WIPE_TAC k exec) (10--14) THEN RV32_DEC_FINAL_TAC k exec THEN
  (if trace then CONJ_TAC THENL [RV32_DEC_TRACE_TAC; ALL_TAC] else ALL_TAC) THEN
  RV32_DEC_BOUNDS_TAC THEN MONOTONE_MAYCHANGE_TAC;;

end;;
