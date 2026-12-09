(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The theorems of check_pk and check_sk stated with the input checks of     *)
(* FIPS 203 in spec/fips203/fips203.ml.                                      *)
(*                                                                           *)
(* The CORRECT theorem of mlkem<n>_check_pk is about the number n in the     *)
(* 384 * k bytes of the polynomial vector of the encapsulation key, and its  *)
(* result is 0 if all 256 * k 12-bit fields of n are below 3329 and -4       *)
(* otherwise. That of mlkem<n>_check_sk is about the encapsulation key ek    *)
(* and the number h in the decapsulation key, and its result is 0 if h is    *)
(* SHA3-256 of ek and -5 otherwise. MLKEM_CHECK_PK_FIPS203 and               *)
(* MLKEM_CHECK_SK_FIPS203 turn them into theorems about the whole key as a   *)
(* byte string:                                                              *)
(*                                                                           *)
(*  - check_pk: the encapsulation key ek of 384 * k + 32 bytes is at pk, and *)
(*    the result is 0 if mlkem_ek_check p ek (the type and modulus checks of *)
(*    Section 7.2) and -4 otherwise.                                         *)
(*  - check_sk: the decapsulation key dk of 768 * k + 96 bytes is at sk, and *)
(*    for every ciphertext c of 32 * (du * k + dv) bytes the result is 0 if  *)
(*    mlkem_decaps_check p dk c (the type checks and the hash check of       *)
(*    Section 7.3) and -5 otherwise. check_sk does not read a ciphertext:    *)
(*    c is there because mlkem_decaps_check is the check of Section 7.3 on   *)
(*    both inputs, and the check of c is its length only.                    *)
(*                                                                           *)
(* The other hypotheses, the rest of the pre- and postconditions and what    *)
(* may change are those of the CORRECT theorem.                              *)
(* ========================================================================= *)

(* This file does not depend on the instruction set, but                    *)
(* mlkem/lib/mlkem_native_fips203.ml, which it loads, needs the base of one: *)
(* load lib/arm/relative.ml, lib/x86/relative.ml or lib/riscv/relative.ml    *)
(* first, as the fips203.ml files of the builds do.                          *)

needs "mlkem/lib/mlkem_native_fips203.ml";;

(* ------------------------------------------------------------------------- *)
(* The input checks in terms of the numbers that the CORRECT theorems use.   *)
(* ------------------------------------------------------------------------- *)

let MLKEM_EK_CHECK_PREFIX = prove
 (`!k eta1 eta2 du dv (ek:byte list).
        LENGTH ek = 384 * k + 32
        ==> (mlkem_ek_check (k,eta1,eta2,du,dv) ek <=>
             !i. i < 256 * k
                 ==> ((num_of_bytelist ek MOD 2 EXP (8 * 384 * k)) DIV
                      2 EXP (12 * i)) MOD 2 EXP 12 < 3329)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MLKEM_EK_CHECK] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p ==> q <=> p ==> r)`) THEN
  DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_MOD_EXP_LOW THEN ASM_ARITH_TAC);;

let MLKEM_CHECKS_NUM_OF_BYTELIST_INJ = prove
 (`!l1 l2:byte list.
        LENGTH l1 = LENGTH l2
        ==> (num_of_bytelist l1 = num_of_bytelist l2 <=> l1 = l2)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM BYTELIST_OF_NUM_OF_BYTELIST] THEN
  ASM_REWRITE_TAC[]);;

let MLKEM_DECAPS_CHECK_HASH = prove
 (`!k eta1 eta2 du dv (dk:byte list) (c:byte list).
        LENGTH dk = 768 * k + 96 /\ LENGTH c = 32 * (du * k + dv)
        ==> (mlkem_decaps_check (k,eta1,eta2,du,dv) dk c <=>
             num_of_bytelist(mlkem_slice (768 * k + 32) 32 dk) =
             num_of_bytelist
              (sha3_256(mlkem_slice (384 * k) (384 * k + 32) dk)))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[mlkem_decaps_check; mlkem_h] THEN
  CONV_TAC(LAND_CONV SYM_CONV) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MLKEM_CHECKS_NUM_OF_BYTELIST_INJ THEN
  REWRITE_TAC[LENGTH_MLKEM_SLICE; sha3_256; LENGTH_LIST_OF_SEQ]);;

(* ------------------------------------------------------------------------- *)
(* Reading a prefix and a slice of a byte string in memory, for any state,   *)
(* and weakening the precondition of an ensures.                             *)
(* ------------------------------------------------------------------------- *)

let MLKEM_CHECKS_READ_PREFIX = prove
 (`!(m:(A,N word->byte)component) (a:N word) l n v w (s:A).
        read (m :> bytes(a,l)) s = v /\ n <= l /\ 8 * n = w
        ==> read (m :> bytes(a,n)) s = v MOD 2 EXP w`,
  REPEAT STRIP_TAC THEN EXPAND_TAC "v" THEN EXPAND_TAC "w" THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let MLKEM_CHECKS_READ_SLICE = prove
 (`!(m:(A,N word->byte)component) (a:N word) (l:byte list) len k n (s:A).
        read (m :> bytes(a,len)) s = num_of_bytelist l /\
        LENGTH l = len /\ k + n <= len
        ==> read (m :> bytes(word_add a (word k),n)) s =
            num_of_bytelist(mlkem_slice k n l)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k + n <= LENGTH(l:byte list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[MLKEM_SLICE_NUM]] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = `num_of_bytelist(l:byte list)`
    then SUBST1_TAC(SYM th) else NO_TAC) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let MLKEM_CHECKS_ENSURES_PRE = prove
 (`!(step:A->A->bool) P Q C.
        ensures step P Q C
        ==> !P'. (!s. P' s ==> P s) ==> ensures step P' Q C`,
  MESON_TAC[ENSURES_PRECONDITION_THM]);;

(* ------------------------------------------------------------------------- *)
(* The tools of the two rules: the parameter set of k, a general lemma above *)
(* for that parameter set with its numerals evaluated, and the parts of the  *)
(* CORRECT theorems.                                                         *)
(* ------------------------------------------------------------------------- *)

let MLKEM_CHECKS_PARAMS k =
  match k with
    2 -> mlkem512
  | 3 -> mlkem768
  | 4 -> mlkem1024
  | _ -> failwith "MLKEM_CHECKS_PARAMS: k is not 2, 3 or 4";;

let MLKEM_CHECKS_INSTANCE gen def =
  let th = SPECL (striplist dest_pair (rhs(concl def))) gen in
  let th = CONV_RULE(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) th in
  PURE_REWRITE_RULE[GSYM def] th;;

let MLKEM_CHECKS_PARTS name th =
  let vs,bod = strip_forall(concl th) in
  let hyp,ens = try dest_imp bod with Failure _ ->
    failwith (name^": not an implication") in
  match strip_comb ens with
    Const("ensures",_) as ensc,[step;pre;post;frame] ->
      let s,pbody = dest_abs pre in
      vs,hyp,mk_comb(ensc,step),s,pbody,post,frame
  | _ -> failwith (name^": not an ensures");;

let rec MLKEM_CHECKS_RSPINE tm =
  if is_conj tm then let l,r = dest_conj tm in l::MLKEM_CHECKS_RSPINE r
  else [tm];;

let MLKEM_CHECKS_READ_ARGS rd =
  let a,l = dest_pair(rand(rand(rand(rator(lhs rd))))) in a,l;;

let MLKEM_CHECKS_COND name post =
  let is_word0 t =
    match t with Comb(Const("word",_),n) -> n = `0` | _ -> false in
  try fst(dest_cond(find_term
        (fun t -> is_cond t && is_word0(fst(snd(dest_cond t)))) post))
  with Failure _ -> failwith (name^": no result 0 in the postcondition");;

let MLKEM_CHECKS_NUM l = mk_comb(`num_of_bytelist:byte list->num`,l);;

let MLKEM_CHECKS_SLICE a n l =
  vsubst [mk_small_numeral a,`a:num`; n,`n:num`; l,`l:byte list`]
   `mlkem_slice a n (l:byte list)`;;

let MLKEM_CHECKS_FRESH name vs v =
  if mem v vs then failwith (name^": "^fst(dest_var v)^" is bound already")
  else v;;

(* ------------------------------------------------------------------------- *)
(* MLKEM_CHECK_PK_FIPS203 th, for the CORRECT theorem th of check_pk,        *)
(*                                                                           *)
(*   !pk n vs. H ==> ensures step                                            *)
(*                    (\s. ... read (memory :> bytes(pk,L)) s = n ...)       *)
(*                    (\s. ... (if C n then word 0 else e) ...)              *)
(*                    R                                                      *)
(*                                                                           *)
(* with L = 384 * k and C n <=> !i. i < 256 * k ==> (n DIV 2 EXP (12 * i))   *)
(* MOD 2 EXP 12 < 3329, is                                                   *)
(*                                                                           *)
(*   !pk ek vs. LENGTH ek = L + 32 /\ H                                      *)
(*              ==> ensures step                                             *)
(*                   (\s. ... read (memory :> bytes(pk,L + 32)) s =          *)
(*                        num_of_bytelist ek ...)                            *)
(*                   (\s. ... (if mlkem_ek_check p ek then word 0 else e)    *)
(*                        ...)                                               *)
(*                   R                                                       *)
(*                                                                           *)
(* for the parameter set p of k. It fails if th does not have this form.     *)
(* ------------------------------------------------------------------------- *)

let MLKEM_CHECK_PK_FIPS203 th =
  let name = "MLKEM_CHECK_PK_FIPS203" in
  let vs,hyp,ensc,s,pbody,post,frame = MLKEM_CHECKS_PARTS name th in
  let pk,n,rest = match vs with
      pk::n::rest when type_of n = `:num` -> pk,n,rest
    | _ -> failwith (name^": not !pk n. ...") in
  let rd = try find (fun c -> is_eq c && rhs c = n) (conjuncts pbody)
           with Failure _ -> failwith (name^": no read of n") in
  let a,lt = MLKEM_CHECKS_READ_ARGS rd in
  if a <> pk then failwith (name^": n is not read at pk") else
  let l = dest_small_numeral lt in
  let k = l / 384 in
  if l <> 384 * k then failwith (name^": the length is not 384 * k") else
  let def = MLKEM_CHECKS_PARAMS k in
  let ek = MLKEM_CHECKS_FRESH name vs `ek:byte list` in
  let lenth = SPEC ek (MLKEM_CHECKS_INSTANCE MLKEM_EK_CHECK_PREFIX def) in
  let len,eqn = dest_imp(concl lenth) in
  let chk,cond' = dest_iff eqn in
  let n' = vsubst [MLKEM_CHECKS_NUM ek,`x:num`;
                   mk_small_numeral(8 * l),`w:num`] `x MOD 2 EXP w` in
  let cond = MLKEM_CHECKS_COND name post in
  if not(aconv (vsubst [n',n] cond) cond')
  then failwith (name^": the result is not that of the modulus check") else
  let rd' = mk_eq(subst [mk_small_numeral(l + 32),lt] (lhs rd),
                  MLKEM_CHECKS_NUM ek) in
  let pre' = mk_abs(s,subst [rd',rd] pbody)
  and post' = subst [chk,cond] post in
  if vfree_in n hyp || vfree_in n pre' || vfree_in n post' ||
     vfree_in n frame then failwith (name^": n is used elsewhere") else
  let tm = list_mk_forall(pk::ek::rest,
             mk_imp(mk_conj(len,hyp),
                    list_mk_comb(ensc,[pre';post';frame]))) in
  prove(tm,
    MAP_EVERY X_GEN_TAC (pk::ek::rest) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC(SPECL (pk::n'::rest) th) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    PURE_REWRITE_TAC[GSYM(MP lenth (ASSUME len))] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MLKEM_CHECKS_ENSURES_PRE) THEN
    X_GEN_TAC s THEN BETA_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN (vsubst [n',n] rd) ASSUME_TAC THENL
     [MATCH_MP_TAC MLKEM_CHECKS_READ_PREFIX THEN
      EXISTS_TAC(mk_small_numeral(l + 32)) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* MLKEM_CHECK_SK_FIPS203 th, for the CORRECT theorem th of check_sk,        *)
(*                                                                           *)
(*   !sk ek h vs. ... LENGTH ek = E ... (the hypotheses H)                   *)
(*                ==> ensures step                                           *)
(*                     (\s. ... read (memory :> bytes(word_add sk (word A),  *)
(*                          E)) s = num_of_bytelist ek ...                   *)
(*                          read (memory :> bytes(word_add sk (word B),32))  *)
(*                          s = h ...)                                       *)
(*                     (\s. ... (if h = num_of_bytelist(sha3_256 ek)         *)
(*                               then word 0 else e) ...)                    *)
(*                     R                                                     *)
(*                                                                           *)
(* with A = 384 * k, E = 384 * k + 32 and B = 768 * k + 32, is               *)
(*                                                                           *)
(*   !sk dk c vs. ... LENGTH dk = D /\ LENGTH c = N ... (LENGTH ek = E in H  *)
(*                replaced by these)                                         *)
(*                ==> ensures step                                           *)
(*                     (\s. ... read (memory :> bytes(sk,D)) s =             *)
(*                          num_of_bytelist dk ...)                          *)
(*                     (\s. ... (if mlkem_decaps_check p dk c then word 0    *)
(*                               else e) ...)                                *)
(*                     R                                                     *)
(*                                                                           *)
(* with D = 768 * k + 96 and N = 32 * (du * k + dv) for the parameter set p  *)
(* of k, where the two reads in the precondition are replaced by the one of  *)
(* dk at the place of the first. It fails if th does not have this form.     *)
(* ------------------------------------------------------------------------- *)

let MLKEM_CHECK_SK_FIPS203 th =
  let name = "MLKEM_CHECK_SK_FIPS203" in
  let vs,hyp,ensc,s,pbody,post,frame = MLKEM_CHECKS_PARTS name th in
  let sk,ek,h,rest = match vs with
      sk::ek::h::rest when type_of ek = `:byte list` &&
                           type_of h = `:num` -> sk,ek,h,rest
    | _ -> failwith (name^": not !sk ek h. ...") in
  let cs = conjuncts pbody in
  let rde = try find (fun c -> is_eq c &&
                               rhs c = MLKEM_CHECKS_NUM ek) cs
            with Failure _ -> failwith (name^": no read of ek")
  and rdh = try find (fun c -> is_eq c && rhs c = h) cs
            with Failure _ -> failwith (name^": no read of h") in
  let ae,le = MLKEM_CHECKS_READ_ARGS rde
  and ah,lh = MLKEM_CHECKS_READ_ARGS rdh in
  let off t = match t with
      Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),w))
        when b = sk -> dest_small_numeral w
    | _ -> failwith (name^": a read is not at an offset from sk") in
  let oe = off ae and oh = off ah in
  let k = oe / 384 in
  if oe <> 384 * k || dest_small_numeral le <> 384 * k + 32 ||
     oh <> 768 * k + 32 || dest_small_numeral lh <> 32
  then failwith (name^": the reads are not those of ek and h") else
  let def = MLKEM_CHECKS_PARAMS k in
  let dk = MLKEM_CHECKS_FRESH name vs `dk:byte list`
  and c = MLKEM_CHECKS_FRESH name vs `c:byte list` in
  let hashth =
    SPECL [dk;c] (MLKEM_CHECKS_INSTANCE MLKEM_DECAPS_CHECK_HASH def) in
  let lens,eqn = dest_imp(concl hashth) in
  let lend,lenc = dest_conj lens in
  let chk,cond' = dest_iff eqn in
  let dl = rand lend in
  let ek' = MLKEM_CHECKS_SLICE oe le dk
  and h' = MLKEM_CHECKS_NUM(MLKEM_CHECKS_SLICE oh lh dk) in
  let cond = MLKEM_CHECKS_COND name post in
  if not(aconv (vsubst [ek',ek; h',h] cond) cond')
  then failwith (name^": the result is not that of the hash check") else
  let leneq = mk_eq(mk_comb(`LENGTH:byte list->num`,ek),le) in
  let hs = MLKEM_CHECKS_RSPINE hyp in
  if not(mem leneq hs) then failwith (name^": no hypothesis LENGTH ek") else
  let hyp' = list_mk_conj
    (itlist (fun t l -> if t = leneq then lend::lenc::l else t::l) hs []) in
  let rd' = mk_eq(subst [sk,ae; dl,le] (lhs rde),
                  MLKEM_CHECKS_NUM dk) in
  let pbody' = list_mk_conj
    (itlist (fun t l -> if t = rde then rd'::l else if t = rdh then l
                        else t::l) (MLKEM_CHECKS_RSPINE pbody) []) in
  let pre' = mk_abs(s,pbody')
  and post' = subst [chk,cond] post in
  if exists (fun t -> vfree_in ek t || vfree_in h t)
            [hyp'; pre'; post'; frame]
  then failwith (name^": ek or h is used elsewhere") else
  let tm = list_mk_forall(sk::dk::c::rest,
             mk_imp(hyp',list_mk_comb(ensc,[pre';post';frame]))) in
  let slice_tac =
    MATCH_MP_TAC MLKEM_CHECKS_READ_SLICE THEN EXISTS_TAC dl THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      CONV_TAC NUM_REDUCE_CONV] in
  prove(tm,
    MAP_EVERY X_GEN_TAC (sk::dk::c::rest) THEN STRIP_TAC THEN
    MP_TAC(SPECL (sk::ek'::h'::rest) th) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[LENGTH_MLKEM_SLICE]];
      ALL_TAC] THEN
    PURE_REWRITE_TAC[GSYM(MP hashth (CONJ (ASSUME lend) (ASSUME lenc)))] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MLKEM_CHECKS_ENSURES_PRE) THEN
    X_GEN_TAC s THEN BETA_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN (vsubst [ek',ek] rde) ASSUME_TAC THENL
     [slice_tac; ALL_TAC] THEN
    SUBGOAL_THEN (vsubst [h',h] rdh) ASSUME_TAC THENL
     [slice_tac; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
