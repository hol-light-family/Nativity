(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The theorems of the API functions in the form of the AArch64 builds.      *)
(*                                                                           *)
(* The proofs of the API functions of the RV32IM build state their results   *)
(* with the contracts of the C library functions outside the other           *)
(* variables (the "import" form):                                            *)
(*                                                                           *)
(*   CORRECT: !mf mc .. ea el ev. C ==> !x .. pc .. sp ra. H ==> ensures ..  *)
(*   SAFE:    !mf mc .. ea el ev. C ==> ?f. !e x .. sp ra. H ==> ensures ..  *)
(*                                                                           *)
(* and with some hypotheses for all parameter sets at once, such as          *)
(* (3 = 2 \/ 3 = 4 ==> nonoverlapping ..) or mlkem_slice (384 * 3) 32 ek.    *)
(* The rules here state them as the AArch64 builds do (mlkem/arm/gcc12_O2/   *)
(* proofs/dec_k3_spec.ml, for example):                                      *)
(*                                                                           *)
(*  - CORRECT: !x .. mf mc .. ea el ev pc .. stackpointer returnaddress.     *)
(*             C /\ H ==> ensures .., with the contracts as the first        *)
(*             conjuncts of the hypothesis, which is the form that the rules *)
(*             of mlkem/lib/mlkem_native_fips203_checks.ml take;             *)
(*  - SAFE: the contracts memset_full_contract and memcpy_full_contract,     *)
(*          without the contracts of memcpy at single calls                  *)
(*          (memcpy32_at_contract, see mlkem/riscv/lib/memcpy32.ml), which   *)
(*          follow from memcpy_full_contract; the variables of the contracts *)
(*          that the statement does not use are left out;                    *)
(*  - in both, the hypotheses with the arithmetic on numerals done, those    *)
(*    that are T for the parameter set left out, and the hypothesis on       *)
(*    SampleNTT for encapsulation without the guard mlkem_ek_check, as in    *)
(*    the AArch64 builds; and sp and ra named stackpointer and               *)
(*    returnaddress;                                                         *)
(*  - in both, one region word_sub stackpointer (word N),N for the stack     *)
(*    frame, with the disjointness hypotheses of the AArch64 builds (see     *)
(*    below);                                                                *)
(*  - SAFE: the events as a function f_events of the arguments that the      *)
(*    AArch64 build of the same function gives its event function, with      *)
(*    the address of the stack region in place of its stack pointer.         *)
(*                                                                           *)
(* The statements are otherwise those of the import form. The spec files     *)
(* state them in full, as rv32_api_correct_stmt and rv32_api_safe_stmt give  *)
(* them from the import form, with the variables and the postconditions of   *)
(* CORRECT in the order of the AArch64 statements (rv32_api_order and        *)
(* rv32_api_with_post), and the proofs derive them from the theorems in the  *)
(* import form with RV32_API_CORRECT_TAC and RV32_API_SAFE_TAC.              *)
(* ========================================================================= *)

needs "mlkem/riscv/lib/memcpy32.ml";;
needs "mlkem/riscv/lib/check_pk.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;

(* ------------------------------------------------------------------------- *)
(* Arithmetic on numerals in the hypotheses, and implications whose          *)
(* antecedent is closed, such as 3 = 2 \/ 3 = 4 ==> P, become P or T.        *)
(* ------------------------------------------------------------------------- *)

let RV32_API_NUM_CONV =
  let is_numeral t = try let _ = dest_numeral t in true with Failure _ -> false in
  let arith t =
    match t with
      Comb(Comb(Const(("+"|"*"),_),m),n) when is_numeral m && is_numeral n ->
        NUM_REDUCE_CONV t
    | Comb(Comb(Const("MAX",_),m),n) when is_numeral m && is_numeral n ->
        (REWRITE_CONV[MAX] THENC NUM_REDUCE_CONV) t
    | _ -> failwith "RV32_API_NUM_CONV" in
  let closed_imp t =
    if is_imp t && frees(lhand t) = [] && type_of(lhand t) = bool_ty &&
       can (find_term (fun u -> is_numeral u)) (lhand t)
    then (LAND_CONV(NUM_REDUCE_CONV THENC REWRITE_CONV[]) THENC
          REWRITE_CONV[IMP_CLAUSES]) t
    else failwith "RV32_API_NUM_CONV" in
  REDEPTH_CONV arith THENC ONCE_DEPTH_CONV closed_imp;;

let rv32_api_hyps hyp =
  let hs = conjuncts(rhs(concl(RV32_API_NUM_CONV hyp))) in
  let unguard h =
    if is_imp h &&
       (match fst(strip_comb(lhand h)) with
          Const("mlkem_ek_check",_) -> true | _ -> false)
    then rand h else h in
  filter (fun h -> h <> `T`) (map unguard hs);;

let rv32_api_rename v =
  match name_of v with
    "sp" -> mk_var("stackpointer",type_of v)
  | "ra" -> mk_var("returnaddress",type_of v)
  | _ -> v;;

let rv32_api_rename_term vs tm =
  let vs' = map rv32_api_rename vs in
  vs',vsubst (zip vs' vs) tm;;

(* ------------------------------------------------------------------------- *)
(* The contracts of SAFE: memcpy_full_contract for memcpy_safety_contract    *)
(* and the contracts at single calls.                                        *)
(* ------------------------------------------------------------------------- *)

let rv32_api_contracts con =
  let cs = conjuncts con in
  let sites = filter (fun c -> can (find_term (fun t ->
     match t with Const("memcpy32_at_contract",_) -> true | _ -> false)) c) cs in
  if sites = [] then cs else
  map (subst [`memcpy_full_contract`,`memcpy_safety_contract`])
      (subtract cs sites);;

(* ------------------------------------------------------------------------- *)
(* The statements with one stack region. The import form of keypair,         *)
(* keypair_derand and enc names parts of the stack frame with variables      *)
(* defined by hypotheses, such as                                            *)
(*                                                                           *)
(*   word_and (word_sub stackpointer (word 96)) (word 4294967264) = buf      *)
(*                                                                           *)
(* for the 32-byte aligned buffer of keypair, and states the disjointness of *)
(* each part. Here the parts become one region word_sub stackpointer         *)
(* (word N),N, where stackpointer - N is the lowest address that a part can  *)
(* have (buf is stackpointer - 96 or stackpointer - 112, as stackpointer is  *)
(* a multiple of 32 or not). The disjointness hypotheses become those of the *)
(* AArch64 builds: the outputs and the stack region are pairwise disjoint,   *)
(* and disjoint from the inputs, the image and (ea,el). The postcondition    *)
(* leaves out what it says about the parts (keypair zeroes buf), and the     *)
(* regions of memaccess_inbounds and MAYCHANGE are merged in the same way.   *)
(* ------------------------------------------------------------------------- *)

let rec rv32_api_offset sp t =
  if t = sp then 0 else
  match t with
    Comb(Comb(Const("word_sub",_),u),Comb(Const("word",_),n)) ->
      rv32_api_offset sp u + dest_small_numeral n
  | Comb(Comb(Const("word_add",_),u),Comb(Const("word",_),n)) ->
      rv32_api_offset sp u - dest_small_numeral n
  | _ -> failwith "rv32_api_offset";;

let rv32_api_word_sub sp n =
  mk_binop `word_sub:int32->int32->int32` sp
    (mk_comb(`word:num->int32`,mk_small_numeral n));;

let rv32_api_is_buffer t =
  match t with
    Comb(Comb(Const("word_and",_),Comb(Comb(Const("word_sub",_),_),
         Comb(Const("word",_),_))),_) -> true
  | _ -> false;;

let rv32_api_buffer_offset t = dest_small_numeral(rand(rand(rand(rator t))));;

let rv32_api_worst t =
  if rv32_api_is_buffer t
  then rv32_api_word_sub (lhand(rand(rator t))) (rv32_api_buffer_offset t + 16)
  else t;;

let rv32_api_locals vs hs =
  mapfilter (fun h -> let l,r = dest_eq h in
                      if mem r vs && not(vfree_in r l) then l,r
                      else failwith "rv32_api_locals") hs;;

let rec rv32_api_uniq l =
  match l with
    [] -> []
  | h::t -> h::rv32_api_uniq (filter (fun x -> x <> h) t);;

let rv32_api_regions h =
  match strip_comb h with
    Const("PAIRWISE",_),[_;l] -> dest_list l
  | Const("ALLPAIRS",_),[_;l1;l2] -> dest_list l1 @ dest_list l2
  | Const("nonoverlapping",_),[p1;p2] -> [p1;p2]
  | _ -> [];;

let rv32_api_frame_items ens = dest_list(rand(rand(rand ens)));;

let rv32_api_stack sp lvars p =
  let a = fst(dest_pair p) in
  vfree_in sp a || exists (fun v -> vfree_in v a) lvars;;

let rv32_api_merge isstack st items =
  let rec go seen l =
    match l with
      [] -> []
    | x::t -> if isstack x then (if seen then go true t else st::go true t)
              else x::go seen t in
  go false items;;

let rv32_api_merge_list isstack st l =
  mk_list(rv32_api_merge isstack st (dest_list l),type_of st);;

(* Replace the subterms t with f t = Some t', also under binders: subst
   leaves alone a subterm with a variable bound around it, such as the
   memaccess_inbounds e2 .. under "exists e2" or trace .. (C_RETURN s) under
   "\s". *)

let rec rv32_api_map f tm =
  match f tm with
    Some t -> t
  | None ->
      match tm with
        Comb(a,b) -> mk_comb(rv32_api_map f a,rv32_api_map f b)
      | Abs(v,b) -> mk_abs(v,rv32_api_map f b)
      | _ -> tm;;

(* The stack pointer, the definitions of the variables for parts of the
   frame, and the stack region. *)

let rv32_api_layout vs hs ens =
  let sp = find (fun v -> name_of v = "stackpointer") vs in
  let locals = rv32_api_locals vs hs in
  let lvars = map snd locals in
  let worst = map (fun (t,v) -> rv32_api_worst t,v) locals in
  let regs = map (fun i -> rand(rand i)) (rv32_api_frame_items ens) in
  let stackregs = filter (rv32_api_stack sp lvars) regs in
  let depth = itlist (fun p n ->
    max n (rv32_api_offset sp (vsubst worst (fst(dest_pair p))))) stackregs 0 in
  sp,locals,mk_pair(rv32_api_word_sub sp depth,mk_small_numeral depth);;

let rv32_api_arm_hyps sp locals st ens hs =
  let lvars = map snd locals in
  let isstack = rv32_api_stack sp lvars in
  let regs = map (fun i -> rand(rand i)) (rv32_api_frame_items ens) in
  let outputs = filter (not o isstack) regs in
  let all = flat(map rv32_api_regions hs) in
  let image = find (fun p -> match fst(dest_pair p) with
      Comb(Const("word",_),Var("pc",_)) -> true | _ -> false) all in
  let ea = `ea:int32,el:num` and null = `word 0:int32,1` in
  let inputs = rv32_api_uniq (filter (fun p ->
    not(isstack p) && not(mem p outputs) && p <> image && p <> ea && p <> null)
    all) in
  let keep h =
    if is_eq h && mem (rand h) lvars then [] else
    match strip_comb h with
      Const(("PAIRWISE"|"ALLPAIRS"),_),_ -> []
    | Const("nonoverlapping",_),[p1;p2] ->
        if p1 = null && isstack p2 then
          [vsubst [st,`st:int32#num`] `nonoverlapping (word 0:int32,1) st`]
        else if isstack p1 || isstack p2 || mem p1 outputs || mem p2 outputs
        then [] else [h]
    | _ -> [h] in
  let ty = `:(int32#num)list` in
  let ws = mk_list(outputs @ [st],`:int32#num`)
  and rs = mk_list(inputs @ [image; ea],`:int32#num`) in
  flat(map keep hs) @
  [vsubst [ws,mk_var("ws",ty)] `PAIRWISE nonoverlapping (ws:(int32#num)list)`;
   vsubst [ws,mk_var("ws",ty); rs,mk_var("rs",ty)]
     `ALLPAIRS nonoverlapping (ws:(int32#num)list) rs`];;

let rv32_api_arm_ensures vs hs ens =
  let sp,locals,st = rv32_api_layout vs hs ens in
  let lvars = map snd locals in
  let isstack = rv32_api_stack sp lvars in
  let items = rv32_api_frame_items ens in
  let template = hd items in
  let stitem = mk_comb(rator template,mk_comb(rator(rand template),st)) in
  let items' = rv32_api_merge (fun i -> isstack(rand(rand i))) stitem items in
  let f = rand ens in
  let f' = mk_comb(rator f,mk_comb(rator(rand f),mk_list(items',type_of template))) in
  let ensc = rator ens in
  let s,body = dest_abs(rand ensc) in
  let body1 = rv32_api_map (fun t -> match strip_comb t with
      (Const("memaccess_inbounds",_) as h),[e;r;w] ->
        Some(list_mk_comb(h,[e; rv32_api_merge_list isstack st r;
                                rv32_api_merge_list isstack st w]))
    | _ -> None) body in
  let body2 = list_mk_conj(filter (fun c -> not(exists (fun v -> vfree_in v c) lvars))
                             (conjuncts body1)) in
  let ens' = mk_comb(mk_comb(rator ensc,mk_abs(s,body2)),f') in
  let hs' = if locals = [] then hs else rv32_api_arm_hyps sp locals st ens hs in
  filter (fun v -> not(mem v lvars)) vs,hs',ens',st;;

(* The events of the AArch64 form: f_events applied to fargs, where the
   variable stackbase stands for the address of the stack region. *)

let rv32_api_arity v = length(fst(splitlist dest_fun_ty (type_of v)));;

let rv32_api_app f tm =
  find_term (fun t -> match strip_comb t with
      h,args -> h = f && length args = rv32_api_arity f) tm;;

let rv32_api_events st trace fargs body =
  let app = rv32_api_app trace body in
  let fargs' = map (vsubst [fst(dest_pair st),`stackbase:int32`]) fargs in
  let fv = mk_var("f_events",itlist (mk_fun_ty o type_of) fargs' (type_of app)) in
  let new_app = list_mk_comb(fv,fargs') in
  fv,rv32_api_map (fun t -> if t = app then Some new_app else None) body;;

let rv32_api_correct_stmt tm =
  let lib,body = strip_forall tm in
  let con,rest = dest_imp body in
  let vs,inner = strip_forall rest in
  let hyp,ens = dest_imp inner in
  let vs1,hyp1 = rv32_api_rename_term vs hyp in
  let _,ens1 = rv32_api_rename_term vs ens in
  let vs2,hs,ens2,_ = rv32_api_arm_ensures vs1 (rv32_api_hyps hyp1) ens1 in
  let rec split l = match l with
      [] -> [],[]
    | v::t -> if name_of v = "pc" then [],l
              else let a,b = split t in v::a,b in
  let before,after = split vs2 in
  let stmt = list_mk_forall(before @ lib @ after,
               mk_imp(list_mk_conj(conjuncts con @ hs),ens2)) in
  if frees stmt <> [] then failwith "rv32_api_correct_stmt: free variables"
  else stmt;;

let rv32_api_safe_stmt fargs tm =
  let lib,body = strip_forall tm in
  let con,ex = dest_imp body in
  let f,all = dest_exists ex in
  let vs,inner = strip_forall all in
  let hyp,ens = dest_imp inner in
  let vs1,hyp1 = rv32_api_rename_term vs hyp in
  let _,ens1 = rv32_api_rename_term vs ens in
  let con1 = list_mk_conj(rv32_api_contracts con) in
  let vs2,hs,ens2,st = rv32_api_arm_ensures vs1 (rv32_api_hyps hyp1) ens1 in
  let f3,ens3 = if fargs = [] then f,ens2 else rv32_api_events st f fargs ens2 in
  let claim = mk_exists(f3,list_mk_forall(vs2,mk_imp(list_mk_conj hs,ens3))) in
  let lib1 = filter (fun v -> vfree_in v con1 || vfree_in v claim) lib in
  let stmt = list_mk_forall(lib1,mk_imp(con1,claim)) in
  if frees stmt <> [] then failwith "rv32_api_safe_stmt: free variables"
  else stmt;;

(* rv32_api_order names vs is the list vs in the order of names, which names
   each variable of vs once, and rv32_api_with_post q tm is tm with q as the
   postcondition of its ensures. *)

let rv32_api_order names vs =
  if length names <> length vs then failwith "rv32_api_order" else
  map (fun n -> find (fun v -> name_of v = n) vs) names;;

let rv32_api_with_post q tm =
  let vs,body = strip_forall tm in
  let ens = find_term (fun t -> match strip_comb t with
      Const("ensures",_),[_;_;_;_] -> true | _ -> false) body in
  list_mk_forall(vs,subst [q,rand(rator ens)] body);;

(* ------------------------------------------------------------------------- *)
(* The proofs, from the theorem th in the import form.                       *)
(* ------------------------------------------------------------------------- *)

let RV32_API_CONTRACTS_TAC =
  ASM_SIMP_TAC[MEMCPY32_AT_OF_FULL; MEMCPY_FULL_CONTRACT; MEMSET_FULL_CONTRACT];;

let RV32_API_HYPS_TAC =
  CONV_TAC RV32_API_NUM_CONV THEN
  REWRITE_TAC[PAIRWISE; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC;
         NONOVERLAPPING_TAC;
         ASM_MESON_TAC[]];;

let rv32_api_find vs v =
  let v' = rv32_api_rename v in
  try find (fun u -> name_of u = name_of v') vs with Failure _ -> v;;

(* The address of a 32-byte aligned buffer below a 16-byte aligned stack
   pointer, in the two cases of the alignment of the stack pointer. *)

let RV32_API_BUFFER_RULE a =
  let c1 = if a mod 32 = 0 then a else a + 16
  and c2 = if a mod 32 = 0 then a + 16 else a in
  prove(vsubst [mk_small_numeral a,`a:num`; mk_small_numeral c1,`c1:num`;
                mk_small_numeral c2,`c2:num`]
   `!sp:int32. aligned 16 sp
               ==> word_and (word_sub sp (word a)) (word 4294967264) =
                   word_sub sp (word(if aligned 32 sp then c1 else c2))`,
    REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN GEN_TAC THEN
    COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
    W(fun (_,w) -> ACCEPT_TAC(BITBLAST_RULE w)));;

let RV32_API_BUFFERS_TAC sp ts =
  let bufs = filter rv32_api_is_buffer ts in
  if bufs = [] then ALL_TAC else
  let a16 = mk_comb(`aligned 16:int32->bool`,sp)
  and a32 = mk_comb(`aligned 32:int32->bool`,sp) in
  ASM_CASES_TAC a32 THEN
  POP_ASSUM(fun c -> ASSUME_TAC c THEN
    MAP_EVERY (fun t ->
      ASSUME_TAC(REWRITE_RULE[c]
        (MP (SPEC sp (RV32_API_BUFFER_RULE (rv32_api_buffer_offset t)))
            (ASSUME a16)))) bufs);;

let RV32_API_BUFFER_REWRITE_TAC =
  ASSUM_LIST(fun ths -> REWRITE_TAC(filter (fun th ->
    is_eq(concl th) && rv32_api_is_buffer(lhs(concl th))) ths));;

let RV32_API_BASE = WORD_RULE
  `!x:int32 n. word_add (word_sub x (word n)) (word n) = x`;;

(* Addresses below a base x, such as word_sub (word_sub x (word 112))
   (word 9200), as word_add x (word (2 EXP 32 - 9312)), the form in which
   CONTAINED_TAC compares regions with the same base. *)

let RV32_API_ADDR_CONV =
  let pth = WORD_RULE `word_sub (x:int32) y = word_add x (word_neg y)`
  and qth = WORD_RULE
    `word_add (word_add (x:int32) y) z = word_add x (word_add y z)` in
  let below t =
    match t with
      Comb(Comb(Const("word_sub",_),_),Comb(Const("word",_),n)) -> is_numeral n
    | _ -> false in
  fun tm ->
    if type_of tm <> `:int32` || not(below tm)
    then failwith "RV32_API_ADDR_CONV" else
    (GEN_REWRITE_CONV TOP_DEPTH_CONV [pth] THENC
     GEN_REWRITE_CONV TOP_DEPTH_CONV [qth] THENC WORD_REDUCE_CONV) tm;;

let RV32_API_MEMACCESS_TAC =
  FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      Const("memaccess_inbounds",_),[_;_;_] -> MP_TAC th
    | _ -> failwith "RV32_API_MEMACCESS_TAC") THEN
  CONV_TAC(TOP_DEPTH_CONV RV32_API_ADDR_CONV) THEN
  MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
  DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;;

(* !s. P s ==> Q s where each conjunct of Q is one of P. *)

let RV32_API_IMP_TAC =
  GEN_TAC THEN REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REPEAT CONJ_TAC THEN
    FIRST(map ACCEPT_TAC (CONJUNCTS th) @ [MESON_TAC[th]]));;

let RV32_API_PRE_TAC = RV32_API_IMP_TAC;;

let RV32_API_FRAME_TAC =
  REWRITE_TAC[GSYM subsumed; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[ETA_AX] THEN CONV_TAC(TOP_DEPTH_CONV RV32_API_ADDR_CONV) THEN
  SUBSUMED_MAYCHANGE_TAC;;

(* The postcondition of CORRECT is that of the import form with its
   conjuncts and disjuncts in another order, and for enc with
   ?m. LENGTH m = 32 /\ (P ==> Q m) /\ C in place of
   C /\ (P ==> ?m. LENGTH m = 32 /\ Q m), which follows from it with any
   list m of 32 bytes when P is false. *)

let RV32_API_LENGTH_32 = prove
 (`?m:byte list. LENGTH m = 32`,
  EXISTS_TAC `REPLICATE 32 (word 0:byte)` THEN
  REWRITE_TAC[LENGTH_REPLICATE]);;

let RV32_API_CORRECT_POST_TAC =
  GEN_TAC THEN REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REPEAT CONJ_TAC THEN
    FIRST(map ACCEPT_TAC (CONJUNCTS th) @
          [MESON_TAC[th; RV32_API_LENGTH_32]]));;

(* The postcondition of SAFE is a conjunction such as
   read PC s = .. /\ C_RETURN s = .. /\
   (?e2. read events s = APPEND e2 e /\ e2 = .. /\ memaccess_inbounds ..). *)

let RV32_API_SAFE_POST_TAC =
  GEN_TAC THEN REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let ex,rest = partition (is_exists o concl) cs in
    MAP_EVERY ASSUME_TAC rest THEN
    MAP_EVERY (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "rv32_api_events") ASSUME_TAC))) ex) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         USE_THEN "rv32_api_events" (fun th -> EXISTS_TAC(lhs(concl th))) THEN
         REWRITE_TAC[RV32_API_BASE] THEN
         CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
         CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
         RV32_API_MEMACCESS_TAC];;

let RV32_API_ENSURES_TAC post =
  (DISCH_THEN ACCEPT_TAC) ORELSE
  (DISCH_THEN(MATCH_MP_TAC o MATCH_MP ENSURES_MONO_ALL) THEN
   REPEAT CONJ_TAC THENL [RV32_API_PRE_TAC; post; RV32_API_FRAME_TAC]);;

(* The instance of the import form for the variables ws of the goal: the
   variable of the same name (after the renaming above), or for a part of
   the frame, its definition. *)

let rv32_api_instance ws vs hyp =
  let locals = rv32_api_locals vs (conjuncts hyp) in
  let plain = map (fun v -> rv32_api_find ws v,v)
                  (filter (fun v -> not(mem v (map snd locals))) vs) in
  map (fun v -> try vsubst plain (rev_assoc v locals)
                with Failure _ -> rv32_api_find ws v) vs,
  map (vsubst plain o fst) locals;;

let RV32_API_INNER_TAC ws post th =
  let vs,inner = strip_forall(concl th) in
  let insts,defs = rv32_api_instance ws vs (lhand inner) in
  let sp = rv32_api_find ws `stackpointer:int32` in
  RV32_API_BUFFERS_TAC sp defs THEN
  (MP_TAC(SPECL insts th) THEN RV32_API_BUFFER_REWRITE_TAC THEN
   ANTS_TAC THENL [RV32_API_HYPS_TAC; RV32_API_ENSURES_TAC post]);;

let RV32_API_STRIP_TAC =
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[PAIRWISE; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES]);;

let RV32_API_CORRECT_TAC th (asl,w) =
  let lib,_ = strip_forall(concl th) in
  let ws,_ = strip_forall w in
  (MAP_EVERY X_GEN_TAC ws THEN RV32_API_STRIP_TAC THEN
   MP_TAC(SPECL (map (rv32_api_find ws) lib) th) THEN
   ANTS_TAC THENL [RV32_API_CONTRACTS_TAC; ALL_TAC] THEN
   DISCH_THEN(RV32_API_INNER_TAC ws RV32_API_CORRECT_POST_TAC)) (asl,w);;

(* For SAFE, the events of the goal are f_events applied to its arguments,
   and those of the import form are trace applied to others. The witness
   for f_events is trace with each argument of f_events abstracted, and
   stackpointer as the address of the stack region plus N. *)

let rv32_api_witness trace targs fargs =
  let xs = map (fun i -> mk_var("x" ^ string_of_int i,type_of(el i fargs)))
               (0--(length fargs - 1)) in
  let pairs = zip xs fargs in
  let compound = filter (fun (_,a) -> not(is_var a)) pairs
  and simple = filter (fun (_,a) -> is_var a) pairs in
  let base = try Some(find (fun (_,a) -> match a with
      Comb(Comb(Const("word_sub",_),Var("stackpointer",_)),_) -> true
    | _ -> false) compound) with Failure _ -> None in
  let abstract t =
    let t1 = itlist (fun (x,a) t -> subst [x,a] t) compound t in
    let t2 = vsubst simple t1 in
    match base with
      None -> t2
    | Some(x,a) ->
        vsubst [mk_binop `word_add:int32->int32->int32` x (rand a),lhand a] t2 in
  list_mk_abs(xs,list_mk_comb(trace,map abstract targs));;

let RV32_API_SAFE_TAC th (asl,w) =
  let lib,body = strip_forall(concl th) in
  let tv,_ = dest_exists(rand body) in
  let ls,b = strip_forall w in
  let fv,all = dest_exists(rand b) in
  let ws,inner = strip_forall all in
  let fargs = snd(strip_comb(rv32_api_app fv inner)) in
  (MAP_EVERY X_GEN_TAC ls THEN STRIP_TAC THEN
   MP_TAC(SPECL (map (rv32_api_find ls) lib) th) THEN
   ANTS_TAC THENL [RV32_API_CONTRACTS_TAC; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN tv (fun th' (asl,w) ->
     let vs,inner' = strip_forall(concl th') in
     let insts,_ = rv32_api_instance ws vs (lhand inner') in
     let targs = map (vsubst (zip insts vs))
                     (snd(strip_comb(rv32_api_app tv inner'))) in
     let witness = if fargs = targs then tv
                   else rv32_api_witness tv targs fargs in
     (EXISTS_TAC witness THEN MAP_EVERY X_GEN_TAC ws THEN RV32_API_STRIP_TAC THEN
      RV32_API_INNER_TAC ws RV32_API_SAFE_POST_TAC th') (asl,w)))) (asl,w);;
