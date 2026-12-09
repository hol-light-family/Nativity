(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "common/par.ml";;
needs "lib/riscv/image.ml";;

(* Reindex a function's checked instruction decodes by ELF virtual address.
   The premise of each decode is the loading predicate for the executable
   segment. The caller can step across PC-relative calls using the same
   load bias as the layout and the callee contract. *)

let RISCV_IMAGE_EXEC_RULE segment_def segment_va mc_def (lo,hi) =
  let segment = RISCV_SEGMENT_CODE_RULE segment_def segment_va mc_def (lo,hi)
  and _,decodes = RISCV_MK_EXEC_RULE mc_def in
  let s = `s:riscvstate` and pc = `pc:num` in
  let code = SPECL [s;pc] segment in
  let entry = rand(lhand(rand(concl code))) in
  let table = Array.make hi None in
  Array.iteri (fun offset d -> match d with
    | None -> ()
    | Some th ->
        let decoded = IMP_TRANS code (SPECL [s;entry] th) in
        let norm = REWRITE_RULE[GSYM ADD_ASSOC; ADD_CLAUSES] decoded in
        table.(lo + offset) <-
          Some (GENL [s;pc] (CONV_RULE (DEPTH_CONV NUM_ADD_CONV) norm))) decodes;
  let len = AP_TERM `LENGTH:byte list->num` segment_def in
  TRANS len (LENGTH_CONV(rhs(concl len))),table;;

(* The result for each segment, function and range is computed once: the
   decodes of a large function take seconds, and the spec and proof files
   of a build ask for the same functions many times. The jobs of a link
   share the results, so the table of decodes must not be changed. The
   functions and segments are named by the constants of their
   definitions; other calls, and results with assumptions, are not
   cached. *)

let RISCV_IMAGE_EXEC_RULE =
  let cache = Hashtbl.create 64 in
  let name th = fst(dest_const(lhs(concl th))) in
  fun segment_def segment_va mc_def (lo,hi) ->
    let compute () =
      RISCV_IMAGE_EXEC_RULE segment_def segment_va mc_def (lo,hi) in
    match (try Some(name segment_def,segment_va,name mc_def,lo,hi)
           with Failure _ -> None) with
      None -> compute ()
    | Some key ->
        match par_locked (fun () -> Hashtbl.find_opt cache key) with
          Some r -> r
        | None ->
            let (len,table) as r = compute () in
            (if hyp len = [] && Array.for_all
                  (function None -> true | Some th -> hyp th = []) table
             then par_locked (fun () -> Hashtbl.replace cache key r));
            r;;
