(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Known-answer tests: evaluate the HOL definitions of                       *)
(* spec/fips204/fips204.ml by proof on NIST ACVP vectors (converted to HOL   *)
(* terms in spec/fips204/tests/vectors/ by make_vectors.py), and check the   *)
(* results against the expected values. For example                          *)
(*                                                                           *)
(*   mldsa_kat "keygen44";;                                                  *)
(*                                                                           *)
(* returns a theorem |- mldsa_keygen_internal mldsa44 xi = (pk,sk) with      *)
(* explicit byte lists, and reports whether pk and sk are as expected; if    *)
(* they are not, it fails. The signing tests give                            *)
(* |- mldsa_sign_internal mldsa44 NONE sk m rnd = MLDSA_Sign_Success sg      *)
(* (NONE: the search of FIPS 204, without a bound on the attempts) and the   *)
(* verification tests                                                        *)
(* |- mldsa_verify_internal mldsa44 pk m sg = MLDSA_Verify_Success or        *)
(* MLDSA_Verify_Error_InvalidSignature. Each test takes from minutes to      *)
(* hours; independent tests can be run in separate sessions.                 *)
(* ========================================================================= *)

needs "spec/fips204/tests/mldsa_eval.ml";;

(* The vector files call mldsa_kat_vector to record their terms.             *)

let mldsa_kat_vectors = Hashtbl.create 12;;

let mldsa_kat_vector name (fields:(string*term)list) =
  Hashtbl.replace mldsa_kat_vectors name fields;;

let mldsa_kat_ids =
  ["keygen44"; "keygen65"; "keygen87";
   "sign44"; "sign65"; "sign87";
   "verify44_valid"; "verify44_reject"; "verify65_valid"; "verify65_reject";
   "verify87_valid"; "verify87_reject"];;

let mldsa_kat id =
  loadt ("spec/fips204/tests/vectors/" ^ id ^ ".ml");
  let v = try Hashtbl.find mldsa_kat_vectors id
          with Not_found -> failwith ("mldsa_kat: no vector " ^ id) in
  let get s = assoc s v in
  let has p = String.length id >= String.length p &&
              String.sub id 0 (String.length p) = p in
  let params =
    let n = List.find (fun n -> has ("keygen" ^ n) || has ("sign" ^ n) ||
                                has ("verify" ^ n)) ["44"; "65"; "87"] in
    mk_const("mldsa" ^ n,[]) in
  let call f args = list_mk_comb(mk_icomb(mk_const(f,[]),params),args) in
  let tm,expected =
    if has "keygen" then
      call "mldsa_keygen_internal" [get "xi"],
      mk_pair(get "pk",get "sk")
    else if has "sign" then
      call "mldsa_sign_internal"
        [`NONE:num option`; get "sk"; get "m"; get "rnd"],
      mk_comb(`MLDSA_Sign_Success`,get "sg")
    else
      call "mldsa_verify_internal" [get "pk"; get "m"; get "sg"],
      if get "ok" = `T` then `MLDSA_Verify_Success`
      else `MLDSA_Verify_Error_InvalidSignature` in
  let t0 = Sys.time() in
  let th = MLDSA_TOP_EVAL_CONV tm in
  let ok = rand(concl th) = expected && hyp th = [] in
  Printf.printf "KAT %s: %s (%.0f s)\n%!"
    id (if ok then "PASS" else "FAIL") (Sys.time() -. t0);
  if ok then th else failwith ("mldsa_kat: " ^ id ^ ": unexpected result");;

(* Run all the tests, also after one has failed, and then fail if any did.   *)

let mldsa_kat_all () =
  let run id =
    try [mldsa_kat id]
    with Failure s -> (Printf.printf "KAT %s: %s\n%!" id s; []) in
  let results = map (fun id -> id,run id) mldsa_kat_ids in
  match filter (fun (_,ths) -> ths = []) results with
    [] -> flat (map snd results)
  | failed -> failwith ("mldsa_kat_all: failed " ^
                        String.concat ", " (map fst failed));;
