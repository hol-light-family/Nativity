(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "riscv/proofs/base.ml";;

(* Specialize the deterministic entry point at this image's stack depth.
   Its import premises and the wrapper's RNG contract remain explicit. *)
let RV32_ENC_LINK_RULE depth derand wrapper =
  let args = [`mf:int32`;`mc:int32`;`mr:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let det = SPECL args derand and api = SPECL (mk_small_numeral depth::args) wrapper in
  let libc = lhand(concl det) and rng = last(conjuncts(lhand(concl api))) in
  let imports = mk_conj(libc,rng) in
  let h = ASSUME imports in
  let derand_rng = CONJ (MP det (CONJUNCT1 h)) (CONJUNCT2 h) in
  (* The -Os wrapper also calls memset directly to erase its RNG buffer. *)
  let premises = if aconv (lhand(concl api)) (concl derand_rng) then derand_rng
                 else let wipe = lhand(lhand(concl api)) in
                      CONJ (find (aconv wipe o concl) (CONJUNCTS(CONJUNCT1 h))) derand_rng in
  GENL args (DISCH imports (MP api premises));;
