(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)



needs "mlkem/riscv/clang21_O2/proofs/keypair_random_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_derand_spec.ml";;

(* The joint machine contract supplies the internal IND-CPA call. The
   projections retain the joint external assumptions. Arm CORRECT uses
   functional imports; Arm SAFE uses full memset and safety-only memcpy
   and RNG. Functional and safety-only variants require separate proofs. *)
let RV32_KEYPAIR_LINK_RULE randomized depth indcpa wrapper =
  let args = [`mf:int32`;`mc:int32`;`mr:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let kernel = SPECL args indcpa and api = SPECL(mk_small_numeral depth::args) wrapper in
  let imports = rand(lhand(concl api)) in let h = ASSUME imports in
  let libc = if randomized then CONJ (CONJUNCT1 h) (CONJUNCT1(CONJUNCT2 h)) else h in
  GENL args (DISCH imports (MP api (CONJ (MP kernel libc) h)));;
