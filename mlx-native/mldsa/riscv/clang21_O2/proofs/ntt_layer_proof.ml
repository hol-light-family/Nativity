(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/ntt_layer_spec.ml";;

let RV32_MLD_NTT_LAYERS  =
  map RV32_MLD_NTT_LAYER_RULE (0--7);;
