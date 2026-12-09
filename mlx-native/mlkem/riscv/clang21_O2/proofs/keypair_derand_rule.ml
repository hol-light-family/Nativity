(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/keypair_derand_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_common.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_projection.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_enc_frame.ml";;
needs "mlkem/riscv/lib/keypair_derand.ml";;

let rv32_keypair_derand_events = rv32_keypair_derand_image_events "rv32_keypair_derand_events";;

let MLKEM_KEYPAIR_DERAND_RULE ?(functional=false) ?(safe=false) variant k params stmt =
  let imports = if functional then RV32_KEYPAIR_FUNCTIONAL_IMPORTS_TAC []
                else RV32_KEYPAIR_CONTRACTS_TAC ~safe [] in
  rv32_keypair_derand_image_rule MLKEM_RANDOM_WRAPPER_EXEC RV32_KEYPAIR_INIT_IMAGE_TAC
    MLKEM_NATIVE_CLANG21_O2_IMAGE_READS MLKEM_NATIVE_CLANG21_O2_GOT_MEMCPY
    imports rv32_keypair_derand_events functional safe variant k params stmt;;
