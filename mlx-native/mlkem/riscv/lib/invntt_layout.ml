(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "mlkem/lib/mlkem_native_invntt.ml";;
needs "mlkem/riscv/lib/montgomery.ml";;
needs "lib/riscv/steps.ml";;
needs "lib/layout.ml";;

install_layout (layout_labels ["mlkem_poly_invntt_tomont",
 ["scale",0x44; "scale_branch",0x68; "scale_done",0x6c;
  "layer_setup",0x98; "block",0xb4; "butterfly",0xd0;
  "butterfly_branch",0x134; "block_next",0x138; "block_branch",0x144;
  "layer_next",0x148; "layer_branch",0x14c; "restore",0x150;
  "return",0x17c]]);;
