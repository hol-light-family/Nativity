(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/lib/polyeta_unpack_slice.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

let mldsa_unpack_clang21_O2_full slice mc entry =
  mldsa_unpack_image_full slice mc rv32im_mldsa_multilevel_O2_image
    rv32im_mldsa_multilevel_O2_load1 (layout "load1") entry (layout "libmldsa_size");;

let mldsa_signing_unpack8 name entry size stride center bias unpack_coeff events =
  let seg = dest_list(rhs(concl rv32im_mldsa_multilevel_O2_load1)) in
  let mc = define_word_list ("rv32im_mldsa_multilevel_O2_" ^ name ^ "_mc")
    (mk_list(fst(chop_list size (snd(chop_list (entry-0x4440) seg))),`:byte`)) in
  mldsa_unpack_clang21_O2_full
    (mldsa_unpack8_slice mc size stride center bias unpack_coeff events) mc entry;;
