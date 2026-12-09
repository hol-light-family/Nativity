(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_poly.ml";;

let mldsa_polyt0_unpack_shared_mc =
  let seg = dest_list(rhs(concl rv32im_mldsa_multilevel_O2_load1)) in
  define_word_list "rv32im_mldsa_multilevel_O2_polyt0_unpack_shared_mc"
    (mk_list(fst(chop_list 0x194 (snd(chop_list (layout "mldsa_polyt0_unpack"-0x4440)
      seg))),`:byte`));;

let mldsa_polyt0_unpack_shared_slice  = assuming_proofs (fun () ->
  mldsa_unpack8_slice mldsa_polyt0_unpack_shared_mc 0x194 13 6 4096
    mld_polyt0_unpack mldsa_unpack_t0_events);;

let mldsa_polyt0_unpack_image_full image_def load1 load1_base entry file_size =
  mldsa_unpack_image_full mldsa_polyt0_unpack_shared_slice
    mldsa_polyt0_unpack_shared_mc image_def load1
    load1_base entry file_size;;
