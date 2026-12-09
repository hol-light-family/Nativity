(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/compress_field.ml";;
needs "lib/layout.ml";;

let rv32_compress_layout bits =
  let head_offset,branch_offset = match bits with
    | 1 -> 0x14,0xf8
    | 4 -> 0x18,0xd0
    | 5 -> 0x18,0xfc
    | 10 -> 0x18,0xd8
    | 11 -> 0x38,0x204
    | _ -> failwith "rv32_compress_layout" in
  let name,lanes,stride,multiplier = rv32_compress_format bits in
  let entry=layout name in
  name,lanes,stride,entry+head_offset,entry+branch_offset,multiplier;;

let rv32_compress_terms bits =
  let _,_,_,head,branch,_ = rv32_compress_layout bits in
  vsubst [mk_small_numeral head,`head:num`; mk_small_numeral branch,`branch:num`;
          mk_small_numeral(branch+4),`after:num`] o rv32_compress_field_terms bits;;
