(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_wipe_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_WIPE  =
  mldsa_verify_internal_wipe 0xf948 0xfa90
    [(0xf95c,0x0020,1024); (0xf974,0x0420,1024); (0xf998,0x0820,30720);
     (0xf9c0,0x8020,1024); (0xf9ec,0x8420,5120); (0xfa14,0x9820,48);
     (0xfa3c,0x9860,48);   (0xfa64,0x98a0,64);   (0xfa8c,0x98e0,768)];;

let MLDSA_VERIFY_INTERNAL_87_WIPE  =
  mldsa_verify_internal_wipe 0x14254 0x14398
    [(0x14268,0x0020,1024); (0x14280,0x0420,1024); (0x142a0,0x0820,57344);
     (0x142c8,0xe820,1024); (0x142f4,0xec20,7168); (0x1431c,0x10820,64);
     (0x14344,0x10860,64);  (0x1436c,0x108a0,64);  (0x14394,0x108e0,1024)];;
