(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The C signatures of the kernels of the ML-KEM API in assembly that are    *)
(* not part of s2n-bignum (the files in ..), in the form of the list         *)
(* subroutine_signatures of x86/proofs/subroutine_signatures.ml of           *)
(* s2n-bignum. Loading this file rebinds subroutine_signatures to that list  *)
(* with these entries in front, so that the safety proofs of these kernels   *)
(* find their signatures with assoc as those of s2n-bignum's kernels do.     *)
(*                                                                           *)
(* The first entry replaces s2n-bignum's for sha3_keccak4_f1600_alt, of      *)
(* which mlkem/x86/asm/kernels/sha3_keccak4_f1600_alt.S is a copy: it adds the tables rho8 and  *)
(* rho56, which the code reads, to the input buffers.                        *)
(* ========================================================================= *)

needs "x86/proofs/subroutine_signatures.ml";;

let subroutine_signatures = [
("sha3_keccak4_f1600_alt",
  ([(*args*)
     ("a", "uint64_t[100]", (*is const?*)"false");
     ("rc", "uint64_t[24]", (*is const?*)"true");
     ("rho8", "uint64_t[4]", (*is const?*)"true");
     ("rho56", "uint64_t[4]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "100"(* num elems *), 8(* elem bytesize *));
    ("rc", "24"(* num elems *), 8(* elem bytesize *));
    ("rho8", "4"(* num elems *), 8(* elem bytesize *));
    ("rho56", "4"(* num elems *), 8(* elem bytesize *));
   ],
   [(* output buffers *)
    ("a", "100"(* num elems *), 8(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_add_reduce",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("a", "int16_t[static 256]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
    ("a", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_cbd2",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("buf", "uint8_t[static 128]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("buf", "128"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_cbd3",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("buf", "uint8_t[static 192]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("buf", "192"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_check_encoding",
  ([(*args*)
     ("a", "uint8_t*", (*is const?*)"true");
     ("k", "uint64_t", (*is const?*)"false");
   ],
   "uint64_t",
   [(* input buffers *)
    ("a", "384*k"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_compress_d10_x86",
  ([(*args*)
     ("r", "uint8_t[static 320]", (*is const?*)"false");
     ("a", "int16_t[static 256]", (*is const?*)"true");
     ("data", "uint8_t[static 32]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "256"(* num elems *), 2(* elem bytesize *));
    ("data", "32"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "320"(* num elems *), 1(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_compress_d11_x86",
  ([(*args*)
     ("r", "uint8_t[static 352]", (*is const?*)"false");
     ("a", "int16_t[static 256]", (*is const?*)"true");
     ("data", "uint8_t[static 64]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "256"(* num elems *), 2(* elem bytesize *));
    ("data", "64"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "352"(* num elems *), 1(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_compress_d4_x86",
  ([(*args*)
     ("r", "uint8_t[static 128]", (*is const?*)"false");
     ("a", "int16_t[static 256]", (*is const?*)"true");
     ("data", "uint8_t[static 32]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "256"(* num elems *), 2(* elem bytesize *));
    ("data", "32"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "128"(* num elems *), 1(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_compress_d5_x86",
  ([(*args*)
     ("r", "uint8_t[static 160]", (*is const?*)"false");
     ("a", "int16_t[static 256]", (*is const?*)"true");
     ("data", "uint8_t[static 32]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "256"(* num elems *), 2(* elem bytesize *));
    ("data", "32"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "160"(* num elems *), 1(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_decompress_d10_x86",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("a", "uint8_t[static 320]", (*is const?*)"true");
     ("data", "uint8_t[static 32]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "320"(* num elems *), 1(* elem bytesize *));
    ("data", "32"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_decompress_d11_x86",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("a", "uint8_t[static 352]", (*is const?*)"true");
     ("data", "uint8_t[static 128]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "352"(* num elems *), 1(* elem bytesize *));
    ("data", "128"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_decompress_d4_x86",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("a", "uint8_t[static 128]", (*is const?*)"true");
     ("data", "uint8_t[static 32]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "128"(* num elems *), 1(* elem bytesize *));
    ("data", "32"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_decompress_d5_x86",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("a", "uint8_t[static 160]", (*is const?*)"true");
     ("data", "uint8_t[static 96]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "160"(* num elems *), 1(* elem bytesize *));
    ("data", "96"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_frommsg",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("msg", "uint8_t[static 32]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("msg", "32"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_rej_uniform_alt_VARIABLE_TIME",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("n", "uint64_t", (*is const?*)"false");
     ("buf", "uint8_t*", (*is const?*)"true");
     ("buflen", "uint64_t", (*is const?*)"false");
     ("table", "uint8_t*", (*is const?*)"true");
   ],
   "uint64_t",
   [(* input buffers *)
    ("r", "n"(* num elems *), 2(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_sub_reduce",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("a", "int16_t[static 256]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
    ("a", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_tomsg",
  ([(*args*)
     ("msg", "uint8_t[static 32]", (*is const?*)"false");
     ("a", "int16_t[static 256]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* output buffers *)
    ("msg", "32"(* num elems *), 1(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
)
] @ subroutine_signatures;;
