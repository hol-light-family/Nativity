(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The C signatures of the kernels of the ML-KEM API in assembly that are    *)
(* not part of s2n-bignum (the files in ..), in the form of the list         *)
(* subroutine_signatures of arm/proofs/subroutine_signatures.ml of           *)
(* s2n-bignum. Loading this file rebinds subroutine_signatures to that list  *)
(* with these entries in front, so that the safety proofs of these kernels   *)
(* find their signatures with assoc as those of s2n-bignum's kernels do.     *)
(* ========================================================================= *)

needs "arm/proofs/subroutine_signatures.ml";;

let subroutine_signatures = [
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

("mlkem_basemul_k2_alt",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("a", "int16_t[static 512]", (*is const?*)"true");
     ("b", "int16_t[static 512]", (*is const?*)"true");
     ("bt", "int16_t[static 256]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "512"(* num elems *), 2(* elem bytesize *));
    ("b", "512"(* num elems *), 2(* elem bytesize *));
    ("bt", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_basemul_k3_alt",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("a", "int16_t[static 768]", (*is const?*)"true");
     ("b", "int16_t[static 768]", (*is const?*)"true");
     ("bt", "int16_t[static 384]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "768"(* num elems *), 2(* elem bytesize *));
    ("b", "768"(* num elems *), 2(* elem bytesize *));
    ("bt", "384"(* num elems *), 2(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_basemul_k4_alt",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("a", "int16_t[static 1024]", (*is const?*)"true");
     ("b", "int16_t[static 1024]", (*is const?*)"true");
     ("bt", "int16_t[static 512]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "1024"(* num elems *), 2(* elem bytesize *));
    ("b", "1024"(* num elems *), 2(* elem bytesize *));
    ("bt", "512"(* num elems *), 2(* elem bytesize *));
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

("mlkem_compress_d10",
  ([(*args*)
     ("r", "uint8_t[static 320]", (*is const?*)"false");
     ("a", "int16_t[static 256]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "320"(* num elems *), 1(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_compress_d11",
  ([(*args*)
     ("r", "uint8_t[static 352]", (*is const?*)"false");
     ("a", "int16_t[static 256]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "352"(* num elems *), 1(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_compress_d4",
  ([(*args*)
     ("r", "uint8_t[static 128]", (*is const?*)"false");
     ("a", "int16_t[static 256]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "128"(* num elems *), 1(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_compress_d5",
  ([(*args*)
     ("r", "uint8_t[static 160]", (*is const?*)"false");
     ("a", "int16_t[static 256]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "160"(* num elems *), 1(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_decompress_d10",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("a", "uint8_t[static 320]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "320"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_decompress_d11",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("a", "uint8_t[static 352]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "352"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_decompress_d4",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("a", "uint8_t[static 128]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "128"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_decompress_d5",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("a", "uint8_t[static 160]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "160"(* num elems *), 1(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_frombytes",
  ([(*args*)
     ("r", "int16_t[static 256]", (*is const?*)"false");
     ("a", "uint8_t[static 384]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "384"(* num elems *), 1(* elem bytesize *));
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

("mlkem_intt_alt",
  ([(*args*)
     ("a", "int16_t[static 256]", (*is const?*)"false");
     ("z_01234", "int16_t[static 80]", (*is const?*)"true");
     ("z_56", "int16_t[static 384]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "256"(* num elems *), 2(* elem bytesize *));
    ("z_01234", "80"(* num elems *), 2(* elem bytesize *));
    ("z_56", "384"(* num elems *), 2(* elem bytesize *));
   ],
   [(* output buffers *)
    ("a", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* temporary buffers *)
   ])
);

("mlkem_ntt_alt",
  ([(*args*)
     ("a", "int16_t[static 256]", (*is const?*)"false");
     ("z_01234", "int16_t[static 80]", (*is const?*)"true");
     ("z_56", "int16_t[static 384]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "256"(* num elems *), 2(* elem bytesize *));
    ("z_01234", "80"(* num elems *), 2(* elem bytesize *));
    ("z_56", "384"(* num elems *), 2(* elem bytesize *));
   ],
   [(* output buffers *)
    ("a", "256"(* num elems *), 2(* elem bytesize *));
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

("mlkem_tobytes_alt",
  ([(*args*)
     ("r", "uint8_t[static 384]", (*is const?*)"false");
     ("a", "int16_t[static 256]", (*is const?*)"true");
   ],
   "void",
   [(* input buffers *)
    ("a", "256"(* num elems *), 2(* elem bytesize *));
   ],
   [(* output buffers *)
    ("r", "384"(* num elems *), 1(* elem bytesize *));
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
