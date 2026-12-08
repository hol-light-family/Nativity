# spec: FIPS 202, 203 and 204 in HOL Light

The files here define SHA-3 and SHAKE (FIPS 202), ML-KEM (FIPS 203) and
ML-DSA (FIPS 204) in HOL Light, and prove properties of these
definitions. They are independent of mlkem-native, mldsa-native and of
any machine model. The final theorems of the builds (`_FIPS203`,
`_FIPS204`) state what the code computes in terms of these definitions,
so they are part of what a reader has to trust.

| Directory | Contents |
| --- | --- |
| [`fips202/`](fips202/) | [`fips202.ml`](fips202/fips202.ml): Keccak-f[1600], the sponge, SHA3-256, SHA3-512, SHAKE128 and SHAKE256 on byte strings. `properties/`: for example that Keccak-f[1600] is a permutation, and its lane form, which the proofs of the Keccak code use. `tests/`: standard test vectors, proved by evaluation. |
| [`fips203/`](fips203/) | [`fips203.ml`](fips203/fips203.ml): ML-KEM for the three parameter sets, down to the bytes. `properties/`: the rings R_q and T_q, the NTT, encoding, compression, the input checks, termination of sampling, and K-PKE in NTT-domain form. `generated/`: a second model, generated from the pseudocode of FIPS 203, and the proof that it computes the same ([`generated/README.md`](fips203/generated/README.md)). `tests/`: ACVP test vectors, checked by evaluation ([`tests/README.md`](fips203/tests/README.md)). |
| [`fips204/`](fips204/) | [`fips204.ml`](fips204/fips204.ml): ML-DSA for the three parameter sets. `properties/`, `generated/` and `tests/` as for FIPS 203 ([`generated/README.md`](fips204/generated/README.md), [`tests/README.md`](fips204/tests/README.md)). |
