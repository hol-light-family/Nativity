# Tests for the ML-DSA specification

This directory contains validation material for the formal specification
of ML-DSA in `spec/`:

 - `spec/fips204/fips204.ml`: ML-DSA (FIPS 204)
 - `spec/fips204/properties/fips204_properties.ml`: properties of the
   ML-DSA specification, including the NTT-domain forms `MLDSA_*_FIPS` of
   FIPS 204 Algorithms 6-8 and the equivalence with the alternative way
   of checking the low bits and computing the hints of Section 5.1 of the
   Round 3 Dilithium specification (`MLDSA_SIGN_ATTEMPT_ALT`,
   `MLDSA_SIGN_MU_ALT`)

## Files

 - `ref_mldsa.py`: a direct Python transcription of the HOL definitions in
   `spec/fips204/fips204.ml`, used for fast (non-formal) cross-checking. It
   needs numpy, which it uses only for the products in R_q.
 - `check_acvp.py`: runs `ref_mldsa.py` on the ACVP keyGen, sigGen and
   sigVer vectors: the internal interface, with and without external mu,
   and the external one, pure ML-DSA with contexts and HashML-DSA with
   each of the pre-hash functions used by the vectors.
 - `mldsa_eval.ml`: evaluation of the ML-DSA functions by proof
   (`MLDSA_EVAL_CONV`, `MLDSA_TOP_EVAL_CONV`), via the NTT-domain forms
   `MLDSA_*_FIPS`. It uses the FIPS 202 evaluation of `spec/fips202/tests`
   with a faster Keccak-f[1600] and sponge (lanes as explicit chains of 64
   bits, so that no large numerals are built), the NTT by a proved
   Cooley-Tukey splitting, the inverse NTT checked through
   `MLDSA_NTT_INV_UNIQUE`, and the rejection samplers through the accepted
   candidates.
 - `mldsa_kat.ml`: known-answer tests on NIST ACVP vectors.
 - `vectors/*.ml`: the ACVP vectors used, as HOL terms. They are NIST's
   data, under the license that ACVP-Server's README states for its
   content, the NIST Software License (SPDX identifier `NIST-Software`).
   Each file names its source and repeats the license notice.
 - `make_vectors.py`: generates `vectors/` from the ACVP JSON files.
 - `acvp_files.py`: the ACVP-Server tag and the SHA-256 of the ACVP JSON
   files that the Python scripts read.

## Running the HOL theory

In HOL Light, started in `mlx-native` with `../s2n-bignum` in
`HOLLIGHT_LOAD_PATH` (as `tools/build-proof.sh` sets it):

```
needs "spec/fips204/properties/fips204_properties.ml";;
```

This takes about 7 minutes of CPU time, almost all of it loading
`Library/ringtheory.ml`.

## Running the HOL tests

In the same way:

```
needs "spec/fips204/tests/mldsa_kat.ml";;
mldsa_kat "keygen44";;
```

`mldsa_kat id` returns a theorem such as
`|- mldsa_keygen_internal mldsa44 xi = (pk,sk)` with explicit byte lists
and prints whether the result matches the expected value (`PASS` or
`FAIL`); if it does not, `mldsa_kat` fails. The tests are
named in `mldsa_kat_ids`: `keygenN`, `signN`, `verifyN_valid` and
`verifyN_reject` for N = 44, 65 and 87. The signing tests evaluate
`mldsa_sign_internal` (deterministic, with the formatted message M' and
the bound `NONE` on the attempts, the search of FIPS 204) to
`MLDSA_Sign_Success sg`, with the attempts before the accepted one proved
to be rejected; the verification tests evaluate `mldsa_verify_internal` to
`MLDSA_Verify_Success` or `MLDSA_Verify_Error_InvalidSignature`.
Loading `mldsa_kat.ml` (with `mldsa_eval.ml` and the files of
`spec/fips202/tests` and `spec/fips203/tests` that it uses) takes under a
minute on top of `spec/fips204/properties/fips204_properties.ml`. Each test
takes from under a minute to about 12 minutes of CPU time and all 12
about 41 minutes (see Results). `mldsa_kat_all()` runs them all in one
session, also after one has failed, and then fails, naming the failed
tests, if any did; but the tests are independent and can be run in
parallel HOL sessions. The vectors are made by

```
python3 -B spec/fips204/tests/make_vectors.py ACVPDIR spec/fips204/tests/vectors
```

with `ACVPDIR` as for the Python checks below. The test cases used are noted
at the top of each file in `vectors/`. `make_vectors.py` picks them by the
rules stated at its top: for each parameter set the first keyGen test
case; among the deterministic signing test cases of the internal
interface whose signing has an attempt rejected by the bound on z and one
rejected by the low bits of r, the first with the fewest attempts; the
first accepted verification test case of the internal interface; and the
first rejected one that only the final comparison of the challenge hashes
rejects. It checks the expected results of these test cases with
`ref_mldsa.py`, and fails without writing anything unless the files give
exactly one test case for each test.

## Running the Python checks

These need the files `prompt.json` and `expectedResults.json` of
`ML-DSA-keyGen-FIPS204`, `ML-DSA-sigGen-FIPS204` and
`ML-DSA-sigVer-FIPS204` in `gen-val/json-files` of
https://github.com/usnistgov/ACVP-Server at the release tag v1.1.0.43, in
a directory `ACVPDIR` laid out like `gen-val/json-files`
(`ACVPDIR/ML-DSA-keyGen-FIPS204/prompt.json` and so on). `acvp_files.py`
names the tag and the SHA-256 of each file, and the scripts fail unless
the files have them. To fetch the files and run the checks:

```
for d in ML-DSA-keyGen-FIPS204 ML-DSA-sigGen-FIPS204 ML-DSA-sigVer-FIPS204; do
  for f in prompt expectedResults; do
    curl -sSfL --create-dirs -o ACVPDIR/$d/$f.json \
      https://raw.githubusercontent.com/usnistgov/ACVP-Server/v1.1.0.43/gen-val/json-files/$d/$f.json
  done
done
python3 -B spec/fips204/tests/check_acvp.py ACVPDIR
```

An optional second argument limits the number of test cases used from each
test group.

## Results

`check_acvp.py` passes all 615 test cases of these files (75 keyGen, 360
sigGen and 180 sigVer).

All 12 HOL tests pass. These are their CPU times as `mldsa_kat` prints
them, with the four tests of each parameter set run one after another in
one native binary built by `tools/build-proof.sh` (with `HOL_PAR=1`), on
a 64-core AArch64 machine shared with other proofs:

| Test          | ML-DSA-44 | ML-DSA-65 | ML-DSA-87 |
|---------------|----------:|----------:|----------:|
| keygen        |      43 s |      74 s |     127 s |
| sign          |     265 s |     390 s |     742 s |
| verify_valid  |      76 s |     117 s |     215 s |
| verify_reject |      74 s |     113 s |     247 s |

The signing tests make 3 (ML-DSA-44, ML-DSA-65) and 4 (ML-DSA-87) signing
attempts, of which at least one is rejected by the bound on z and one by
the low bits of r. The accepted one takes most of the time, since all of
its coefficient checks and hints are evaluated, whereas a rejected attempt
stops at the first coefficient that fails a check. The rejected signatures
of the verification tests have a modified z (ML-DSA-44, ML-DSA-87) or a
modified message (ML-DSA-65), according to `internalProjection.json` of
the same tag; z stays within the bound, so that all three are rejected
only by the final comparison of the challenge hashes, after every step of
verification has been evaluated.
