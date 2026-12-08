# Tests for the SHA-3 and ML-KEM specifications

This directory and `spec/fips202/tests/` contain validation and testing
material for the formal specifications in `spec/`:

 - `spec/fips202/fips202.ml`: SHA-3 (FIPS 202)
 - `spec/fips203/fips203.ml`: ML-KEM (FIPS 203)
 - `spec/fips203/properties/`: properties of the ML-KEM specification,
   including the NTT-domain forms `KPKE_*_FIPS` of FIPS 203 Algorithms 13-15

## Files

 - `spec/fips202/tests/fips202_eval.ml`: conversions evaluating the FIPS
   202 functions by proof.
 - `spec/fips202/tests/keccak_bridge.ml`: the theorem
   `KECCAK_F1600_BRIDGE` identifying `keccak_f1600` of
   `spec/fips202/fips202.ml` with the lane-list `keccak 24` of
   s2n-bignum's `common/keccak_spec.ml`, and a faster evaluator of
   `keccak_f1600` based on it. The proofs about the machine code (in
   `mlkem/`, `mldsa/` and `lib/`) get the same theorem from
   `spec/fips202/properties/keccak_f1600.ml`, which needs the memory
   model of `base.ml` and so cannot be loaded here.
 - `spec/fips202/tests/fips202_test.ml`: standard SHA-3 test vectors as
   theorems.
 - `mlkem_eval.ml`: evaluation of the ML-KEM functions by proof
   (`MLKEM_EVAL_CONV`, `MLKEM_TOP_EVAL_CONV`), via the `KPKE_*_FIPS` theorems.
 - `mlkem_kat.ml`: known-answer tests on NIST ACVP vectors.
 - `vectors/*.ml`: the ACVP vectors used, as HOL terms. They are NIST's
   data, under the license that ACVP-Server's README states for its
   content, the NIST Software License (SPDX identifier `NIST-Software`).
   Each file names its source and repeats the license notice.
 - `make_vectors.py`: generates `vectors/` from the ACVP JSON files.
 - `acvp_files.py`: the ACVP-Server tag and the SHA-256 of the ACVP JSON
   files that the Python scripts read.
 - `ref_mlkem.py`: a direct Python transcription of the HOL definitions in
   `spec/fips203/fips203.ml`, used for fast (non-formal) cross-checking.
 - `check_acvp.py`, `check_keychecks.py`: run `ref_mlkem.py` on all the ACVP
   keyGen, encapsulation, decapsulation and key-check vectors.

## Running the HOL tests

In HOL Light, started in `mlx-native` with `../s2n-bignum` in
`HOLLIGHT_LOAD_PATH` (as `tools/build-proof.sh` sets it):

```
needs "spec/fips203/properties/fips203_properties.ml";;  (* about 10 seconds *)
needs "spec/fips202/tests/fips202_test.ml";;   (* SHA-3 test vectors, a few minutes *)
needs "spec/fips203/tests/mlkem_kat.ml";;
mlkem_kat "keygen512";;
```

`mlkem_kat id` returns a theorem such as
`|- mlkem_keygen_internal mlkem512 d z = (ek,dk)` with explicit byte lists
and prints whether the result matches the expected value (`PASS` or
`FAIL`); if it does not, `mlkem_kat` fails. The tests are
named in `mlkem_kat_ids`: `keygenN`, `encapsN`, `decapsN_valid` and
`decapsN_reject` for N = 512, 768 and 1024, where the last two use a valid
ciphertext and an implicitly rejected one. Each takes from about 10 minutes
to over an hour, almost all of it evaluating Keccak, so `mlkem_kat_all()`
takes many hours, but the tests are independent and can be run in parallel
HOL sessions. `mlkem_kat_all()` runs every test, also after one has
failed, and then fails, naming the failed tests, if any did.

## Running the Python checks

These need the files `prompt.json` and `expectedResults.json` of
`ML-KEM-keyGen-FIPS203` and `ML-KEM-encapDecap-FIPS203` in
`gen-val/json-files` of https://github.com/usnistgov/ACVP-Server at the
release tag v1.1.0.43, in a directory `ACVPDIR` laid out like
`gen-val/json-files` (`ACVPDIR/ML-KEM-keyGen-FIPS203/prompt.json` and so
on). `acvp_files.py` names the tag and the SHA-256 of each file, and the
scripts fail unless the files have them. To fetch the files and run the
checks:

```
for d in ML-KEM-keyGen-FIPS203 ML-KEM-encapDecap-FIPS203; do
  for f in prompt expectedResults; do
    curl -sSfL --create-dirs -o ACVPDIR/$d/$f.json \
      https://raw.githubusercontent.com/usnistgov/ACVP-Server/v1.1.0.43/gen-val/json-files/$d/$f.json
  done
done
python3 -B spec/fips203/tests/check_acvp.py ACVPDIR 1000
python3 -B spec/fips203/tests/check_keychecks.py ACVPDIR
python3 -B spec/fips203/tests/make_vectors.py ACVPDIR spec/fips203/tests/vectors
```

The second argument of `check_acvp.py` limits the number of test cases used
from each test group. The vectors in `vectors/` are made from these files.
`make_vectors.py` takes, for each parameter set, the first keyGen and the
first encapsulation test case and the first valid and the first rejected
decapsulation test case, checks their expected results with
`ref_mlkem.py`, and fails without writing anything unless the files give
exactly one test case for each test.

## Results

`check_acvp.py` and `check_keychecks.py` pass all 240 test cases of these
files (75 keyGen, 105 encapsulation/decapsulation, 60 key checks). All 12
HOL tests pass. These are their CPU times when all 12 run in parallel on
one machine (alone, `keygen512` takes about 700 seconds):

| Test          | ML-KEM-512 | ML-KEM-768 | ML-KEM-1024 |
|---------------|-----------:|-----------:|------------:|
| keygen        |     1536 s |     2388 s |      3132 s |
| encaps        |     1599 s |     2448 s |      3515 s |
| decaps_valid  |     1894 s |     3193 s |      4645 s |
| decaps_reject |     2023 s |     3078 s |      4765 s |

The ACVP test cases used are noted at the top of each file in `vectors/`.
