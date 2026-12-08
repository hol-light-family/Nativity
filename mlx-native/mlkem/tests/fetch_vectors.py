# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# Download the ACVP and Wycheproof ML-KEM vectors that mlkem-native's
# clients use, with the clients' own download functions, into
# test/acvp/.acvp-data and test/wycheproof/.wycheproof-data under the
# current directory: the ACVP files of ACVP-Server at the tag ACVP_TAG
# (ACVP_TAG in env.sh), and the Wycheproof files of the version that the
# client pins. Check that the ACVP files are exactly those in SHA256 for
# that tag. Exit with status 1 if a download or the check fails.
#
# usage: python3 fetch_vectors.py MLKEM_NATIVE_CHECKOUT ACVP_TAG

import hashlib, os, sys

# The SHA-256 of the files gen-val/json-files/PATH of
# https://github.com/usnistgov/ACVP-Server that the ACVP client downloads,
# by tag and PATH
SHA256 = {
    'v1.1.0.43': {
        'ML-KEM-keyGen-FIPS203/prompt.json':
            '3f9ce34f6c836c77958bad2729e837c3b213f44ac36c3065976e7acca6389523',
        'ML-KEM-keyGen-FIPS203/expectedResults.json':
            'a253d0ad91c95ebea5b409673defef0aa49d65d4ed72286399e2e798ddf073a4',
        'ML-KEM-encapDecap-FIPS203/prompt.json':
            '998e22dfb12efb14ce9fdff911ca634b13612819a1806f25da69adba7e16db91',
        'ML-KEM-encapDecap-FIPS203/expectedResults.json':
            '9089ec6ff2424da9f2782b89b2f831a329a3e28d6e5e24b802b78ff36ac61cdf',
        'ML-KEM-encapDecap-FIPS203-tr1/prompt.json':
            'a25430d886a8212a21ed0d4015eb91aa30d555588465d47da04ffb45236d27fd',
        'ML-KEM-encapDecap-FIPS203-tr1/expectedResults.json':
            'aa846067d30bebcfe4e839b076b1df5cdeb14332912b3e02dfe8d00c614098b4',
    },
}


def load(name, path):
    src = open(path).read()
    # Keep the definitions only: drop the argument parsing and main code
    cut = src.index('parser = argparse.ArgumentParser')
    mod = type(sys)(name)
    exec(compile(src[:cut], path, 'exec'), mod.__dict__)
    return mod


def check_acvp(tag):
    # The files under the client's directory for TAG, and their SHA-256,
    # must be those of SHA256[tag]
    if tag not in SHA256:
        print('acvp: no SHA-256 for the files of %s' % tag)
        return False
    d = 'test/acvp/.acvp-data/%s/files' % tag
    got = {}
    for root, _, files in os.walk(d):
        for f in files:
            path = os.path.join(root, f)
            with open(path, 'rb') as h:
                got[os.path.relpath(path, d)] = hashlib.sha256(
                    h.read()).hexdigest()
    ok = got == SHA256[tag]
    for path in sorted(set(got) | set(SHA256[tag])):
        if got.get(path) != SHA256[tag].get(path):
            print('acvp: %s/%s: %s' % (d, path, 'not expected' if
                  path not in SHA256[tag] else 'missing' if path not in got
                  else 'wrong SHA-256'))
    return ok


m, tag = sys.argv[1], sys.argv[2]
a = load('acvp', m + '/test/acvp/acvp_client.py')
acvp_ok = a.download_acvp_files(tag) and check_acvp(tag)
print('acvp', tag, acvp_ok)
w = load('wyche', m + '/test/wycheproof/wycheproof_client.py')
wyche_ok = w.download_wycheproof_files(
    w.get_wycheproof_data_dir('test/wycheproof/.wycheproof-data'))
print('wycheproof', wyche_ok)
# The download functions report a failure by returning False
if not (acvp_ok and wyche_ok):
    sys.exit('fetch_vectors.py: downloading or checking the vectors failed')
