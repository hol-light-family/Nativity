# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# Check the key checks of ref_mlkem.py against the NIST ACVP encapDecap
# files (see acvp_files.py).
# usage: python3 -B check_keychecks.py ACVPDIR
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import acvp_files
import ref_mlkem as R
d = sys.argv[1]
P = acvp_files.load(d, 'ML-KEM-encapDecap-FIPS203/prompt.json')
E = acvp_files.load(d, 'ML-KEM-encapDecap-FIPS203/expectedResults.json')
exp = {(g['tgId'], t['tcId']): t for g in E['testGroups'] for t in g['tests']}
ok = bad = 0
checked = {'encapsulationKeyCheck': 0, 'decapsulationKeyCheck': 0}
for g in P['testGroups']:
    p = R.PARAMS[g['parameterSet']]
    for t in g['tests']:
        e = exp[(g['tgId'], t['tcId'])]
        if g['function'] == 'encapsulationKeyCheck':
            got = R.ek_check(p, bytes.fromhex(t['ek']))
        elif g['function'] == 'decapsulationKeyCheck':
            got = R.dk_check(p, bytes.fromhex(t['dk']))
        else:
            continue
        checked[g['function']] += 1
        if got == e['testPassed']: ok += 1
        else:
            bad += 1
            print('FAIL', g['function'], g['parameterSet'], t['tcId'])
print('keychecks ok', ok, 'bad', bad)
for f, n in checked.items():
    if n == 0: print('keychecks: no', f, 'test case')
# Fail on any mismatch, and if either kind of check gave no test case.
if bad or not all(checked.values()):
    sys.exit('check_keychecks.py: FAIL')
