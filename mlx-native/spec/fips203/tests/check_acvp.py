# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# Check ref_mlkem.py against the NIST ACVP keyGen and encapDecap files
# (see acvp_files.py).
# usage: python3 -B check_acvp.py ACVPDIR MAXPERGROUP
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import acvp_files
import ref_mlkem as R

def hx(s): return bytes.fromhex(s)

def check_keygen(d, limit):
    P = acvp_files.load(d, 'ML-KEM-keyGen-FIPS203/prompt.json')
    E = acvp_files.load(d, 'ML-KEM-keyGen-FIPS203/expectedResults.json')
    exp = {(g['tgId'], t['tcId']): t
           for g in E['testGroups'] for t in g['tests']}
    ok = bad = 0
    for g in P['testGroups']:
        p = R.PARAMS[g['parameterSet']]
        for t in g['tests'][:limit]:
            ek, dk = R.keygen_internal(p, hx(t['d']), hx(t['z']))
            e = exp[(g['tgId'], t['tcId'])]
            if ek == hx(e['ek']) and dk == hx(e['dk']): ok += 1
            else: bad += 1; print('keygen FAIL', g['parameterSet'], t['tcId'])
    print('keygen ok', ok, 'bad', bad)
    return bad == 0 and ok > 0

def check_encdec(d, limit):
    P = acvp_files.load(d, 'ML-KEM-encapDecap-FIPS203/prompt.json')
    E = acvp_files.load(d, 'ML-KEM-encapDecap-FIPS203/expectedResults.json')
    exp = {(g['tgId'], t['tcId']): t
           for g in E['testGroups'] for t in g['tests']}
    ok = bad = 0
    checked = {'encapsulation': 0, 'decapsulation': 0}
    for g in P['testGroups']:
        p = R.PARAMS[g['parameterSet']]
        for t in g['tests'][:limit]:
            e = exp[(g['tgId'], t['tcId'])]
            if g['function'] == 'encapsulation':
                kk, c = R.encaps_internal(p, hx(t['ek']), hx(t['m']))
                good = kk == hx(e['k']) and c == hx(e['c'])
            elif g['function'] == 'decapsulation':
                kk = R.decaps_internal(p, hx(t['dk']), hx(t['c']))
                good = kk == hx(e['k'])
            else:
                continue
            checked[g['function']] += 1
            if good: ok += 1
            else:
                bad += 1
                print('FAIL', g['function'], g['parameterSet'], t['tcId'])
    print('encdec ok', ok, 'bad', bad)
    for f, n in checked.items():
        if n == 0: print('encdec: no', f, 'test case')
    return bad == 0 and all(checked.values())

if __name__ == '__main__':
    d, limit = sys.argv[1], int(sys.argv[2])
    results = [check_keygen(d, limit), check_encdec(d, limit)]
    # Fail on any mismatch, and if keyGen, encapsulation or decapsulation
    # gave no test case to check.
    if not all(results):
        sys.exit('check_acvp.py: FAIL')
