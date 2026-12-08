# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# Convert NIST ACVP ML-KEM test vectors (JSON files from the ACVP-Server
# repository, gen-val/json-files/ML-KEM-keyGen-FIPS203 and
# ML-KEM-encapDecap-FIPS203) into HOL term files for mlkem_kat.ml.
#
# Usage: python3 make_vectors.py ACVPDIR OUTDIR
#
# where ACVPDIR has the files of acvp_files.py: prompt.json and
# expectedResults.json of ML-KEM-keyGen-FIPS203 and
# ML-KEM-encapDecap-FIPS203, at the tag given there. For each parameter
# set this takes the first keyGen and the first encapsulation test case,
# and the first valid and the first rejected decapsulation test case
# (classified using the Python mirror ref_mlkem.py). It checks that
# ref_mlkem.py gives the expected results of these test cases. Unless the
# JSON files give exactly one test case for each of keygenN, encapsN,
# decapsN_valid and decapsN_reject (N = 512, 768, 1024), the script fails
# and writes nothing.

import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import acvp_files
import ref_mlkem as R

# Explicit byte lists, at most 79 columns with the indentation used below
# and room for the closing ]:byte list`]; on the last line.

def hol_bytes(h):
    words = ['word %d' % x for x in bytes.fromhex(h)]
    lines, cur = [], ''
    for i, w in enumerate(words):
        last = i == len(words) - 1
        piece = w + ('' if last else ';')
        limit = 73 - 6 - (16 if last else 0)
        if cur and len(cur) + len(piece) > limit:
            lines.append(cur.rstrip())
            cur = ''
        cur += piece + ' '
    lines.append(cur.rstrip())
    return '`[' + '\n      '.join(lines) + ']:byte list`'

def write(outdir, name, source, comment, fields):
    # SOURCE: the name of the ACVP files, the tgId and the tcId
    with open(os.path.join(outdir, name + '.ml'), 'w') as f:
        f.write(acvp_files.vectors_header(
            *source, 'spec/fips203/tests/make_vectors.py'))
        f.write('(* %s *)\n\n' % comment)
        f.write('mlkem_kat_vector "%s"\n [' % name)
        f.write(';\n  '.join('"%s",\n    %s' % (k, hol_bytes(v))
                            for k, v in fields))
        f.write('];;\n')

def main(acvp, outdir):
    def load(name):
        p = acvp_files.load(acvp, name + '/prompt.json')
        e = acvp_files.load(acvp, name + '/expectedResults.json')
        return p, {(g['tgId'], t['tcId']): t
                   for g in e['testGroups'] for t in g['tests']}
    hx = bytes.fromhex
    out = []   # the arguments of write for each file, written at the end
    queue = lambda *args: out.append(args)
    KP, KE = load('ML-KEM-keyGen-FIPS203')
    EP, EE = load('ML-KEM-encapDecap-FIPS203')
    for g in KP['testGroups']:
        ps = g['parameterSet']; n = ps.split('-')[-1]
        t = g['tests'][0]; e = KE[(g['tgId'], t['tcId'])]
        assert (R.keygen_internal(R.PARAMS[ps], hx(t['d']), hx(t['z'])) ==
                (hx(e['ek']), hx(e['dk'])))
        queue(outdir, 'keygen' + n,
              ('ML-KEM-keyGen-FIPS203', g['tgId'], t['tcId']),
              'ACVP keyGen, %s, tgId %d tcId %d' % (ps, g['tgId'], t['tcId']),
              [('d', t['d']), ('z', t['z']), ('ek', e['ek']), ('dk', e['dk'])])
    for g in EP['testGroups']:
        ps = g['parameterSet']; n = ps.split('-')[-1]
        if g['function'] == 'encapsulation':
            t = g['tests'][0]; e = EE[(g['tgId'], t['tcId'])]
            assert (R.encaps_internal(R.PARAMS[ps], hx(t['ek']), hx(t['m'])) ==
                    (hx(e['k']), hx(e['c'])))
            queue(outdir, 'encaps' + n,
                  ('ML-KEM-encapDecap-FIPS203', g['tgId'], t['tcId']),
                  'ACVP encapDecap, %s encapsulation, tgId %d tcId %d'
                  % (ps, g['tgId'], t['tcId']),
                  [('ek', t['ek']), ('m', t['m']),
                   ('k', e['k']), ('c', e['c'])])
        elif g['function'] == 'decapsulation':
            p = R.PARAMS[ps]; k = p[0]
            done = set()
            for t in g['tests']:
                dk = bytes.fromhex(t['dk']); c = bytes.fromhex(t['c'])
                m1 = R.kpke_decrypt(p, dk[:384 * k], c)
                kk1, r1 = R.G(m1 + dk[768 * k + 32:768 * k + 64])
                ok = R.kpke_encrypt(p, dk[384 * k:768 * k + 32], m1, r1) == c
                kind = 'valid' if ok else 'reject'
                if kind in done: continue
                done.add(kind)
                e = EE[(g['tgId'], t['tcId'])]
                assert R.decaps_internal(p, dk, c) == hx(e['k'])
                queue(outdir, 'decaps%s_%s' % (n, kind),
                      ('ML-KEM-encapDecap-FIPS203', g['tgId'], t['tcId']),
                      'ACVP encapDecap, %s decapsulation, tgId %d tcId %d '
                      '(%s)' % (ps, g['tgId'], t['tcId'], kind),
                      [('dk', t['dk']), ('c', t['c']), ('k', e['k'])])
    names = sorted(args[1] for args in out)
    want = sorted(f % k for k in ('512', '768', '1024')
                  for f in ('keygen%s', 'encaps%s', 'decaps%s_valid',
                            'decaps%s_reject'))
    if names != want:
        sys.exit('make_vectors.py: not one test case for each file, '
                 'nothing written; missing: %s; more than one: %s; '
                 'unexpected: %s' % (
                     ' '.join(sorted(set(want) - set(names))) or '-',
                     ' '.join(sorted(set(x for x in names
                                         if names.count(x) > 1))) or '-',
                     ' '.join(sorted(set(names) - set(want))) or '-'))
    for args in out:
        write(*args)

if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
