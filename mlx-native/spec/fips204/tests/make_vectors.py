# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# Convert NIST ACVP ML-DSA test vectors (JSON files from the ACVP-Server
# repository, gen-val/json-files/ML-DSA-{keyGen,sigGen,sigVer}-FIPS204)
# into HOL term files for mldsa_kat.ml.
#
# Usage: python3 make_vectors.py ACVPDIR OUTDIR
#
# where ACVPDIR has the files of acvp_files.py: prompt.json and
# expectedResults.json of ML-DSA-keyGen-FIPS204, ML-DSA-sigGen-FIPS204 and
# ML-DSA-sigVer-FIPS204. For each parameter set N = 44, 65, 87 this takes
# these test cases, using the Python transcription ref_mldsa.py:
#
#  - keygenN: the first keyGen test case.
#  - signN: among the deterministic sigGen test cases of the internal
#    interface with a message (not an external mu) whose signing has an
#    attempt rejected by the bound on z and one rejected by the low bits of
#    r, the first one with the fewest attempts. So the KAT proves both
#    kinds of rejection, with as few attempts as that allows. (The other
#    two checks, of ct0 and of the number of hints, reject very rarely.)
#  - verifyN_valid: the first accepted sigVer test case of the internal
#    interface with a message.
#  - verifyN_reject: the first rejected one whose hint unpacks and whose
#    z is within the bound, so that only the final comparison of the
#    challenge hashes rejects it and the KAT evaluates every step of
#    verification.
#
# The number of signing attempts and the checks that reject them are
# recorded in the file. The script checks the expected results of these
# test cases with ref_mldsa.py. Unless the JSON files give exactly one
# test case for each of keygenN, signN, verifyN_valid and verifyN_reject,
# it fails and writes nothing.

import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import acvp_files
import ref_mldsa as R

# Explicit byte lists, at most 79 columns with the indentation used below
# and room for the closing ]:byte list`]; on the last line.

def hol_bytes(h):
    words = ['word %d' % x for x in bytes.fromhex(h)]
    if not words:
        return '`[]:byte list`'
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

def write(outdir, name, source, comments, fields):
    # SOURCE: the name of the ACVP files, the tgId and the tcId
    with open(os.path.join(outdir, name + '.ml'), 'w') as f:
        f.write(acvp_files.vectors_header(
            *source, 'spec/fips204/tests/make_vectors.py'))
        for c in comments:
            f.write('(* %s *)\n' % c.ljust(73))
        f.write('\nmldsa_kat_vector "%s"\n [' % name)
        f.write(';\n  '.join('"%s",\n    %s' % (k, v) for k, v in fields))
        f.write('];;\n')

def attempts(P, sk, mu, rnd):
    # The signature, and for each signing attempt before the accepted one
    # the first check of FIPS 204 Algorithm 7 that rejects it: 'z' (the
    # bound on z), 'r0' (the low bits of r), 'ct0' (the bound on ct0) or
    # 'hints' (the number of hints). R.sign_attempt decides which attempts
    # are rejected; the checks are repeated here only to say why.
    k, l, eta, tau, lam, g1, g2, omega = P
    c = R.bitlen(2 * eta)
    rho, key = sk[0:32], sk[32:64]
    s1b = R.slice_(128, 32 * c * l, sk)
    s2b = R.slice_(128 + 32 * c * l, 32 * c * k, sk)
    t0b = R.slice_(128 + 32 * c * (l + k), 416 * k, sk)
    s1 = [R.poly(lambda j, i=i: eta - R.field(c, s1b, 256 * i + j))
          for i in range(l)]
    s2 = [R.poly(lambda j, i=i: eta - R.field(c, s2b, 256 * i + j))
          for i in range(k)]
    t0 = [R.poly(lambda j, i=i: 4096 - R.field(13, t0b, 256 * i + j))
          for i in range(k)]
    rhopp = R.H(bytes(key) + bytes(rnd) + bytes(mu), 64)
    A = [[R.expand_a(rho, i, j) for j in range(l)] for i in range(k)]
    beta = tau * eta
    why = []
    while True:
        kappa = l * len(why)
        sg = R.sign_attempt(P, A, s1, s2, t0, mu, rhopp, kappa)
        if sg is not None:
            return sg, why
        y = [R.expand_mask(g1, rhopp, kappa, i) for i in range(l)]
        w = [R.rdot(A[i], y) for i in range(k)]
        w1 = lambda n: R.highbits(g2, w[n // 256][n % 256])
        ct = R.H(bytes(mu) + R.encode(R.bitlen((R.Q - 1) // (2 * g2) - 1),
                                      256 * k, w1), lam // 4)
        cc = R.sample_in_ball(tau, ct)
        z = [R.radd(y[i], R.rmul(cc, s1[i])) for i in range(l)]
        r = [R.rsub(w[i], R.rmul(cc, s2[i])) for i in range(k)]
        ct0 = [R.rmul(cc, t0[i]) for i in range(k)]
        if not R.vec_norm_lt(l, g1 - beta, z):
            why.append('z')
        elif not all(abs(R.lowbits(g2, x)) < g2 - beta
                     for ri in r for x in ri):
            why.append('r0')
        elif not R.vec_norm_lt(k, g2, ct0):
            why.append('ct0')
        else:
            why.append('hints')

def rejection(P, pk, sg):
    # For a public key and signature that R.verify_internal rejects, the
    # first step of FIPS 204 Algorithm 8 that rejects them: 'length' (of
    # pk or sg), 'hint' (the hint does not unpack), 'z' (z is not within
    # the bound) or 'ct' (the challenge hashes differ).
    k, l, eta, tau, lam, g1, g2, omega = P
    c = 1 + R.bitlen(g1 - 1)
    if (len(pk) != 32 + 320 * k or
        len(sg) != lam // 4 + 32 * c * l + omega + k):
        return 'length'
    zb = R.slice_(lam // 4, 32 * c * l, sg)
    hb = R.slice_(lam // 4 + 32 * c * l, omega + k, sg)
    if R.hintbitunpack(k, omega, hb) is None:
        return 'hint'
    z = [R.poly(lambda j, i=i: g1 - R.field(c, zb, 256 * i + j))
         for i in range(l)]
    if not R.vec_norm_lt(l, g1 - tau * eta, z):
        return 'z'
    return 'ct'

def main(acvp, outdir):
    def load(name):
        p = acvp_files.load(acvp, name + '/prompt.json')
        e = acvp_files.load(acvp, name + '/expectedResults.json')
        res = {(g['tgId'], t['tcId']): t
               for g in e['testGroups'] for t in g['tests']}
        return p, res
    n = lambda ps: ps.split('-')[-1]
    out = []   # the arguments of write for each file, written at the end
    queue = lambda *args: out.append(args)
    p, res = load('ML-DSA-keyGen-FIPS204')
    for g in p['testGroups']:
        ps = g['parameterSet']
        t = g['tests'][0]; e = res[(g['tgId'], t['tcId'])]
        assert (R.keygen_internal(R.PARAMS[ps], bytes.fromhex(t['seed'])) ==
                (bytes.fromhex(e['pk']), bytes.fromhex(e['sk'])))
        queue(outdir, 'keygen' + n(ps),
              ('ML-DSA-keyGen-FIPS204', g['tgId'], t['tcId']),
              ['ACVP keyGen, %s, tgId %d tcId %d' % (ps, g['tgId'], t['tcId'])],
              [('xi', hol_bytes(t['seed'])), ('pk', hol_bytes(e['pk'])),
               ('sk', hol_bytes(e['sk']))])
    p, res = load('ML-DSA-sigGen-FIPS204')
    for g in p['testGroups']:
        ps = g['parameterSet']
        if not (g['deterministic'] and g['signatureInterface'] == 'internal'
                and not g.get('externalMu')):
            continue
        P = R.PARAMS[ps]
        rnd = bytes(32)
        best = None
        for t in g['tests']:
            e = res[(g['tgId'], t['tcId'])]
            sk, m = bytes.fromhex(t['sk']), bytes.fromhex(t['message'])
            mu = R.H(R.slice_(64, 64, sk) + m, 64)
            sg, why = attempts(P, sk, mu, rnd)
            assert sg == bytes.fromhex(e['signature'])
            if ('z' in why and 'r0' in why and
                (best is None or len(why) < len(best[1]))):
                best = t, why
        if best is None:
            continue
        t, why = best
        e = res[(g['tgId'], t['tcId'])]
        queue(outdir, 'sign' + n(ps),
              ('ML-DSA-sigGen-FIPS204', g['tgId'], t['tcId']),
              ['ACVP sigGen, %s, internal interface, deterministic,' % ps,
               'tgId %d tcId %d, %d signing attempts'
               % (g['tgId'], t['tcId'], len(why) + 1),
               'attempts rejected by the check of: %s' % ', '.join(why)],
              [('sk', hol_bytes(t['sk'])), ('m', hol_bytes(t['message'])),
               ('rnd', hol_bytes(rnd.hex())),
               ('sg', hol_bytes(e['signature']))])
    p, res = load('ML-DSA-sigVer-FIPS204')
    for g in p['testGroups']:
        ps = g['parameterSet']
        if not (g['signatureInterface'] == 'internal'
                and not g.get('externalMu')):
            continue
        P = R.PARAMS[ps]
        done = set()
        for t in g['tests']:
            e = res[(g['tgId'], t['tcId'])]
            pk, sg = bytes.fromhex(t['pk']), bytes.fromhex(t['signature'])
            ok = R.verify_internal(P, pk, bytes.fromhex(t['message']), sg)
            assert ok == e['testPassed']
            kind = 'valid' if ok else 'reject'
            if kind in done or not ok and rejection(P, pk, sg) != 'ct':
                continue
            done.add(kind)
            queue(outdir, 'verify%s_%s' % (n(ps), kind),
                  ('ML-DSA-sigVer-FIPS204', g['tgId'], t['tcId']),
                  ['ACVP sigVer, %s, internal interface, tgId %d tcId %d'
                   % (ps, g['tgId'], t['tcId']),
                   'expected result: %s' % (
                       'accepted' if ok else
                       'rejected by the comparison of the challenge hashes')],
                  [('pk', hol_bytes(t['pk'])), ('m', hol_bytes(t['message'])),
                   ('sg', hol_bytes(t['signature'])),
                   ('ok', '`T`' if ok else '`F`')])
            if len(done) == 2:
                break
    names = sorted(args[1] for args in out)
    want = sorted(f % k for k in ('44', '65', '87')
                  for f in ('keygen%s', 'sign%s', 'verify%s_valid',
                            'verify%s_reject'))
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
