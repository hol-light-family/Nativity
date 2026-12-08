# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# The NIST ACVP files that check_acvp.py and make_vectors.py read: the
# files gen-val/json-files/PATH of https://github.com/usnistgov/ACVP-Server
# at the release tag TAG, for the paths PATH in SHA256. The scripts take a
# directory ACVPDIR laid out like gen-val/json-files, and
# load(ACVPDIR, PATH) fails unless ACVPDIR/PATH has the SHA-256 given
# here, so that the results in README.md and the files in
# spec/fips204/tests/vectors/ come from exactly these files.

import hashlib, json, os, sys, textwrap

TAG = 'v1.1.0.43'
URL = ('https://raw.githubusercontent.com/usnistgov/ACVP-Server/%s/'
       'gen-val/json-files/' % TAG)
SHA256 = {
    'ML-DSA-keyGen-FIPS204/prompt.json':
        '43e81ad820e495dbcad086fe27c1008393a8c32100bbbff77c558c3f06dcefef',
    'ML-DSA-keyGen-FIPS204/expectedResults.json':
        '361f47ca19d592adcc66ff2cb591686ad785fea157b295648738bed6921a68df',
    'ML-DSA-sigGen-FIPS204/prompt.json':
        '447749d72817b211160d243311ce32302f3023e59c355b0f70be2bd3e9e7830d',
    'ML-DSA-sigGen-FIPS204/expectedResults.json':
        '228d011bbe274aeb93e22eea1e0d57b78f43795cf6a64fb5ef1e626485a0bedb',
    'ML-DSA-sigVer-FIPS204/prompt.json':
        'e2cba4589389756fa0bea1a7e6837138bf0a81f9d14234c9ee8f6d33caa1654e',
    'ML-DSA-sigVer-FIPS204/expectedResults.json':
        'e1d84ef1b2f35196278ab0b0ed6a46ec62cc03d2dfa92c564199e1999bfb8ea6',
}

def load(acvpdir, path):
    f = os.path.join(acvpdir, path)
    try:
        with open(f, 'rb') as h:
            data = h.read()
    except OSError as e:
        sys.exit('%s: %s; get it from %s%s' % (f, e.strerror, URL, path))
    if hashlib.sha256(data).hexdigest() != SHA256[path]:
        sys.exit('%s: not the file of ACVP-Server %s; get it from %s%s'
                 % (f, TAG, URL, path))
    return json.loads(data)

# ACVP-Server has no LICENSE file; its README.md states this license for
# the content of the repository, the NIST Software License (SPDX
# identifier NIST-Software). Its notice asks that copies keep it intact
# and that changed works say how they were changed, so vectors_header()
# gives both at the top of each file in spec/fips204/tests/vectors/.

NOTICE = """\
NIST-developed software is provided by NIST as a public service. You may
use, copy, and distribute copies of the software in any medium, provided
that you keep intact this entire notice. You may improve, modify, and
create derivative works of the software or any portion of the software,
and you may copy and distribute such modifications or works. Modified
works should carry a notice stating that you changed the software and
should note the date and nature of any such change. Please explicitly
acknowledge the National Institute of Standards and Technology as the
source of the software.

NIST-developed software is expressly provided "AS IS." NIST MAKES NO
WARRANTY OF ANY KIND, EXPRESS, IMPLIED, IN FACT, OR ARISING BY OPERATION
OF LAW, INCLUDING, WITHOUT LIMITATION, THE IMPLIED WARRANTY OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE, NON-INFRINGEMENT, AND
DATA ACCURACY. NIST NEITHER REPRESENTS NOR WARRANTS THAT THE OPERATION
OF THE SOFTWARE WILL BE UNINTERRUPTED OR ERROR-FREE, OR THAT ANY DEFECTS
WILL BE CORRECTED. NIST DOES NOT WARRANT OR MAKE ANY REPRESENTATIONS
REGARDING THE USE OF THE SOFTWARE OR THE RESULTS THEREOF, INCLUDING BUT
NOT LIMITED TO THE CORRECTNESS, ACCURACY, RELIABILITY, OR USEFULNESS OF
THE SOFTWARE.

You are solely responsible for determining the appropriateness of using
and distributing the software and you assume all risks associated with
its use, including but not limited to the risks and costs of program
errors, compliance with applicable laws, damage to or loss of data,
programs or equipment, and the unavailability or interruption of
operation. This software is not intended to be used in any situation
where a failure could cause risk of injury or damage to property. The
software developed by NIST employees is not subject to copyright
protection within the United States.
"""

def vectors_header(name, tgid, tcid, generator):
    # The comment at the top of a file in spec/fips204/tests/vectors/ made
    # by GENERATOR from the test case TCID (in the group TGID) of the files
    # gen-val/json-files/NAME/prompt.json and expectedResults.json.
    source = ('The test case tcId %d (tgId %d) of gen-val/json-files/%s/'
              'prompt.json and expectedResults.json in the NIST ACVP-Server '
              'repository, https://github.com/usnistgov/ACVP-Server, at tag '
              '%s, selected and converted to HOL terms by %s.'
              % (tcid, tgid, name, TAG, generator))
    paras = (['SPDX-License-Identifier: NIST-Software', source] +
             NOTICE.strip().split('\n\n'))
    fill = lambda p: textwrap.fill(' '.join(p.split()), 75,
                                   initial_indent=' * ',
                                   subsequent_indent=' * ',
                                   break_on_hyphens=False,
                                   break_long_words=False)
    return '(*\n' + '\n *\n'.join(fill(p) for p in paras) + '\n *)\n\n'
