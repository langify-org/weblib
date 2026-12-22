# Third-party notices

Weblib's [Apache License 2.0](LICENSE) covers its original contributions. The following
notices apply to the identified source material. Keep applicable notices with excerpts
and redistributions. Links to standards identify the editions used by Weblib.

## RFC 3339 and RFC 3629

[FullDate](Spec/FullDate.lean) selects the date rules from [RFC 3339 §5.6](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6).
[Utf8](Spec/Utf8/Grammar.lean) regroups the byte ranges in [RFC 3629 §4](https://www.rfc-editor.org/rfc/rfc3629.html#section-4).
The following permission applies to each document under its respective copyright.

RFC 3339 — Copyright (C) The Internet Society (2002).  All Rights Reserved.

RFC 3629 — Copyright (C) The Internet Society (2003).  All Rights Reserved.

This document and translations of it may be copied and furnished to others, and
derivative works that comment on or otherwise explain it or assist in its
implementation may be prepared, copied, published and distributed, in whole or in
part, without restriction of any kind, provided that the above copyright notice and
this paragraph are included on all such copies and derivative works. However, this
document itself may not be modified in any way, such as by removing the copyright
notice or references to the Internet Society or other Internet organizations, except
as needed for the purpose of developing Internet standards in which case the
procedures for copyrights defined in the Internet Standards process must be followed,
or as required to translate it into languages other than English.

## RFC 3986

[Source](https://www.rfc-editor.org/rfc/rfc3986.html) · [Grammar](Spec/Uri/Grammar.lean) · [RFC 3667 §5.6](https://www.rfc-editor.org/rfc/rfc3667.html#section-5.6)

Weblib adapts the grammar in Appendix A using numeric terminals. The [resolution examples](examples/Uri.lean) regroup the cases from §5.4.

Copyright (C) The Internet Society 2005.  This version of this ABNF grammar is part of
RFC 3986; see the RFC itself for full legal notices.

## RFC 4122

[Source](https://www.rfc-editor.org/rfc/rfc4122.html) · [Grammar](Spec/Uuid.lean) · [RFC 3978 §5.6](https://www.rfc-editor.org/rfc/rfc3978.html#section-5.6)

Weblib expresses the layout in §3 with repeated hexadecimal octets. It does not include the implementation in Appendix A.

Copyright (C) The Internet Society 2005.  This version of this ABNF grammar is part of
RFC 4122; see the RFC itself for full legal notices.

## RFC 5234

[Source](https://www.rfc-editor.org/rfc/rfc5234.html) · [Source grammar](Spec/Abnf/Source/Syntax.lean) · [RFC 3978 §5.6](https://www.rfc-editor.org/rfc/rfc3978.html#section-5.6) as updated by [RFC 4748 §2.8](https://www.rfc-editor.org/rfc/rfc4748.html#section-2.8)

Weblib models the productions in §4 with typed semantic actions. It adapts Appendix B.1
as a [table](Spec/Abnf/Source/Core.lean) and checks it against a compact
[transcription](examples/Abnf.lean). The case modes added by
[RFC 7405](https://www.rfc-editor.org/rfc/rfc7405.html) are independently implemented.

Copyright (C) The IETF Trust 2008.  This version of this ABNF grammar is part of RFC
5234; see the RFC itself for full legal notices.

## RFC 5322

[Internet Message Format](https://www.rfc-editor.org/rfc/rfc5322.html) supplies the
calendar requirements of HTTP-date and the mailbox production referenced by From.
The Lean definitions use HTTP field octets. No mail corpus is redistributed.
See [RFC 3978 §5.6](https://www.rfc-editor.org/rfc/rfc3978.html#section-5.6)
as updated by [RFC 4748 §2.8](https://www.rfc-editor.org/rfc/rfc4748.html#section-2.8).

Copyright (C) The IETF Trust 2008.  This version of this ABNF grammar is part of RFC
5322; see the RFC itself for full legal notices.

## RFC 5646

[Tags for Identifying Languages §2.1](https://www.rfc-editor.org/rfc/rfc5646.html#section-2.1)
supplies the language of [Content-Language](Spec/Http/Language.lean). The
[publication record](https://datatracker.ietf.org/doc/rfc5646/history/) places
this edition under [IETF Trust Legal Provisions 2.0 §4.c](https://trustee.ietf.org/wp-content/uploads/IETF-TLP-2.pdf).
The RFC carries the pre-5378 notice. The recognizer independently expresses
the constraints on sequences of subtags. No source excerpt or registry is bundled.

Copyright (c) 2009 IETF Trust and the persons identified as authors of the code. All
rights reserved.

Redistribution and use in source and binary forms, with or without modification,
are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this
   list of conditions and the following disclaimer.
2. Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.
3. Neither the name of Internet Society, IETF or IETF Trust, nor the names of specific contributors
   may be used to endorse or promote products derived from this software
   without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE LIABLE FOR
ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
(INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES,
LOSS OF USE, DATA, OR PROFITS, OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON
ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

## RFC 6901

[JSON Pointer](Spec/JsonPointer/Grammar.lean) combines the pointer and index rules from
[RFC 6901 §§3–4](https://www.rfc-editor.org/rfc/rfc6901.html#section-3) with comments and spacing adjusted.
The [English](docs/standards/abnf.md) and [Japanese](docs/standards/abnf.ja.md) guides also use the index rule.
[IETF Trust Legal Provisions 4.0](https://trustee.ietf.org/wp-content/uploads/IETF-TLP-4.pdf)
applied at publication. The source carries the §6.d notification using the name from that edition.
The license in §4.c contains three conditions. The IETF Trust later [clarified the name](https://trustee.ietf.org/documents/trust-legal-provisions/tlp-5/).

Copyright (c) 2013 IETF Trust and the persons identified as authors of the code. All
rights reserved.

Redistribution and use in source and binary forms, with or without modification, is
permitted pursuant to, and subject to the license terms contained in, the Simplified
BSD License set forth in Section 4.c of the IETF Trust’s Legal Provisions Relating to
IETF Documents (http://trustee.ietf.org/license-info).

## RFC 9110

[HTTP Semantics](https://www.rfc-editor.org/rfc/rfc9110.html) was published in June 2022.
The [HTTP specification](Spec/Http/) expresses the field, message and representation productions
as typed Lean grammar rules, with independent definitions, proofs and tests.
No RFC text fixture is distributed. The RFC carries the pre-5378 notice.
For [Code Components](https://trustee.ietf.org/documents/trust-legal-provisions/code-components-list-3/)
including ABNF, see [IETF Trust Legal Provisions 5.0](https://trustee.ietf.org/documents/trust-legal-provisions/tlp-5/),
§§4 and 6.d.

Copyright (c) 2022 IETF Trust and the persons identified as authors of the code. All
rights reserved.

Redistribution and use in source and binary forms, with or without modification, is
permitted pursuant to, and subject to the license terms contained in, the Revised
BSD License set forth in Section 4.c of the IETF Trust’s Legal Provisions Relating to
IETF Documents (https://trustee.ietf.org/license-info).

## JSON-RPC

[JSON-RPC 2.0](https://www.jsonrpc.org/specification) supplies the protocol rules modeled
in [JsonRpc](Spec/JsonRpc.lean). The original document carries the following notice.

Copyright (C) 2007-2010 by the JSON-RPC Working Group

This document and translations of it may be used to implement JSON-RPC, it may be
copied and furnished to others, and derivative works that comment on or otherwise
explain it or assist in its implementation may be prepared, copied, published and
distributed, in whole or in part, without restriction of any kind, provided that the
above copyright notice and this paragraph are included on all such copies and
derivative works. However, this document itself may not bemodified in any way.

The limited permissions granted above are perpetual and will not be revoked.

This document and the information contained herein is provided "AS IS" and ALL
WARRANTIES, EXPRESS OR IMPLIED are DISCLAIMED, INCLUDING BUT NOT LIMITED TO ANY
WARRANTY THAT THE USE OF THE INFORMATION HEREIN WILL NOT INFRINGE ANY RIGHTS OR ANY
IMPLIED WARRANTIES OF MERCHANTABILITY OR FITNESS FOR A PARTICULAR PURPOSE.

## WHATWG HTML and Encoding

Copyright © WHATWG (Apple, Google, Mozilla, Microsoft).

[HTML §§9.2.5–9.2.6](https://html.spec.whatwg.org/commit-snapshots/dfb63a41172a0a91253f9165cf6db69cd6a396ca/#parsing-an-event-stream) · [Encoding §8.1.1](https://encoding.spec.whatwg.org/commit-snapshots/12e5ae955f719d0cbb597547af9e1c68b28db923/#utf-8-decoder) · [Publication terms](https://whatwg.org/ipr-policy#71-copyright-license-for-whatwg-publications)

The [ABNF fixture](Interop/Sse/stream.abnf) reproduces HTML §9.2.5 with LF line endings.
The [Lean grammar](Spec/Sse/Grammar.lean) and [Python comparison](Interop/Sse/wire.py)
factor the character classes and line productions differently from the source.
Weblib models decoding, line processing and event dispatch as relations and programs.
The publications use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Portions incorporated into source code use the [BSD 3-Clause License](https://opensource.org/license/bsd-3-clause).

Redistribution and use in source and binary forms, with or without modification,
are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this
   list of conditions and the following disclaimer.
2. Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.
3. Neither the name of the copyright holder nor the names of its contributors
   may be used to endorse or promote products derived from this software
   without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR
ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
(INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES,
LOSS OF USE, DATA, OR PROFITS, OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON
ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

## External test data

The [SSE comparison](Interop/Sse/) uses the [eventsource-parser 4.1.3](https://www.npmjs.com/package/eventsource-parser/v/4.1.3)
distribution (MIT, © 2026 Espen Hovlandsdal). Nix unpacks its LICENSE with the
JavaScript modules for tests only.

The [URI adapter](Interop/Uri/peer.cpp) links against [uriparser 1.0.3](https://github.com/uriparser/uriparser/blob/uriparser-1.0.3/COPYING.BSD-3-Clause)
(BSD-3-Clause, 2007 Weijia Song and Sebastian Pipping) and uses [nlohmann/json](https://github.com/nlohmann/json/blob/v3.12.0/LICENSE.MIT)
(MIT, Niels Lohmann). Both are test-only dependencies supplied by Nix.

The [HTTP](Interop/Http/) suites use Node.js 24.22.3 from the locked Nixpkgs input for its
HTTP, Fetch Headers and Response, MIMEType, URL, net.isIP, zlib and UTC Date APIs. See the [Node.js license and included
components](https://github.com/nodejs/node/blob/v24.22.3/LICENSE) (MIT, Node.js
contributors, with separate terms for bundled components). The runtime remains
a test tool outside the library. The same Nixpkgs lock supplies Python and its
[ipaddress](https://docs.python.org/3/library/ipaddress.html) module for checking packed
addresses, [HTTPStatus](https://docs.python.org/3/library/http.html#http.HTTPStatus) for
class membership and [urllib.request](https://docs.python.org/3/library/urllib.request.html)
for redirect decisions on synthetic requests ([Python Software Foundation License](https://docs.python.org/3/license.html)).

The [ABNF](Interop/Abnf/), [URI](Interop/Uri/), [HTTP](Interop/Http/) and [SSE](Interop/Sse/) comparisons run the unmodified
[abnf 2.5.1](https://pypi.org/project/abnf/2.5.1/) wheel using its Python backend.
Copyright 2020 Charles Yeomans. The wheel contains its MIT license in
`abnf-2.5.1.dist-info/licenses/LICENSE.txt`. It is a test dependency only.

Weblib fetches these corpora for comparison. The test files remain under their original
terms. The checkout contains the pins and Weblib's own runners and case selections.

- [JSONTestSuite](https://github.com/nst/JSONTestSuite/blob/1ef36fa01286573e846ac449e8683f8833c5b26a/LICENSE) (MIT, Nicolas Seriot). [Nix](Interop/JsonText/peer.nix) extracts the parsing cases with their license.
- [JSON Schema Test Suite](https://github.com/json-schema-org/JSON-Schema-Test-Suite/blob/b529d5fbf5e200f4723c3a7f895ca1e8aeb07572/LICENSE) (MIT, Julian Berman). The [archive](Interop/JsonSchema/upstream.json) contains its license.
