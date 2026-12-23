import HttpDecide.Advice
import HttpDecide.Agreement
import HttpDecide.Date
import HttpDecide.Entity
import HttpDecide.Limits
import HttpDecide.Merge
import HttpDecide.Proxy
import HttpDecide.Recovery

/-!
# HTTP Semantics — reference field operations
RFC 9110 (June 2022), §§5 and 8.3 with directly required common rules.

`Http.extract`, `Http.lookupAll`, `Http.index`, `Http.mergeList`,
`Http.coalesce`, `Http.Proxy.forward` and `Http.Limits.release` work on lines supplied by
the caller. `Http.Limits.Meter.refused_iff` justifies stopping early on overflow.
`Http.parseMediaType_iff` covers complete surface syntax.
`Http.ContentType.observe_iff` and `Http.ContentType.present_iff` cover
singleton diagnosis and a strict reading profile. `Http.ContentType.insert`
checks placement across both sections before sending.
`Http.ContentType.agree` diagnoses agreement without changing the section. `Http.Date.roundtrip`
and `Http.Multipart.read_written` connect senders to recipients.

The caller supplies framing, coding decoders, field and parameter
definitions, limits and time data. No network stack or complete MIME
implementation is assumed. Import `Http` alone for the theory.
-/
