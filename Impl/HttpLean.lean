import Http
import HttpLean.Media
import HttpLean.Recovery
import HttpLean.Authority
import HttpLean.Trailers
import HttpLean.Diagnostic
import HttpLean.ContentLocation
import HttpLean.Language
import HttpLean.Routing
import HttpLean.Upgrade
import HttpLean.Expect
import HttpLean.Identification
import HttpLean.TransferCoding
import HttpLean.References
import HttpLean.Failure

/-!
# HTTP Semantics reference operations (RFC 9110, June 2022)

§§2.5, 3–7, 8.1–8.7, 9–10, 12.4.2 and 15 except §§15.3.7.1–3.
See `Http.values_iff`, `Http.parseList_iff`, `Http.recover_iff`,
`Http.parseMedia_iff`, `Http.targetUri_iff`, `Http.ContentLength.read_iff`,
`Http.Connection.forward_iff` and `Http.Status.finish_iff`. Grammar
operations enumerate complete readings. The caller supplies transport facts,
clock, codec operations, service identity checks and application policies.
-/
