import Http.Recovery
import Http.Media
import Http.Authority
import Http.Trailers
import Http.Diagnostic
import Http.ContentLocation
import Http.Language
import Http.Routing
import Http.Upgrade
import Http.Expect
import Http.Identification
import Http.TransferCoding
import Http.References
import Http.Failure

/-!
# HTTP Semantics (RFC 9110, June 2022)

§§2.5, 3–7, 8.1–8.7, 9–10, 12.4.2 and 15 except §§15.3.7.1–3.
Start with `Http.Message`, `Http.TargetUri`, `Http.Sections`, `Http.Selects`,
`Http.ListOf` and `Http.ContentType`. `Http.Recovers` describes a recipient
and `Http.Sections.Producer` the generic sender constraints.
`Http.Method.Idempotent`, `Http.Status.Finishes` and `Http.Connection.Forwards`
describe an exchange independently of its wire framing.

Field texts carry one character per octet. Clocks, codecs, application
semantics, identity checks and the connection are external inputs.
-/
