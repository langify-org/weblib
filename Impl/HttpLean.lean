import Http
import HttpLean.Media
import HttpLean.Recovery

/-!
# HTTP Semantics reference operations (RFC 9110, June 2022)

§§5–5.6.6 and 8.3–8.3.3. See `Http.values_iff`, `Http.parseList_iff`,
`Http.recover_iff` and `Http.parseMedia_iff`. Grammar operations enumerate
complete readings, preserving alternatives. No transport, I/O, registration
database or content inspection engine is included.
-/
