import Http.Recovery
import Http.Media

/-!
# HTTP Semantics (RFC 9110, June 2022)

§§5–5.6.6 and 8.3–8.3.3. Start with `Http.Sections`, `Http.Selects`,
`Http.ListOf` and `Http.ContentType`. `Http.Recovers` describes a
recipient and `Http.Sections.Producer` the generic sender constraints.
Field texts carry one character per octet. Message framing belongs to
the transport version. No network I/O or resource bounds are assumed.
-/
