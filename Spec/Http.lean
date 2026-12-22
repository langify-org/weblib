import Http.Accounting
import Http.Agreement
import Http.Charset
import Http.Coalesce
import Http.DateWitnesses
import Http.Extraction
import Http.FieldExamples
import Http.MediaSyntax
import Http.MediaWitnesses
import Http.Entity
import Http.Position
import Http.Send
import Http.Proxy

/-!
# HTTP Semantics — field sections and representation type
RFC 9110 (June 2022), §§5, 8.3 and the rules needed for those sections.

* `Http.Fields` keeps the two ordered sections. `Http.Selects` gives
  the occurrences of a name and `Http.SameFields` compares all such
  observations. `Http.Reorders` characterizes that equivalence locally.
* `Http.Sanitizes`, `Http.Extracts`, `Http.Proxy.Relays` and
  `Http.Limits.Releases` constrain actual inputs and outputs.
* `Http.ListRule.Sends` and `Http.ListRule.Receives` separate counting
  members from tolerating empty slots. `Http.ListMerge.preserves`
  relates a permitted combination to its ordered interpretation.
* `Http.MediaType.Reads` preserves syntax. `Http.Media.Represents` keeps
  ordered data. `Http.Media.Equivalent` uses a parameter profile.
  `Http.ContentType.Presents` relates a declaration, an associated
  representation and the bytes delivered after content decoding.
  `Http.ContentType.Agreement` considers possible whole-line repairs.
* `Http.Multipart.Reads` describes the outer envelope of those bytes.
  `Http.Multipart.Separates` splits each part into physical header lines
  and an optional binary payload. `Http.Multipart.Headers` retains
  the continuations of each MIME field. `Http.Multipart.Writes.delivers`
  proves delivery across all three layers.
  `Http.Date.Sends.receive` covers all clocks and initial centuries.

Start at octets supplied by a version-specific decoder. No HTTP framing,
MIME part header interpretation, IANA registry, content coding algorithm
or trusted clock is built in. Recovery and advice are separate from
syntax. The theorems concern this formal reading of the sources.
-/
