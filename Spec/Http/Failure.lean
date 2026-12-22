import Http.Redirect
import Http.Diagnostic
import Http.Quality

/-!
# Error responses (RFC 9110, June 2022, §§15.5–15.6.6)

Facts supplied by the application, upstream peer and connection are
observations at the decision point. A supported explanation of a
response does not force a server to choose it. A cause carries the
evidence relevant to that particular failure.
-/
namespace Http.Status.Failure

inductive Format where
  | media | coding | inspected
  deriving Repr, DecidableEq

inductive Cause where
  | badRequest (clientFault processed : Bool)
  | unauthorized (valid applied : Bool)
  | forbidden (understood granted : Bool)
  | missing (found reveal : Bool)
  | disallowed (known : Bool) (method : String) (allowed : List String)
  | unacceptable (qualities : List Quality) (offersDefault : Bool)
  | proxyAuth (needsAuth : Bool)
  | timeout (complete : Bool) (elapsed limit : Nat)
  | conflict (current desired : Nat) (canApply : Bool)
  | gone (available likelyPermanent : Bool)
  | lengthRequired (declared : Option Nat) (requiresLength : Bool)
  | precondition (results : List Bool)
  | tooLarge (size limit : Nat)
  | tooLong (uri : String) (limit : Nat)
  | unsupported (source : Format) (supported : Bool)
  | unsatisfiable (satisfiable excessive : Bool)
  | expectation (metByInbound : List Bool)
  | misdirected (sender : Role) (configured context : Bool)
  | unprocessable (understood wellFormed processed : Bool)
  | upgrade (currentAccepted : Bool) (alternatives : List Protocol)
  | internal (unexpected fulfilled : Bool)
  | unimplemented (required available : List String)
  | badGateway (role : Role) (valid : Bool)
  | unavailable (overload maintenance : Bool)
  | upstreamTimeout (role : Role) (receivedInTime : Bool)
  | version (received : Version) (acceptedMajors : List Nat)
  deriving Repr, DecidableEq

/-- The numbers in the negotiation input here are the qualities of
available representations under the effective preferences, after
precedence and matching. Zero denotes an unacceptable representation. -/
def Explains : Cause → Nat → Prop
  | .badRequest fault done, n => n = 400 ∧ fault ∧ done = false
  | .unauthorized valid applied, n => n = 401 ∧ valid = false ∧ applied = false
  | .forbidden understood granted, n => n = 403 ∧ understood ∧ granted = false
  | .missing found reveal, n => n = 404 ∧ (found = false ∨ reveal = false)
  | .disallowed known m methods, n => n = 405 ∧ known ∧ m ∉ methods
  | .unacceptable qs offer, n => n = 406 ∧ (∀ q ∈ qs, q = 0) ∧ offer = false
  | .proxyAuth needed, n => n = 407 ∧ needed
  | .timeout complete elapsed limit, n => n = 408 ∧ complete = false ∧ limit ≤ elapsed
  | .conflict current desired canApply, n => n = 409 ∧ current ≠ desired ∧ canApply = false
  | .gone available permanent, n => n = 410 ∧ available = false ∧ permanent
  | .lengthRequired declared needed, n => n = 411 ∧ declared = none ∧ needed
  | .precondition results, n => n = 412 ∧ false ∈ results
  | .tooLarge size limit, n => n = 413 ∧ limit < size
  | .tooLong uri limit, n => n = 414 ∧ limit < uri.length
  | .unsupported _ supported, n => n = 415 ∧ supported = false
  | .unsatisfiable satisfiable excessive, n => n = 416 ∧ (satisfiable = false ∨ excessive)
  | .expectation chain, n => n = 417 ∧ false ∈ chain
  | .misdirected sender configured context, n =>
    n = 421 ∧ (sender = .origin ∨ sender = .gateway) ∧ (configured = false ∨ context = false)
  | .unprocessable known wellFormed processed, n =>
    n = 422 ∧ known ∧ wellFormed ∧ processed = false
  | .upgrade accepted alternatives, n => n = 426 ∧ accepted = false ∧ alternatives ≠ []
  | .internal unexpected fulfilled, n => n = 500 ∧ unexpected ∧ fulfilled = false
  | .unimplemented needed available, n => n = 501 ∧ ∃ f ∈ needed, f ∉ available
  | .badGateway role valid, n => n = 502 ∧ (role = .gateway ∨ role = .proxy) ∧ valid = false
  | .unavailable overload maintenance, n => n = 503 ∧ (overload ∨ maintenance)
  | .upstreamTimeout role timely, n =>
    n = 504 ∧ (role = .gateway ∨ role = .proxy) ∧ timely = false
  | .version v majors, n => n = 505 ∧ v.major ∉ majors

theorem Explains.no_proxy_421 (h : Explains (.misdirected r conf ctx) code) : r ≠ .proxy := by
  rcases h.2.1 with rfl|rfl <;> decide

theorem Explains.error (h : Explains cause n) :
    Classifies n .clientError ∨ Classifies n .serverError := by
  cases cause <;> simp only [Explains] at h <;> rw [h.1] <;> unfold Classifies <;> decide

inductive Duration where
  | temporary | permanent
  deriving Repr, DecidableEq

def Report (method : String) (explains : Bool) (duration : Option Duration) : Prop :=
  method ≠ "HEAD" → explains ∧ duration.isSome

def Display (included shown : Bool) : Prop := included → shown

/-- Fields passed to this check have been decoded into actual challenges.
The caller supplies applicability to this target or this proxy. -/
def Challenge (code : Nat) (applicable : α → Bool) (origin proxy : List α) : Prop :=
  (code = 401 → ∃ c ∈ origin, applicable c) ∧
  (code = 407 → ∃ c ∈ proxy, applicable c)

def Credentials (code : Nat) (field : String) (old : Option String) (next : String) : Prop :=
  ((code = 401 ∧ SameName field "authorization") ∨
   (code = 407 ∧ SameName field "proxy-authorization")) ∧ old ≠ some next

def ExplainChallenge (attempts : Nat) (same included shown : Bool) : Prop :=
  0 < attempts → same → included → shown

def ForbiddenRetry (automatic : Bool) (old next : Option String) : Prop :=
  automatic → next ≠ old

def Conceals (origin hide : Bool) (status : Nat) : Prop :=
  status = 403 ∨ (origin ∧ hide ∧ status = 404)

def AbsentAdvice (permanent : Option Bool) (code : Nat) : Prop :=
  (permanent = some true ∧ code = 410) ∨ (permanent ≠ some true ∧ code = 404)

def TimeoutRetry (outstanding usable : Bool) (old next : Nat) : Prop :=
  outstanding ∧ (usable = false → next ≠ old)

def Resolvable (method : String) (sources explained : List String) : Prop :=
  method ≠ "HEAD" → ∀ s ∈ sources, s ∈ explained

def LengthRetry (content : Octets) (field : Option String) : Prop :=
  ∃ raw, field = some raw ∧ ContentLength.Represents raw content.length

inductive Disposition where
  | keep | terminateRequest | closeConnection
  deriving Repr, DecidableEq

def MayStop (canTerminate : Bool) (d : Disposition) : Prop :=
  d = .keep ∨ (canTerminate ∧ d = .terminateRequest) ∨
    (canTerminate = false ∧ d = .closeConnection)

def TooLargeAdvice (temporary : Bool) (retry : Option RetryAfter) : Prop :=
  temporary → retry.isSome

/-- §12.5.3 also prohibits Accept-Encoding on unrelated 415s. -/
def FormatFields (source : Format) (acceptEncoding : Bool) : Prop :=
  source ≠ .coding → acceptEncoding = false

def FormatAdvice (source : Format) (acceptEncoding : Bool) : Prop :=
  source = .coding → acceptEncoding

/-- Optional Accept response, using media comparison keys. -/
def MayDescribeMedia (source : Format) (available advertised : List α) : Prop :=
  source = .media ∧ (∀ media, media ∈ advertised ↔ media ∈ available)

/-- The unsatisfied-range length after decoding Content-Range. -/
def RangeAdvice (unit : String) (selected : Representation) (sent : Option Nat) : Prop :=
  SameName unit "bytes" → sent = some selected.data.length

/-- Deliberately independent of method idempotence. A 421 is a received
rejection, unlike loss of the connection with no response. -/
def MisdirectedRetry (old next : Nat) : Prop := old ≠ next

def VersionAdvice (method : String) (why : Bool) (supported reported : List Protocol) : Prop :=
  method ≠ "HEAD" → why ∧ ∀ p ∈ supported, p ∈ reported

end Http.Status.Failure
