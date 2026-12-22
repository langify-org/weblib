import Http.Failure
import HttpLean.Redirect
import HttpLean.Diagnostic

/-! RFC 9110 §§15.5–15.6.6. Validate a supplied cause, check the
challenge, retry and diagnostic obligations independently. -/
namespace Http.Status.Failure

def explain : Cause → Option Nat
  | .badRequest fault done => checked (fault && !done) 400
  | .unauthorized valid applied => checked (!(valid || applied)) 401
  | .forbidden understood granted => checked (understood && !granted) 403
  | .missing found reveal => checked (!(found && reveal)) 404
  | .disallowed known m methods => checked (known && !methods.contains m) 405
  | .unacceptable qs offer => checked (qs.all (· == 0) && !offer) 406
  | .proxyAuth needed => checked needed 407
  | .timeout complete elapsed limit => checked (!complete && limit ≤ elapsed) 408
  | .conflict current desired canApply => checked (current != desired && !canApply) 409
  | .gone available permanent => checked (!available && permanent) 410
  | .lengthRequired declared needed => checked (declared.isNone && needed) 411
  | .precondition results => checked (results.contains false) 412
  | .tooLarge size limit => checked (limit < size) 413
  | .tooLong uri limit => checked (limit < uri.length) 414
  | .unsupported _ supported => checked (!supported) 415
  | .unsatisfiable satisfiable excessive => checked (!satisfiable || excessive) 416
  | .expectation chain => checked (chain.contains false) 417
  | .misdirected sender configured context =>
    checked ([Role.origin,.gateway].contains sender && !(configured && context)) 421
  | .unprocessable known wellFormed processed => checked (known && wellFormed && !processed) 422
  | .upgrade accepted alternatives => checked (!accepted && !alternatives.isEmpty) 426
  | .internal unexpected fulfilled => checked (unexpected && !fulfilled) 500
  | .unimplemented needed available => checked (needed.any (!available.contains ·)) 501
  | .badGateway role valid => checked ([Role.gateway,.proxy].contains role && !valid) 502
  | .unavailable overload maintenance => checked (overload || maintenance) 503
  | .upstreamTimeout role timely => checked ([Role.gateway,.proxy].contains role && !timely) 504
  | .version v majors => checked (!majors.contains v.major) 505

theorem explain_iff : explain c = some n ↔ Explains c n := by
  cases c <;> simp [explain, checked_iff, Explains] <;> grind

theorem Explains.unique (h : Explains c i) (k : Explains c j) : i = j :=
  Option.some.inj ((explain_iff.mpr h).symm.trans (explain_iff.mpr k))

def report (m : String) (explains : Bool) (d : Option Duration) :=
  m == "HEAD" || (explains && d.isSome)

theorem report_iff : report m e d ↔ Report m e d := by
  simp [report, Report]
  grind

def display (included shown : Bool) := !included || shown

theorem display_iff : display i s ↔ Display i s := by cases i <;> simp [display, Display]

def challenge (n : Nat) (applies : α → Bool) (origin proxy : List α) :=
  (n != 401 || origin.any applies) && (n != 407 || proxy.any applies)

theorem challenge_iff : challenge n a o p ↔ Challenge n a o p := by
  simp [challenge, Challenge]
  grind

def credentials (code : Nat) (field : String) (old : Option String) (next : String) :=
  ((code == 401 && sameName field "authorization") ||
   (code == 407 && sameName field "proxy-authorization")) && old != some next

theorem credentials_iff : credentials n f x y ↔ Credentials n f x y := by
  simp [credentials, Credentials, sameName_iff]

def explainChallenge (attempts : Nat) (same included shown : Bool) :=
  attempts == 0 || !same || !included || shown

theorem explainChallenge_iff : explainChallenge n s i d ↔ ExplainChallenge n s i d := by
  simp [explainChallenge, ExplainChallenge]
  grind

def forbiddenRetry (automatic : Bool) (old next : Option String) :=
  !automatic || next != old

theorem forbiddenRetry_iff : forbiddenRetry a o n ↔ ForbiddenRetry a o n := by
  cases a <;> simp [forbiddenRetry, ForbiddenRetry]

def conceals (origin hide : Bool) (code : Nat) :=
  code == 403 || (origin && hide && code == 404)

theorem conceals_iff : conceals o h n ↔ Conceals o h n := by
  simp [conceals, Conceals, and_assoc]

def absentAdvice (permanent : Option Bool) :=
  if permanent == some true then 410 else 404

theorem absentAdvice_iff : absentAdvice p = n ↔ AbsentAdvice p n := by
  simp [absentAdvice, AbsentAdvice]
  grind

def timeoutRetry (outstanding usable : Bool) (old next : Nat) :=
  outstanding && (usable || next != old)

theorem timeoutRetry_iff : timeoutRetry p u o n ↔ TimeoutRetry p u o n := by
  cases u <;> simp [timeoutRetry, TimeoutRetry]

def resolvable (m : String) (causes explained : List String) :=
  m == "HEAD" || causes.all explained.contains

theorem resolvable_iff : resolvable m c e ↔ Resolvable m c e := by
  simp [resolvable, Resolvable]
  grind

def lengthRetry (content : Octets) (field : Option String) :=
  field.bind ContentLength.parse == some content.length

theorem lengthRetry_iff : lengthRetry c f ↔ LengthRetry c f := by
  simp [lengthRetry, LengthRetry, Option.bind_eq_some_iff, ContentLength.parse_iff]

def mayStop (canTerminate : Bool) : Disposition → Bool
  | .keep => true
  | .terminateRequest => canTerminate
  | .closeConnection => !canTerminate

theorem mayStop_iff : mayStop c d ↔ MayStop c d := by cases d <;> simp [mayStop, MayStop]

def tooLargeAdvice (temporary : Bool) (retry : Option RetryAfter) :=
  !temporary || retry.isSome

theorem tooLargeAdvice_iff : tooLargeAdvice t r ↔ TooLargeAdvice t r := by
  cases t <;> simp [tooLargeAdvice, TooLargeAdvice]

def formatFields (source : Format) (acceptEncoding : Bool) :=
  !acceptEncoding || source == .coding

theorem formatFields_iff : formatFields s a ↔ FormatFields s a := by
  cases s <;> simp [formatFields, FormatFields]

def formatAdvice (source : Format) (acceptEncoding : Bool) :=
  source != .coding || acceptEncoding

theorem formatAdvice_iff : formatAdvice s a ↔ FormatAdvice s a := by
  cases s <;> simp [formatAdvice, FormatAdvice]

def mayDescribeMedia [DecidableEq α] (source : Format) (available advertised : List α) :=
  source == .media && advertised.all available.contains && available.all advertised.contains

theorem mayDescribeMedia_iff [DecidableEq α] (a b : List α) :
    mayDescribeMedia s a b ↔ MayDescribeMedia s a b := by
  simp [mayDescribeMedia, MayDescribeMedia]
  grind

def rangeAdvice (unit : String) (selected : Representation) (sent : Option Nat) :=
  !sameName unit "bytes" || sent == some selected.data.length

theorem rangeAdvice_iff : rangeAdvice u s n ↔ RangeAdvice u s n := by
  simp [rangeAdvice, RangeAdvice, ← sameName_iff]
  grind

def misdirectedRetry (old next : Nat) := old != next

theorem misdirectedRetry_iff : misdirectedRetry o n ↔ MisdirectedRetry o n := bne_iff_ne

def versionAdvice (method : String) (why : Bool) (supported reported : List Protocol) :=
  method == "HEAD" || (why && supported.all reported.contains)

theorem versionAdvice_iff : versionAdvice m w s r ↔ VersionAdvice m w s r := by
  simp [versionAdvice, VersionAdvice]
  grind

end Http.Status.Failure
