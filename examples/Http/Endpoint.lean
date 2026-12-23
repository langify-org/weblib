import HttpDecide.Proxy
import HttpDecide.Limits
import HttpDecide.Advice
import Std.Http.Data.Headers

/-!
# An endpoint which checks before forwarding
RFC 9110 §§5.1–5.6. The input is a sequence of delimited name/value
spans. These checks neither locate the spans nor implement a transport.
-/

namespace Endpoint
open Http

private def f (k v : String) : Field := ⟨bytes k, bytes v⟩

-- String constructors can be convenient *after* checking a message.
-- They cannot witness the exact spelling or the presence of edge CR/LF.
#guard (Std.Http.Header.Name.ofString? " x-tESt ").map (·.value) == some "x-test"
#guard (Std.Http.Header.Value.ofString? "\ra\n").map (·.value) == some "a"
#guard !isToken (bytes " x-tESt ")
#guard (process .reject (bytes "\ra\n")).isNone
#guard process .replace [9, 255, 0, 10, 13, 128, 32] == some [255, 32, 32, 32, 128]
#guard (process .replace [65, 11, 66]).isNone
#guard processLocal .reject (· == [65, 11, 66]) [65, 11, 66] == some [65, 11, 66]

private def incoming : Fields :=
  ⟨[f "X" " one\t", f "X-Hop" "abc", f "x" "", f "Connection" ",X-Hop", f "Connection" "Y,"],
    [f "y" "late", f "Z" "keep"]⟩

-- Two vacancies. Neither section can pass the nominated fields along.
#guard (Proxy.forward .reject 1 (fun _ => .pass) incoming).isNone
#guard Proxy.forward .reject 2 (fun _ => .pass) incoming ==
  some ⟨[f "X" "one", f "x" ""], [f "Z" "keep"]⟩
#guard (Proxy.forward .reject 2 (fun _ => .rewrite (fun _ => some [0])) incoming).isNone

private def limit : Limits := {value := fun _ => some 3}
private def refuse : Limits.ClientError := ⟨431, by decide⟩

-- Each value fits, yet the combined value occupies four octets.
#guard (limit.release refuse [.line (f "X" "a")]).isNone
#guard limit.release refuse [.line (f "X" "a"), .line (f "x" "b"), .finish] == some (.respond 431)
#guard limit.release refuse [.line (f "X" "a"), .finish] == some (.proceed [f "X" "a"])

-- Keep counters across chunks. An empty occurrence counts as a prior
-- value when charging comma-SP. Set-Cookie has no such joint cost.
#guard ((limit.meter.push (f "X" "")).bind
  (·.feed [f "Y" "1", f "x" "ab"])).isNone
#guard (limit.meter.feed [f "X" "", f "x" "a"]).isSome
#guard (limit.meter.feed [f "Set-Cookie" "x=1", f "set-cookie" "y=2"]).isSome
#guard (limit.meter.feed [f "Set-Cookie" "x=1", f "SET-Cookie" "y=22"]).isNone
#guard (({total := some 3} : Limits).meter.feed [f "X" "1", f "Y" "2"]).isNone

-- A non-monotone measure, for example free space in a partly filled
-- fixed-size block, cannot be used for irrevocable early refusal.
private def slack : Limits := {
  total := some 0
  measure.total := fun fs => (4 - Measure.octets.total fs % 4) % 4
}
#guard !slack.fits [f "X" "1"] && slack.fits [f "X" "1", f "Y" "2"]

-- A client's framing observation can veto a loss even when its
-- application-specific observation would permit it.
private def clientLimits : Limits := {line := fun _ => some 4}
private def edit (line : Field) :=
  clientLimits.client (values (bytes "content-length")) (values (bytes "content-type"))
    [] line [] none

#guard edit (f "Trace" "12345") == some []
#guard (edit (f "Content-Length" "12345")).isNone
#guard (edit (f "Content-Type" "text/plain")).isNone

-- Syntax, sender validity and sender advice are separate checks.
#guard Space.bad.check [9, 32] && !Space.bad.canSend [9, 32]
#guard Space.required.canSend [9] && !Space.preferred .readable .required [9]
#guard Comment.preferred (bytes "((a)\\)b)")
#guard (Comment.parse (bytes "(\\a)")).isSome && !Comment.preferred (bytes "(\\a)")
#guard (Comment.parse (bytes "((x)")).isNone
#guard unquote (bytes "\"\\a\"") == some [97] && !Quoted.preferred (bytes "\"\\a\"")

end Endpoint
