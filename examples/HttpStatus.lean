import HttpLean

/-! RFC 9110 §15. Syntax, fallback, method changes and retry. -/
open Http

#guard Status.parse "099" == [99] && !Status.valid 99
#guard Status.interpret (fun _ => false) (471,some "ok") == some 400
#guard Status.interpret (fun _ => true) (600,none) == none
#guard Status.recovery 600 503
#guard Status.finish [103,100,200] == some 200
#guard Status.finish [200,204] == none
#guard !Status.body "GET" 204 none [⟨"X","1"⟩]
#guard Status.body "GET" 205 (some []) []
#guard !Status.endsAtHeaders 205
#guard Status.designation 305 == some .deprecated && Status.designation 306 == some .reserved
#guard Status.heuristic 308 && !Status.heuristic 307
#guard !Status.mayEstimate 301 false false false
#guard Redirect.method 301 "POST" "GET" && !Redirect.method 308 "POST" "GET"
#guard Redirect.method 303 "PATCH" "HEAD" && !Redirect.method 307 "POST" "GET"
#guard !Status.Failure.challenge 401 (· == 1) [] [1]
#guard Status.Failure.challenge 407 (· == 1) [] [1]
#guard Status.Failure.explain (.misdirected .proxy false false) == none
#guard Status.Failure.explain (.misdirected .gateway true false) == some 421
#guard Status.Failure.explain (.version ⟨1,9⟩ [1]) == none
#guard Status.Failure.lengthRetry [0,0] (some "002")
#guard !Status.Failure.formatFields .media true
