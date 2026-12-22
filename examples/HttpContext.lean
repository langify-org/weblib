import HttpLean

/-! RFC 9110 §§10, 12.4.2. A terminal hash suppresses inheritance.
Product comments retain their original spelling. -/
open Http

#guard Quality.parse "0." == [0]
#guard Quality.parse "0.1" == Quality.parse "0.100"
#guard Quality.parse "0.001" == [1]
#guard Quality.parse "1.001" == []
#guard Quality.parse "0.0000" == []
#guard Quality.weight " ; Q=1.00" == [1000]
#guard (TE.parse .sender "gzip;q=0.5").length == 2
#guard TE.read .sender "gzip;q=0.5" == [[.accepts ⟨"gzip",[]⟩ 500]]
#guard TE.read .sender "TRAILERS, X;A = \"v\"" == [[.trailers,.accepts ⟨"x",[("a","v")]⟩ 1000]]
#guard Http.From.valid "<@r:a@b>" && !Http.From.mailbox false "<@r:a@b>"
#guard !Http.From.valid "a..b@c"
#guard !Referer.clean "//@x"
#guard Software.parse "p/1 (a(b))" == [⟨⟨"p",some "1"⟩,[.comment ⟨"(a(b))",true⟩]⟩]
#guard (Location.resolve "https://h/a" (some "user") 301 "/x").map Uri.Components.render ==
  some "https://h/x#user"
#guard (Location.resolve "https://h/a" (some "user") 301 "/x#").map Uri.Components.render ==
  some "https://h/x#"

private def head : Expect.Head := ⟨⟨1,1⟩,true,[⟨"100-CoNTinue",none⟩],true,false,none⟩
#guard head.origin .send100 && !head.origin .waitForContent
#guard !head.proxy false (.forward true) && head.proxy true (.forward true)
