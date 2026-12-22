import HttpLean

/-! Boundaries for RFC 9110 §§5.6.7 and 6–7. -/
open Http

private def leaps : Timestamp.LeapDays := fun y m d => (y,m,d) == (2016,12,31)
private def now : Timestamp := ⟨2044,11,6,8,49,37⟩
private def old : Timestamp := ⟨1994,11,6,8,49,37⟩

#guard formatDate leaps old == some "Sun, 06 Nov 1994 08:49:37 GMT"
#guard readDate leaps now "Sun Nov  6 08:49:37 1994" == [old]
#guard !(dateProducer leaps "Sun Nov  6 08:49:37 1994" old)
#guard readDate leaps now "Saturday, 06-Nov-94 08:49:37 GMT" == [{old with year := 2094}]
#guard readDate leaps now "Sunday, 06-Nov-94 08:49:38 GMT" == [{old with second := 38}]
#guard readDate leaps now "Sun, 06 Nov 1994 08:49:37 gmt" == []
#guard readDate leaps now "Mon, 06 Nov 1994 08:49:37 GMT" == []
#guard readDate leaps now "Sat, 31 Dec 2016 23:59:60 GMT" == [⟨2016,12,31,23,59,60⟩]
#guard retryAfter leaps now "0018446744073709551616" == [.delay 18446744073709551616]
#guard receiveDate (some now) true .absent == [⟨some now,.present now⟩]
#guard Http.Version.select [⟨2,0⟩,⟨1,0⟩,⟨1,1⟩] (some 1) == some ⟨1,1⟩
#guard Http.Version.fallback [⟨1,1⟩,⟨2,0⟩] ⟨1,9⟩ ⟨1,1⟩
#guard !(Http.Version.workaround [⟨1,1⟩,⟨1,0⟩] none ⟨0,true,false⟩ ⟨1,0⟩)

#guard responseContent "GET" 200 (some []) && !responseContent "GET" 200 none
#guard responseContent "HEAD" 200 none && !responseContent "HEAD" 200 (some [])
#guard !responseContent "GET" 205 (some [1])
#guard payload "CONNECT" 204 == .tunnel && payload "CONNECT" 403 == .stream
#guard !Framing.complete 11 true true .implicitClose
#guard !Framing.complete 10 true false (.length 11)
#guard !acceptsTrailers true true [true,false]
#guard advertises [⟨"Trailer","X-sig, x-a"⟩] ["X-Sig"]
#guard !advertises [⟨"Trailer","X-sig"⟩] ["X-Sig","x-a"]
