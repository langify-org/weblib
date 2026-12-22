import HttpLean

/-! HTTP representation metadata and number boundaries, RFC 9110 §8. -/
open Http

#guard ContentLength.read .strict ["000"] == some 0
#guard ContentLength.read .strict ["0042, 42"] == none
#guard ContentLength.read .repair ["0042, 42","42"] == some 42
#guard ContentLength.read .repair ["42, 43"] == none
#guard ContentLength.read .repair ["42",""] == none
#guard ContentLength.read (.recipient 1) ["42,, 042"] == some 42
#guard ContentLength.read (.recipient 100) ["42,,043"] == none
#guard ContentLength.read .repair ["18446744073709551616","0"] == none
#guard ContentLength.read .repair ["018446744073709551616"] == some (2^64)
#guard ContentLength.forwards .repair (some 8) ["8", "08"] (some "8")
#guard !ContentLength.forwards .repair (some 9) ["8", "08"] (some "8")
#guard ContentLength.Context.response ⟨"HEAD",200,some 99,0⟩ (some "099")
#guard !ContentLength.Context.response ⟨"HEAD",204,some 99,0⟩ (some "099")
#guard !ContentLength.Context.response ⟨"CONNECT",200,some 0,0⟩ (some "0")
#guard !ContentLength.Context.response ⟨"GET",304,none,0⟩ (some "0")

#guard Coding.declares ["gzip","deflate"] [⟨"Content-Encoding","Gzip, DEFLATE"⟩]
#guard !Coding.declares ["gzip","deflate"] [⟨"Content-Encoding","deflate, gzip"⟩]
#guard !Coding.conforms .deflate (.deflate false)
#guard Language.parse .sender "mi, en" == [["mi","en"]]
#guard Language.tag "zh-cmn-Hans-CN" && Language.tag "I-klingon"
#guard !Language.tag "en-*" && !Language.tag "en-x"
#guard Language.audience .sender [] == [.all]
#guard Language.audience .sender [⟨"Content-Language",""⟩] == [.named []]
#guard (ContentLocation.resolve "http://x/a/b" "../c").map Uri.Components.render == some "http://x/c"
#guard ContentLocation.resolve "http://x/a/b" "../c#part" == none
