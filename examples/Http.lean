import HttpLean
import SseLean

/-! Boundary cases for RFC 9110 §§5 and 8.3. -/
open Http

private def headers : Fields := [⟨"A","x, y"⟩, ⟨"B","first"⟩, ⟨"a","Z"⟩]
private def lists := fun (n : String) => n == "a"

#guard values "a" headers == ["x, y","Z"]
#guard combine lists true " " "A" headers == some (.combined "x, y, Z")
#guard combine lists true "\r" "a" headers == none
#guard sameOrder headers [⟨"A","x, y"⟩, ⟨"a","Z"⟩, ⟨"b","first"⟩]
#guard !sameOrder headers headers.reverse
#guard !Sections.check lists ⟨headers, [⟨"B","last"⟩]⟩
#guard combine (fun _ => true) true " " "Set-Cookie"
  [⟨"Set-Cookie","a=1"⟩, ⟨"SET-COOKIE","b=2"⟩] == some (.separate ["a=1","b=2"])
#guard (Proxy.mk ["B"] (fun _ => false) (fun _ => false)).forward headers ==
  [⟨"A","x, y"⟩, ⟨"a","Z"⟩]

#guard !isToken "" && !isToken "a:b" && !isToken "aé"
#guard isFieldValue (octetText [65,9,128,255]) && !newFieldValue (octetText [128])
#guard !isFieldValue " x" && trim "\t  a\tb \t" == "a\tb"
#guard !isFieldValue "Ā" && recover ⟨true,true⟩ "Ā" == none
#guard recover ⟨true,false⟩ "a\r\n\x00b" == some "a   b"
#guard recover ⟨false,true⟩ "\x00" == none
#guard recover ⟨true,true⟩ "\x01" == some "\x01"

#guard Space.normalize .bad "\t " == some "" && !(Space.generate .bad " ")
#guard Space.generate .required "\t" && !(Space.preferred .required true true "\t")
#guard unquote "\"a\\\"\\\\,\\b\"" == ["a\"\\,b"]
#guard parseComment true "(a(\\))b)" == [true]
#guard parseComment true "(\\a)" == [false]
#guard parseComment false "(a)" == [] && parseComment true "(()" == []

private def two : Bounds := ⟨2,some 2⟩
#guard parseList .sender two Grammar.token "a,b" == [["a","b"]]
#guard (parseList .sender two Grammar.token "a,b,").isEmpty
#guard (parseList (.recipient 1) two Grammar.token ",a,,b").isEmpty
#guard parseList (.recipient 2) two Grammar.token ",a,,b" == [["a","b"]]
#guard (parseList (.recipient 20) ⟨1,none⟩ Grammar.token ", ,").isEmpty
#guard (parseList .sender two Grammar.value "\"a,b\",c").map (·.map ParameterValue.text) ==
  [["a,b","c"]]

private def agrees (s t : String) := (parseMedia s).any fun a =>
  (parseMedia t).any (MediaType.equivalent {} a)

#guard agrees "Text/HTML;Charset=\"utf-8\"" "text/html;charset=UTF-8"
#guard agrees "a/b;k=\"t\";s=b" "A/B;S=b;K=t" && !agrees "a/b;k=T" "a/b;k=t"
#guard (parseMedia "a/b;k =t").isEmpty && (parseMedia "a/b;k= t").isEmpty
-- Node MIMEType projects the first value. The RFC grammar allows both.
#guard (parseMedia "a/b;x=1;X=2").map (·.parameters.length) == [2]
#guard !agrees "a/b;x=1;X=2" "a/b;x=1"
#guard (parseMedia "Text/Event-Stream; charset=utf-8").any (Sse.mediaType ·.essence)
#guard contentTypes [⟨"Content-Type","a/b"⟩, ⟨"content-type","c/d"⟩] == []
#guard chooseType false [] == [.octetStream] && chooseType true [] == [.examine]
#guard (parseMedia "multipart/mixed;boundary=x").any fun m =>
  multipart m "x" ["\r\n"] && !multipart m "x" ["\n"]

example (h : Recovers p raw value) (c : Char) (mem : c ∈ value.toList) :
    dangerous c = false := h.safe mem

example (h : Selects name fs xs) (k : Selects name gs ys) :
    values name (fs ++ gs) = xs ++ ys := values_iff.mpr (h.append k)
