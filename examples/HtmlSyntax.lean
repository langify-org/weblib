import HtmlLean

/-! Executable examples. The general proofs live in Spec/Html and Impl/HtmlLean.
All inputs are scalar strings. -/
open Html Html.Tokenizer HtmlLean

private def tag : Syntax.Start := {
  name := "IMG"
  fields := [{name := "src", assignment := .value "" "" .bare "a"}]
  slash := true
}

#guard !fitsElement tag false "img"
#guard fitsElement {tag with trailing := " "} false "img"
#guard !fitsElement {tag with name := "p", trailing := " "} false "p"
#guard !fitsElement {tag with name := "br", fields := [{name := "id"}, {name := "Id"}]} false "br"
#guard fitsElement {tag with name := "svg", fields := []} true "svg"
#guard fits .single "\"&amp;"
#guard !fits .double "\""
#guard !fits .double "&notit;"
#guard !fits .bare ""
#guard !fits .bare "two words"
#guard fits .double "&amp;&quot; &"
#guard !Syntax.omitStart "html" [⟨"lang", "ja"⟩] .boundary none
#guard !Syntax.omitStart "tbody" [] (.html "tr") (some "thead")
#guard Syntax.omitEnd "p" (.html "div") .autonomousCustom
#guard !Syntax.omitEnd "p" .boundary .autonomousCustom
#guard !Syntax.omitEnd "dt" .boundary (.html "dl")
#guard Syntax.omitEnd "dd" .boundary (.html "dl")

#guard tokenize tag.render == ⟨[.start "img" [⟨"src","a/"⟩] false, .eof], []⟩
#guard tokenize {tag with trailing := " "}.render == ⟨[.start "img" [⟨"src","a"⟩] true, .eof], []⟩
#guard tokenize "<A HREF='&notit;' a=&#x41; A=&#38;>" ==
  ⟨[.start "a" [⟨"href","&notit;"⟩, ⟨"a","A"⟩] false, .eof], [⟨28, "duplicate-attribute"⟩]⟩
#guard tokenize "<?data-test  alpha??><!--x-->" ==
  ⟨[.instruction "data-test" "alpha?", .comment "x", .eof], []⟩
#guard tokenize "<?x" == ⟨[.eof], [⟨3, "eof-in-processing-instruction"⟩]⟩
#guard tokenize "<![CDATA[<x>]]>" {foreignContent := true} ==
  ⟨[.char '<', .char 'x', .char '>', .eof], []⟩
#guard tokenize "\r\n&amp;\r" == ⟨[.char '\n', .char '&', .char '\n', .eof], []⟩
#guard tokenize "&amp;</TiTle>" {mode := .text .rcdata, lastStart := "title"} ==
  ⟨[.char '&', .stop "title", .eof], []⟩
#guard tokenize "&amp;</style>" {mode := .text .rawtext, lastStart := "style"} ==
  ⟨"&amp;".toList.map Token.char ++ [.stop "style", .eof], []⟩
#guard tokenize "<!--<script>x</script>--></script>" {mode := .text .script, lastStart := "script"} ==
  ⟨"<!--<script>x</script>-->".toList.map Token.char ++ [.stop "script", .eof], []⟩
#guard escape true "<\u00a0&\">" == "&lt;&nbsp;&amp;&quot;&gt;"
#guard tokenize ("<p title=\"" ++ escape true "x\">&<" ++ "\">") ==
  ⟨[.start "p" [⟨"title", "x\">&<"⟩] false, .eof], []⟩

open Html.Tree

#guard leading "<!doctype html><!--a--><html id=x><!--b--><head lang=ja>" ==
  {stage := .inHead, beforeRoot := [.doctype "html" "" "", .comment "a"],
   rootAttrs := [⟨"id", "x"⟩], beforeHead := [.comment "b"], headAttrs := [⟨"lang", "ja"⟩]}
#guard leading "<p>" == {stage := .inHead, mode := .quirks, errors := [.missingDoctype]}
#guard leading "<p>" {srcdoc := true} == {stage := .inHead}
#guard (enter {} {} [.start "title" [] false, .eof]).rest == [.start "title" [] false, .eof]
#guard (leading "<!doctype html><html id=a><html id=b lang=ja>").rootAttrs ==
  [⟨"id", "a"⟩, ⟨"lang", "ja"⟩]
#guard (leading "<!DOCTYPE html PUBLIC '-//w3c//dtd HTML 4.01 Transitional//EN' ''>").mode == .quirks
#guard (leading "<!DOCTYPE html PUBLIC '-//W3C//DTD HTML 4.01 Frameset//EN' 'd'>").mode == .limitedQuirks
#guard (leading "<!DOCTYPE html SYSTEM 'about:legacy-compat'>").errors == []
#guard (leading "<!DOCTYPE html SYSTEM ''>").errors == [.badDoctype]
#guard implied (.normal (some "p")) [.html "li", .html "p", .html "div"] == [.html "p", .html "div"]
#guard implied .thorough [.html "td", .html "tr", .foreign, .html "p"] == [.foreign, .html "p"]
