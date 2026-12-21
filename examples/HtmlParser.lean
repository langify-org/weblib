import HtmlLean

/-! End-to-end checks. Brackets below show the *shape* of the projected
tree, omitting attributes. They do not serialize HTML. -/
open Html.Parser

private def shape : Dom → String
  | .element e cs =>
    let qualifier := match e.ns with
      | .html => ""
      | .svg => "svg "
      | .math => "math "
    qualifier ++ e.name ++ "[" ++ String.join (cs.map shape) ++ "]"
  | .template _ cs => "template{" ++ String.join (cs.map shape) ++ "}"
  | .text s => s
  | .misc _ => "!"

private def view (r : Result) : Option String :=
  r.dom.map fun ns => String.join (ns.map shape)

private def document (s : String) (cfg : Config := {}) := view (HtmlLean.parse s cfg)

private def fragment (name s : String) (ns := Namespace.html) :=
  document s {context := some {name, ns}}

-- Switch modes after a start tag, before tokenizing content. The same
-- literal '<b>' is text inside title/style/script and an element in body.
#guard document "<title><b>&amp;</title><style><b>&amp;</style><script><b>&amp;</script><b>x" ==
  some "html[head[title[<b>&]style[<b>&amp;]script[<b>&amp;]]body[b[x]]]"
#guard document "<textarea>\r\n&lt;b></textarea><p>y" ==
  some "html[head[]body[textarea[<b>]p[y]]]"
#guard fragment "title" "a</title>&amp;" == some "a</title>&"
#guard fragment "plaintext" "<b>&amp;" == some "<b>&amp;"
#guard document "<body><noscript><i>x</i></noscript>" ==
  some "html[head[]body[noscript[i[x]]]]"
#guard document "<body><noscript><i>x</i></noscript>" {scripting := true} ==
  some "html[head[]body[noscript[<i>x</i>]]]"
#guard fragment "svg" "<![CDATA[<b>]]><foreignObject><p>x" .svg ==
  some "<b>svg foreignObject[p[x]]"
#guard fragment "math" "<mi><b>x</b></mi><mspace/>" .math ==
  some "math mi[b[x]]math mspace[]"

-- Moving nodes, reconstructing formatting, and replaying EOF through
-- temporary modes make these sensitive to stack and retry ordering.
#guard fragment "div" "<form><input>" == some "form[input[]]"
#guard document "<form><input>" {context := some {name := "div"}, formAncestor := true} ==
  some "input[]"
#guard fragment "div" "<table>x<tr><td>y" == some "xtable[tbody[tr[td[y]]]]"
#guard fragment "div" "<b>1<i>2</b>3</i>" == some "b[1i[2]]i[3]"
#guard fragment "div" "<template><template><table>x" ==
  some "template{template{xtable[]}}"
#guard fragment "div" "<select><button><selectedcontent></button><option>x<option selected>y" ==
  some "select[button[selectedcontent[y]]option[x]option[y]]"

private def hostExample : Bool := Id.run do
  let cfg : Config := {scripting := true}
  let input := "<script>x</script><p>end"
  let .script i k := HtmlLean.resume (.start input cfg) | return false
  let .finished original := HtmlLean.resume k | return false
  let .finished injected := HtmlLean.resume (k.write "<b>before</b>") | return false
  return (Arena.elem k.machine.tree.arena i).is "script" &&
    String.ofList k.unread == "<p>end" &&
    view original == document input cfg &&
    view injected == some "html[head[script[x]]body[b[before]p[end]]]"

#guard hostExample

-- The link checker sees detached nodes, even if the visible tree is empty.
private def root : Arena := #[{data := .document}]
private def withChild := Arena.append root {parent := 0} (.text "a")
#guard Arena.checkLinks withChild
#guard Arena.checkLinks (Arena.detach withChild 1)
#guard !Arena.checkLinks (Arena.modify withChild 0 fun n => {n with children := #[]})
#guard !Arena.checkLinks (Arena.modify withChild 1 fun n => {n with parent := none})
#guard !Arena.checkLinks (Arena.modify root 0 fun n => {n with children := #[8]})
#guard !Arena.checkLinks (root.push {data := .fragment, parent := some 8})
