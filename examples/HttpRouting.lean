import HttpLean

/-! RFC 9110 §§7.6–8. Options cross the header/trailer boundary.
A receiver may strip a comment containing a quoted parenthesis. -/
open Http

private def s : Sections :=
  ⟨[⟨"Connection","Foo"⟩,⟨"Maybe","1"⟩,⟨"Foo","a"⟩],[⟨"fOo","b"⟩,⟨"Other","c"⟩]⟩

#guard Connection.strip false ["Foo"] s ==
  ⟨[⟨"Maybe","1"⟩],[⟨"Other","c"⟩]⟩

#guard Via.parse .sender "1.1 p:080 (outer(x\\)y))" ==
  [[⟨⟨none,"1.1"⟩,"p",some "080",some ⟨"(outer(x\\)y))",true⟩⟩]]

#guard Upgrade.parse .sender "a/b, c" == [[⟨"a",some "b"⟩,⟨"c",none⟩]]
#guard Upgrade.invitation ⟨1,0⟩ (some [⟨"a",none⟩]) == []
#guard !Upgrade.advertises (fun _ => 0) (fun _ => 0) (fun _ => true)
  [⟨"A",some "X"⟩] 101 (some [⟨"a",some "x"⟩])
#guard !Upgrade.switch ⟨⟨"tcp",1⟩,"OPTIONS",.server,true⟩ ⟨"tcp",1⟩ true [103]
#guard Upgrade.switch ⟨⟨"tcp",1⟩,"OPTIONS",.server,true⟩ ⟨"tcp",1⟩ false [100,103]
