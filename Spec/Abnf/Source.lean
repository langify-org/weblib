import Abnf.Source.Core
import Abnf.Source.Literal
import Abnf.Source.Search

/-! Strict ABNF source and its decision procedure. For indented
excerpts in Lean string literals, see Abnf.Notation. -/
namespace Abnf.Source

def read (edition : Edition) (source : String) : List (List Rule) :=
  Form.readings (nested edition) (rulelist edition) source.toList

theorem read_iff : rules ∈ read edition source ↔ Reads edition source rules :=
  Form.mem_readings

instance : Decidable (Reads edition source rules) :=
  decidable_of_iff _ (read_iff (rules := rules) (edition := edition) (source := source))

/-- RFC 5234 §4 includes `prose-val` (`<...>`) as an `element` alternative. -/
theorem reads_prose : Reads .rfc5234 "x = <a date>\r\n" [⟨"x", false, .ref "<a date>"⟩] :=
  read_iff.mp (by decide +kernel)

end Abnf.Source
