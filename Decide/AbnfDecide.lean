import Abnf.Source

/-! Reference elaboration for a strict rulelist, optionally extending a
host grammar. Reading the notation alone needs no such environment. -/
namespace Abnf.Source

def compile (edition : Edition) (source : String) (initial : Grammar := []) : List Grammar :=
  (read edition source).filterMap fun rules => do
    let g ← assemble initial rules
    (link (withCore g)).toOption

theorem compile_iff :
    out ∈ compile edition source initial ↔ Compiles edition source initial out := by
  simp only [compile, List.mem_filterMap, read_iff, bind, Option.bind_eq_some_iff,
    assemble_iff, Compiles]
  constructor
  · rintro ⟨rules, hr, g, hg, linked⟩
    exact ⟨rules, g, hr, hg, link_iff.mp (by cases h : link (withCore g) <;> simp_all [Except.toOption])⟩
  · rintro ⟨rules, g, hr, hg, valid⟩
    exact ⟨rules, hr, g, hg, by rw [link_iff.mpr valid]; rfl⟩

end Abnf.Source
