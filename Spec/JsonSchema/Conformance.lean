import JsonSchema.Invariance

namespace JsonSchema

/-- Contract for a total Boolean validator on normalized schemas.
Parsing a schema document and reporting diagnostics are separate obligations. -/
def Conforms (test : Schema → Value → Bool) : Prop :=
  ∀ s v, test s v = true ↔ s.Satisfies v

/-- All conforming validators give the same answers. -/
theorem Conforms.agree {f g} (hf : Conforms f) (hg : Conforms g) : f = g := by
  funext s v
  exact Bool.eq_iff_iff.mpr ((hf s v).trans (hg s v).symm)

/-- A conforming validator cannot distinguish equivalent instances. -/
theorem Conforms.congr {test} (h : Conforms test) (s : Schema) {v w : Value}
    (eq : v.Equivalent w) : test s v = test s w := by
  rw [Bool.eq_iff_iff, h, h]
  exact s.satisfies_congr eq

end JsonSchema
