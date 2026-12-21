import FullDate

open FullDate

example : ∃ d, Represents "2024-02-29" d :=
  ⟨⟨2024, 2, 29, by decide⟩, represents_iff.mpr (by decide +kernel)⟩

example : Shape "2025-02-29" ∧ ¬Valid "2025-02-29" := by
  rw [← parse_iff, ← isValid_iff]
  decide +kernel
