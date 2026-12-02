import Init

/-!
# Biology, floor

This file states the first definitions for this field.
A claim in this field can be stated in Lean only after these definitions exist.
This file uses Lean core only. Every proof in this file is complete.
-/

namespace Biology.Floor

inductive DNABase where
  | A | C | G | T
  deriving DecidableEq, Repr

/-- The complement of a DNA base. -/
def complement : DNABase -> DNABase
  | .A => .T
  | .T => .A
  | .C => .G
  | .G => .C

theorem complement_complement (b : DNABase) : complement (complement b) = b := by
  cases b <;> rfl

/-- A DNA sequence is a list of DNA bases. -/
abbrev DNASequence := List DNABase

theorem complement_A : complement .A = .T := rfl

end Biology.Floor
