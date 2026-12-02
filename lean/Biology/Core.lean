import Init

/-!
# Biology, core

This file states the main textbook results for the first part of the
coverage tree: molecules of life.
This file uses Lean core only. Every proof in this file is complete.
-/

namespace Biology.Core

/-! ## Amino acid count in a chain (problem 1)

A protein chain is a list of amino acid residues. There are 20 standard
amino acids. The amino acid count of a chain is the number of residues
in the list: the empty chain has 0, adding one residue adds 1, and the
count of two chains joined end to end is the sum of the two counts.
-/

inductive AminoAcid where
  | Ala | Arg | Asn | Asp | Cys | Gln | Glu | Gly | His | Ile
  | Leu | Lys | Met | Phe | Pro | Ser | Thr | Trp | Tyr | Val
  deriving DecidableEq, Repr

/-- A protein chain is a list of amino acid residues. -/
abbrev Chain := List AminoAcid

/-- The amino acid count of a chain is its number of residues. -/
def aminoAcidCount (c : Chain) : Nat :=
  c.length

theorem aminoAcidCount_empty : aminoAcidCount [] = 0 := rfl

theorem aminoAcidCount_cons (a : AminoAcid) (c : Chain) :
    aminoAcidCount (a :: c) = aminoAcidCount c + 1 := rfl

theorem aminoAcidCount_append (c1 c2 : Chain) :
    aminoAcidCount (c1 ++ c2) = aminoAcidCount c1 + aminoAcidCount c2 := by
  simp [aminoAcidCount, List.length_append]

theorem aminoAcidCount_three :
    aminoAcidCount [.Ala, .Gly, .Ser] = 3 := rfl

/-! ## Peptide bond formation count (problem 2)

Amino acids in a linear chain are joined by peptide bonds. Each bond
joins two neighbouring residues, so a chain of `n` residues, with
`n ≥ 1`, has `n - 1` peptide bonds. Forming each peptide bond releases
one water molecule, so the water count released is also `n - 1`.
-/

/-- The number of peptide bonds in a linear chain of `n` residues. -/
def peptideBonds (n : Nat) : Nat :=
  n - 1

/-- The number of water molecules released when a chain of `n`
residues forms: one per peptide bond. -/
def waterReleased (n : Nat) : Nat :=
  n - 1

theorem peptideBonds_one : peptideBonds 1 = 0 := rfl

theorem peptideBonds_two : peptideBonds 2 = 1 := rfl

theorem peptideBonds_ten : peptideBonds 10 = 9 := rfl

theorem peptideBonds_succ (n : Nat) : peptideBonds (n + 1) = n := by
  simp [peptideBonds]

theorem waterReleased_eq_peptideBonds (n : Nat) :
    waterReleased n = peptideBonds n := rfl

theorem peptideBonds_grows_by_one (n : Nat) :
    peptideBonds (n + 2) = peptideBonds (n + 1) + 1 := by
  simp [peptideBonds]

/-! ## Lipid bilayer leaflet count (problem 3)

A lipid bilayer is made of two leaflets, an inner leaflet and an outer
leaflet. So one bilayer has exactly 2 leaflets, and `k` bilayers have
`2 * k` leaflets in total.
-/

inductive Leaflet where
  | inner | outer
  deriving DecidableEq, Repr

/-- The leaflets of one bilayer: inner and outer. -/
def bilayerLeaflets : List Leaflet :=
  [.inner, .outer]

theorem bilayer_leaflet_count : bilayerLeaflets.length = 2 := rfl

/-- The total leaflet count for `k` bilayers. -/
def totalLeaflets (k : Nat) : Nat :=
  2 * k

theorem totalLeaflets_one : totalLeaflets 1 = 2 := rfl

theorem totalLeaflets_zero : totalLeaflets 0 = 0 := rfl

theorem totalLeaflets_three : totalLeaflets 3 = 6 := rfl

theorem totalLeaflets_succ (k : Nat) :
    totalLeaflets (k + 1) = totalLeaflets k + 2 := by
  simp [totalLeaflets, Nat.mul_succ]

theorem totalLeaflets_add (a b : Nat) :
    totalLeaflets (a + b) = totalLeaflets a + totalLeaflets b := by
  simp [totalLeaflets, Nat.mul_add]

/-! ## Carbohydrate ring forms (problem 4)

A sugar ring is closed by one oxygen atom. A pyranose ring has 5 carbon
atoms plus that 1 oxygen, so it has 6 members. A furanose ring has
4 carbon atoms plus that 1 oxygen, so it has 5 members.
-/

inductive RingForm where
  | pyranose | furanose
  deriving DecidableEq, Repr

/-- The carbon atoms in the ring, for each ring form. -/
def ringCarbons : RingForm → Nat
  | .pyranose => 5
  | .furanose => 4

/-- Every sugar ring here is closed by exactly one oxygen atom. -/
def ringOxygens (_f : RingForm) : Nat :=
  1

/-- The ring size is its carbon count plus its oxygen count. -/
def ringSize (f : RingForm) : Nat :=
  ringCarbons f + ringOxygens f

theorem ringSize_pyranose : ringSize .pyranose = 6 := rfl

theorem ringSize_furanose : ringSize .furanose = 5 := rfl

theorem ringSize_eq_carbons_plus_one (f : RingForm) :
    ringSize f = ringCarbons f + 1 := rfl

theorem pyranose_larger_than_furanose :
    ringSize .furanose < ringSize .pyranose := by
  decide

end Biology.Core
