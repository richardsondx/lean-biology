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

/-! ## Enzyme active site binding (problem 5)

An enzyme binds substrate only at its active sites, and each active
site binds at most one substrate molecule at a time. So with `s`
active sites and `n` substrate molecules, the number bound is the
smaller of `s` and `n`: binding never exceeds the site count, never
exceeds the substrate count, and every substrate is bound when there
are at least as many sites as substrates. Binding is also specific:
a site shaped for one substrate kind binds that kind, not another.
-/

inductive SubstrateKind where
  | glucose | lactose | sucrose
  deriving DecidableEq, Repr

/-- A site shaped for kind `a` binds a substrate of kind `b` exactly
when the kinds match. -/
def binds (siteKind subKind : SubstrateKind) : Bool :=
  siteKind == subKind

theorem binds_same (k : SubstrateKind) : binds k k = true := by
  simp [binds]

theorem binds_glucose_lactose : binds .glucose .lactose = false := rfl

theorem binds_iff_eq (a b : SubstrateKind) :
    binds a b = true ↔ a = b := by
  simp [binds, beq_iff_eq]

/-- The number of substrate molecules bound, given `sites` active
sites and `substrates` available molecules. -/
def boundSubstrates (sites substrates : Nat) : Nat :=
  Nat.min sites substrates

theorem boundSubstrates_le_sites (sites substrates : Nat) :
    boundSubstrates sites substrates ≤ sites :=
  Nat.min_le_left sites substrates

theorem boundSubstrates_le_substrates (sites substrates : Nat) :
    boundSubstrates sites substrates ≤ substrates :=
  Nat.min_le_right sites substrates

theorem boundSubstrates_eq_substrates (sites substrates : Nat)
    (h : substrates ≤ sites) :
    boundSubstrates sites substrates = substrates :=
  Nat.min_eq_right h

theorem boundSubstrates_saturated (sites substrates : Nat)
    (h : sites ≤ substrates) :
    boundSubstrates sites substrates = sites :=
  Nat.min_eq_left h

theorem boundSubstrates_three_sites :
    boundSubstrates 3 10 = 3 := rfl

theorem boundSubstrates_no_substrate (sites : Nat) :
    boundSubstrates sites 0 = 0 := by
  simp [boundSubstrates]

/-! ## Michaelis-Menten rate form (problem 6)

The Michaelis-Menten rate form records a reaction rate by a numerator
and a denominator, avoiding division: for maximum rate `vmax`,
substrate amount `s`, and constant `km`, the rate is the fraction
with numerator `vmax * s` and denominator `km + s`. The recorded
facts are the ones used in practice: no substrate gives a zero
numerator, the denominator grows with the substrate amount, the
numerator grows with the substrate amount, doubling the substrate
doubles the numerator, and at `s = km` the numerator is exactly half
of `vmax` times the denominator, which is the half maximum property.
-/

/-- The denominator of the Michaelis-Menten rate form. -/
def mmDenominator (km s : Nat) : Nat :=
  km + s

/-- The numerator of the Michaelis-Menten rate form. -/
def mmNumerator (vmax s : Nat) : Nat :=
  vmax * s

theorem mmNumerator_zero_substrate (vmax : Nat) :
    mmNumerator vmax 0 = 0 := by
  simp [mmNumerator]

theorem mmDenominator_zero_substrate (km : Nat) :
    mmDenominator km 0 = km := by
  simp [mmDenominator]

theorem mmDenominator_mono (km : Nat) {a b : Nat} (h : a ≤ b) :
    mmDenominator km a ≤ mmDenominator km b := by
  simp only [mmDenominator]
  omega

theorem mmNumerator_mono (vmax : Nat) {a b : Nat} (h : a ≤ b) :
    mmNumerator vmax a ≤ mmNumerator vmax b :=
  Nat.mul_le_mul_left vmax h

theorem mmNumerator_double (vmax s : Nat) :
    mmNumerator vmax (2 * s) = 2 * mmNumerator vmax s := by
  simp only [mmNumerator]
  rw [← Nat.mul_assoc vmax 2 s, Nat.mul_comm vmax 2, Nat.mul_assoc]

theorem mm_half_max (vmax km : Nat) :
    2 * mmNumerator vmax km = vmax * mmDenominator km km := by
  simp [mmNumerator, mmDenominator, Nat.mul_add, Nat.two_mul]

theorem mmDenominator_pos (km s : Nat) (h : 0 < km) :
    0 < mmDenominator km s := by
  simp only [mmDenominator]
  omega

/-! ## ATP yield bookkeeping per glucose (problem 7)

Cellular respiration bookkeeping counts ATP per glucose by stage.
In this recorded textbook account, glycolysis nets 2 ATP per glucose,
the Krebs cycle yields 2 ATP per glucose, and oxidative
phosphorylation yields 28 ATP per glucose, for a total of 32 ATP per
glucose. Each stage scales linearly with the number of glucose
molecules, so the total does too.
-/

/-- Net ATP from glycolysis for `g` glucose molecules. -/
def atpGlycolysis (g : Nat) : Nat :=
  2 * g

/-- ATP from the Krebs cycle for `g` glucose molecules. -/
def atpKrebs (g : Nat) : Nat :=
  2 * g

/-- ATP from oxidative phosphorylation for `g` glucose molecules. -/
def atpOxidative (g : Nat) : Nat :=
  28 * g

/-- Total ATP for `g` glucose molecules: the sum over stages. -/
def totalATP (g : Nat) : Nat :=
  atpGlycolysis g + atpKrebs g + atpOxidative g

theorem totalATP_one : totalATP 1 = 32 := rfl

theorem totalATP_zero : totalATP 0 = 0 := rfl

theorem totalATP_eq (g : Nat) : totalATP g = 32 * g := by
  simp [totalATP, atpGlycolysis, atpKrebs, atpOxidative]
  omega

theorem totalATP_two : totalATP 2 = 64 := rfl

theorem totalATP_add (a b : Nat) :
    totalATP (a + b) = totalATP a + totalATP b := by
  simp [totalATP_eq, Nat.mul_add]

theorem atpGlycolysis_le_total (g : Nat) :
    atpGlycolysis g ≤ totalATP g := by
  simp [totalATP_eq, atpGlycolysis]
  omega

/-! ## Codon count from bases (problem 13)

A codon is a block of 3 consecutive bases. A sequence of `n` bases
therefore contains `n / 3` complete codons, with `n % 3` bases left
over, and `k` codons need exactly `3 * k` bases. With 4 kinds of base
and 3 positions per codon, there are `4 * 4 * 4 = 64` possible codons.
-/

/-- The number of complete codons in a sequence of `n` bases. -/
def codonCount (n : Nat) : Nat :=
  n / 3

/-- The bases left over after forming complete codons. -/
def leftoverBases (n : Nat) : Nat :=
  n % 3

/-- The number of bases needed for `k` codons. -/
def basesForCodons (k : Nat) : Nat :=
  3 * k

/-- The number of possible codons: 4 base kinds in each of 3 slots. -/
def possibleCodons : Nat :=
  4 * 4 * 4

theorem possibleCodons_eq : possibleCodons = 64 := rfl

theorem codonCount_basesForCodons (k : Nat) :
    codonCount (basesForCodons k) = k := by
  simp [codonCount, basesForCodons]

theorem leftoverBases_basesForCodons (k : Nat) :
    leftoverBases (basesForCodons k) = 0 := by
  simp [leftoverBases, basesForCodons]

theorem codonCount_nine : codonCount 9 = 3 := rfl

theorem codonCount_ten : codonCount 10 = 3 := rfl

theorem leftoverBases_ten : leftoverBases 10 = 1 := rfl

theorem basesForCodons_add (a b : Nat) :
    basesForCodons (a + b) = basesForCodons a + basesForCodons b := by
  simp [basesForCodons, Nat.mul_add]

theorem codonCount_add_basesForCodons (n k : Nat) :
    codonCount (n + basesForCodons k) = codonCount n + k := by
  simp only [codonCount, basesForCodons]
  omega

/-! ## Reading frame shift effect (problem 14)

A reading frame is fixed by the starting offset modulo 3, since
codons are blocks of 3 bases. Shifting the start by 1 or 2 bases
changes the frame and so changes every codon grouping, while
shifting by 3 bases restores the original frame. There are exactly
3 distinct reading frames.
-/

/-- The reading frame for a starting offset: the offset modulo 3. -/
def readingFrame (offset : Nat) : Nat :=
  offset % 3

/-- The frame after shifting the start by `shift` bases. -/
def shiftedFrame (offset shift : Nat) : Nat :=
  (offset + shift) % 3

theorem readingFrame_lt_three (offset : Nat) :
    readingFrame offset < 3 := by
  simp only [readingFrame]
  omega

theorem readingFrame_zero : readingFrame 0 = 0 := rfl

theorem readingFrame_one : readingFrame 1 = 1 := rfl

theorem readingFrame_two : readingFrame 2 = 2 := rfl

theorem shiftedFrame_by_three (offset : Nat) :
    shiftedFrame offset 3 = readingFrame offset := by
  simp only [shiftedFrame, readingFrame]
  omega

theorem shiftedFrame_period (offset shift : Nat) :
    shiftedFrame offset (shift + 3) = shiftedFrame offset shift := by
  simp only [shiftedFrame]
  omega

theorem shiftedFrame_by_one_ne (offset : Nat) :
    shiftedFrame offset 1 ≠ readingFrame offset := by
  simp only [shiftedFrame, readingFrame]
  omega

theorem shiftedFrame_by_two_ne (offset : Nat) :
    shiftedFrame offset 2 ≠ readingFrame offset := by
  simp only [shiftedFrame, readingFrame]
  omega

/-! ## Stop codon termination (problem 15)

Of the 64 codons, exactly 3 are stop codons (UAA, UAG, UGA) and the
other 61 are sense codons. Translation terminates exactly at a stop
codon: a stop codon ends the chain, a sense codon does not.
-/

inductive CodonKind where
  | sense | stopUAA | stopUAG | stopUGA
  deriving DecidableEq, Repr

/-- Whether a codon kind is a stop codon. -/
def isStop : CodonKind → Bool
  | .sense => false
  | .stopUAA => true
  | .stopUAG => true
  | .stopUGA => true

/-- Translation terminates at a codon exactly when it is a stop. -/
def terminates (c : CodonKind) : Bool :=
  isStop c

/-- The number of stop codons. -/
def stopCodonCount : Nat := 3

/-- The number of sense codons. -/
def senseCodonCount : Nat := 61

theorem isStop_stopUAA : isStop .stopUAA = true := rfl

theorem isStop_stopUAG : isStop .stopUAG = true := rfl

theorem isStop_stopUGA : isStop .stopUGA = true := rfl

theorem isStop_sense : isStop .sense = false := rfl

theorem terminates_iff_isStop (c : CodonKind) :
    terminates c = isStop c := rfl

theorem stop_plus_sense_eq_total :
    stopCodonCount + senseCodonCount = 64 := rfl

theorem senseCodonCount_eq :
    senseCodonCount = 64 - stopCodonCount := rfl

/-! ## Membrane transport direction (problem 16)

Passive transport moves a substance down its concentration
gradient: from the side with higher concentration to the side with
lower concentration. So if the outside concentration is higher,
net flow is into the cell, if the inside concentration is higher,
net flow is out of the cell, and equal concentrations give no net
flow.
-/

inductive TransportDirection where
  | intoCell | outOfCell | noNetFlow
  deriving DecidableEq, Repr

/-- Net passive transport direction from inside and outside
concentrations. -/
def transportDirection (inside outside : Nat) : TransportDirection :=
  if outside > inside then .intoCell
  else if inside > outside then .outOfCell
  else .noNetFlow

theorem transportDirection_in (inside outside : Nat)
    (h : outside > inside) :
    transportDirection inside outside = .intoCell := by
  simp [transportDirection, h]

theorem transportDirection_out (inside outside : Nat)
    (h : inside > outside) :
    transportDirection inside outside = .outOfCell := by
  have h1 : ¬ outside > inside := by omega
  simp [transportDirection, h1, h]

theorem transportDirection_equal (n : Nat) :
    transportDirection n n = .noNetFlow := by
  simp [transportDirection]

theorem transportDirection_example_in :
    transportDirection 2 5 = .intoCell := by decide

theorem transportDirection_example_out :
    transportDirection 5 2 = .outOfCell := by decide

theorem transportDirection_swap_in_out (inside outside : Nat)
    (h : outside > inside) :
    transportDirection outside inside = .outOfCell :=
  transportDirection_out outside inside h

/-! ## Osmosis water flow sign (problem 17)

In osmosis, water moves toward the side with the higher solute
concentration. So water flows into a cell whose outside solution
has higher solute, out of a cell whose inside has higher solute,
and there is no net flow when the solute concentrations are equal.
The signed flow indicator, outside solute minus inside solute as
an integer, is positive exactly in the inflow case.
-/

inductive WaterFlow where
  | towardInside | towardOutside | noFlow
  deriving DecidableEq, Repr

/-- Direction of osmotic water flow from inside and outside solute
concentrations. -/
def osmosisFlow (soluteInside soluteOutside : Nat) : WaterFlow :=
  if soluteOutside > soluteInside then .towardInside
  else if soluteInside > soluteOutside then .towardOutside
  else .noFlow

/-- Signed osmosis indicator: outside solute minus inside solute. -/
def osmosisSign (soluteInside soluteOutside : Nat) : Int :=
  (soluteOutside : Int) - (soluteInside : Int)

theorem osmosisFlow_in (a b : Nat) (h : b > a) :
    osmosisFlow a b = .towardInside := by
  simp [osmosisFlow, h]

theorem osmosisFlow_out (a b : Nat) (h : a > b) :
    osmosisFlow a b = .towardOutside := by
  have h1 : ¬ b > a := by omega
  simp [osmosisFlow, h1, h]

theorem osmosisFlow_equal (n : Nat) :
    osmosisFlow n n = .noFlow := by
  simp [osmosisFlow]

theorem osmosisSign_pos (a b : Nat) (h : b > a) :
    0 < osmosisSign a b := by
  simp only [osmosisSign]
  omega

theorem osmosisSign_zero (n : Nat) :
    osmosisSign n n = 0 := by
  simp [osmosisSign]

theorem osmosisSign_neg (a b : Nat) (h : a > b) :
    osmosisSign a b < 0 := by
  simp only [osmosisSign]
  omega

theorem osmosisFlow_example : osmosisFlow 1 4 = .towardInside := by
  decide

end Biology.Core
