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

/-! ## Problem 18: Cell cycle phase order

The cell cycle runs through four phases in a fixed order: G1, then
S (DNA synthesis), then G2, then M (mitosis), and then back to G1
in the next cycle. Each phase has an index in this order, from 0
for G1 to 3 for M, and the next phase after M is G1 again, so
applying the next phase step four times returns to the start.
-/

inductive CellPhase where
  | g1 | s | g2 | m
  deriving DecidableEq, Repr

/-- The index of a phase in the cell cycle order. -/
def phaseIndex : CellPhase → Nat
  | .g1 => 0
  | .s => 1
  | .g2 => 2
  | .m => 3

/-- The next phase in the cell cycle. -/
def nextPhase : CellPhase → CellPhase
  | .g1 => .s
  | .s => .g2
  | .g2 => .m
  | .m => .g1

/-- The number of phases in the cell cycle. -/
def phaseCount : Nat := 4

theorem nextPhase_g1 : nextPhase .g1 = .s := rfl

theorem nextPhase_s : nextPhase .s = .g2 := rfl

theorem nextPhase_g2 : nextPhase .g2 = .m := rfl

theorem nextPhase_m : nextPhase .m = .g1 := rfl

theorem phaseIndex_order :
    phaseIndex .g1 < phaseIndex .s ∧ phaseIndex .s < phaseIndex .g2 ∧
    phaseIndex .g2 < phaseIndex .m := by
  decide

theorem nextPhase_index_mod (p : CellPhase) :
    phaseIndex (nextPhase p) = (phaseIndex p + 1) % phaseCount := by
  cases p <;> rfl

theorem nextPhase_cycle_four (p : CellPhase) :
    nextPhase (nextPhase (nextPhase (nextPhase p))) = p := by
  cases p <;> rfl

/-! ## Problem 19: Mitosis chromosome count

Mitosis divides one parent cell into 2 daughter cells, and each
daughter cell keeps the full chromosome count of the parent: a
parent with `n` chromosomes gives 2 daughters with `n` chromosomes
each, for `2 * n` chromosomes in total across the daughters. So
mitosis preserves the chromosome count per cell, including the
diploid count `2 * k` and the human count of 46.
-/

/-- The number of daughter cells produced by mitosis. -/
def mitosisDaughters : Nat := 2

/-- The chromosome count of each daughter cell after mitosis, for a
parent with `n` chromosomes. -/
def chromosomesPerDaughter (n : Nat) : Nat :=
  n

/-- The total chromosome count across all daughters after mitosis. -/
def totalAfterMitosis (n : Nat) : Nat :=
  mitosisDaughters * chromosomesPerDaughter n

theorem mitosisDaughters_eq : mitosisDaughters = 2 := rfl

theorem chromosomesPerDaughter_eq (n : Nat) :
    chromosomesPerDaughter n = n := rfl

theorem chromosomesPerDaughter_diploid (k : Nat) :
    chromosomesPerDaughter (2 * k) = 2 * k := rfl

theorem chromosomesPerDaughter_human : chromosomesPerDaughter 46 = 46 := rfl

theorem totalAfterMitosis_eq (n : Nat) :
    totalAfterMitosis n = 2 * n := by
  simp [totalAfterMitosis, mitosisDaughters, chromosomesPerDaughter]

theorem totalAfterMitosis_human : totalAfterMitosis 46 = 92 := rfl

theorem totalAfterMitosis_add (a b : Nat) :
    totalAfterMitosis (a + b) = totalAfterMitosis a + totalAfterMitosis b := by
  simp [totalAfterMitosis_eq, Nat.mul_add]

/-! ## Problem 20: Meiosis halving count

Meiosis divides one parent cell into 4 daughter cells (gametes),
and each gamete gets half the chromosome count of the parent: a
diploid parent with `2 * k` chromosomes gives gametes with `k`
chromosomes each. So the human diploid count 46 halves to the
haploid count 23, and two gametes together restore the diploid
count, which is what fertilisation does.
-/

/-- The number of daughter cells produced by meiosis. -/
def meiosisDaughters : Nat := 4

/-- The chromosome count of each gamete, for a parent with `n`
chromosomes: half the parent count. -/
def gameteChromosomes (n : Nat) : Nat :=
  n / 2

/-- The total chromosome count across all gametes from a parent
with `n` chromosomes. -/
def totalAfterMeiosis (n : Nat) : Nat :=
  meiosisDaughters * gameteChromosomes n

theorem meiosisDaughters_eq : meiosisDaughters = 4 := rfl

theorem gameteChromosomes_diploid (k : Nat) :
    gameteChromosomes (2 * k) = k := by
  simp only [gameteChromosomes]
  omega

theorem gameteChromosomes_human : gameteChromosomes 46 = 23 := rfl

theorem gameteChromosomes_zero : gameteChromosomes 0 = 0 := rfl

theorem gamete_half_restores (k : Nat) :
    2 * gameteChromosomes (2 * k) = 2 * k := by
  rw [gameteChromosomes_diploid]

theorem fertilisation_restores_diploid (k : Nat) :
    gameteChromosomes (2 * k) + gameteChromosomes (2 * k) = 2 * k := by
  rw [gameteChromosomes_diploid]
  omega

theorem totalAfterMeiosis_diploid (k : Nat) :
    totalAfterMeiosis (2 * k) = 4 * k := by
  simp [totalAfterMeiosis, meiosisDaughters, gameteChromosomes_diploid]

/-! ## Problem 21: Organelle compartment count

A cell's organelles are its compartments. In this recorded schema
a typical animal cell has 6 organelle compartments: nucleus,
mitochondrion, Golgi apparatus, endoplasmic reticulum, lysosome,
and vacuole. A plant cell has all of those plus the chloroplast,
so it has 7 compartments, exactly one more than the animal cell.
-/

inductive Organelle where
  | nucleus | mitochondrion | golgi | endoplasmicReticulum
  | lysosome | vacuole | chloroplast
  deriving DecidableEq, Repr

/-- The organelle compartments of a typical animal cell. -/
def animalCellOrganelles : List Organelle :=
  [.nucleus, .mitochondrion, .golgi, .endoplasmicReticulum, .lysosome, .vacuole]

/-- The organelle compartments of a typical plant cell: the animal
cell compartments plus the chloroplast. -/
def plantCellOrganelles : List Organelle :=
  .chloroplast :: animalCellOrganelles

/-- The compartment count of a typical animal cell. -/
def animalCompartmentCount : Nat :=
  animalCellOrganelles.length

/-- The compartment count of a typical plant cell. -/
def plantCompartmentCount : Nat :=
  plantCellOrganelles.length

theorem animalCompartmentCount_eq : animalCompartmentCount = 6 := rfl

theorem plantCompartmentCount_eq : plantCompartmentCount = 7 := rfl

theorem plant_eq_animal_add_one :
    plantCompartmentCount = animalCompartmentCount + 1 := rfl

theorem animal_lt_plant :
    animalCompartmentCount < plantCompartmentCount := by
  decide

theorem chloroplast_in_plant :
    Organelle.chloroplast ∈ plantCellOrganelles := by
  decide

theorem nucleus_in_animal :
    Organelle.nucleus ∈ animalCellOrganelles := by
  decide

/-! ## Problem 22: Signal cascade amplification

A signalling cascade amplifies a signal step by step: each step
multiplies the current signal by the step gain. So after no steps
the signal is the starting signal, after one step it is the
starting signal times the gain, and after `k + 1` steps it is the
signal after `k` steps times the gain once more. A gain above 1
therefore grows the signal at every step, while a gain of 1 keeps
it fixed.
-/

/-- The signal after `steps` cascade steps, starting from `initial`
with per step gain `gain`: each step multiplies by `gain`. -/
def cascadeSignal (initial gain : Nat) : Nat → Nat
  | 0 => initial
  | (s + 1) => cascadeSignal initial gain s * gain

theorem cascadeSignal_zero_steps (initial gain : Nat) :
    cascadeSignal initial gain 0 = initial := rfl

theorem cascadeSignal_one_step (initial gain : Nat) :
    cascadeSignal initial gain 1 = initial * gain := by
  simp [cascadeSignal]

theorem cascadeSignal_succ (initial gain s : Nat) :
    cascadeSignal initial gain (s + 1) =
      cascadeSignal initial gain s * gain := rfl

theorem cascadeSignal_two_steps (initial gain : Nat) :
    cascadeSignal initial gain 2 = initial * gain * gain := by
  simp [cascadeSignal]

theorem cascadeSignal_gain_one (initial s : Nat) :
    cascadeSignal initial 1 s = initial := by
  induction s with
  | zero => rfl
  | succ k ih =>
    simp only [cascadeSignal]
    rw [ih]
    simp

theorem cascadeSignal_ge_initial (initial : Nat) {g : Nat}
    (hg : 1 ≤ g) (s : Nat) :
    initial ≤ cascadeSignal initial g s := by
  induction s with
  | zero => exact Nat.le_refl initial
  | succ k ih =>
    simp only [cascadeSignal]
    calc initial ≤ cascadeSignal initial g k := ih
      _ = cascadeSignal initial g k * 1 := (Nat.mul_one _).symm
      _ ≤ cascadeSignal initial g k * g :=
          Nat.mul_le_mul_left _ hg

theorem cascadeSignal_mono_steps (initial : Nat) {g : Nat}
    (hg : 1 ≤ g) (s : Nat) :
    initial ≤ cascadeSignal initial g (s + 1) :=
  cascadeSignal_ge_initial initial hg (s + 1)

theorem cascadeSignal_example : cascadeSignal 2 3 3 = 54 := by
  decide

/-! ## Problem 23: Mendel monohybrid ratio

A monohybrid cross of two heterozygotes, Aa by Aa, gives offspring
genotypes in the ratio 1 AA to 2 Aa to 1 aa, counted over each
group of 4 offspring. The phenotypes follow the 3 to 1 ratio: the
AA and Aa offspring show the dominant trait, 3 in each group of 4,
and only the aa offspring show the recessive trait, 1 in each
group of 4.
-/

/-- AA offspring in `groups` groups of 4 monohybrid offspring. -/
def monoAA (groups : Nat) : Nat :=
  1 * groups

/-- Heterozygous Aa offspring in `groups` groups of 4. -/
def monoAa (groups : Nat) : Nat :=
  2 * groups

/-- Recessive aa offspring in `groups` groups of 4. -/
def monoaa (groups : Nat) : Nat :=
  1 * groups

/-- Offspring showing the dominant trait in `groups` groups of 4:
the AA and Aa offspring together. -/
def monoDominant (groups : Nat) : Nat :=
  3 * groups

/-- Offspring showing the recessive trait in `groups` groups of 4:
the aa offspring. -/
def monoRecessive (groups : Nat) : Nat :=
  1 * groups

/-- Total offspring in `groups` groups of 4. -/
def monoTotal (groups : Nat) : Nat :=
  4 * groups

theorem mono_genotype_sum (groups : Nat) :
    monoAA groups + monoAa groups + monoaa groups = monoTotal groups := by
  simp only [monoAA, monoAa, monoaa, monoTotal]
  omega

theorem mono_phenotype_sum (groups : Nat) :
    monoDominant groups + monoRecessive groups = monoTotal groups := by
  simp only [monoDominant, monoRecessive, monoTotal]
  omega

theorem mono_dominant_eq_aa_add_Aa (groups : Nat) :
    monoDominant groups = monoAA groups + monoAa groups := by
  simp only [monoDominant, monoAA, monoAa]
  omega

theorem mono_recessive_eq_aa (groups : Nat) :
    monoRecessive groups = monoaa groups := rfl

theorem mono_dominant_ratio (groups : Nat) :
    monoDominant groups = 3 * monoRecessive groups := by
  simp only [monoDominant, monoRecessive]
  omega

theorem mono_one_group_dominant : monoDominant 1 = 3 := rfl

theorem mono_one_group_recessive : monoRecessive 1 = 1 := rfl

theorem mono_one_group_total : monoTotal 1 = 4 := rfl

/-! ## Problem 24: Dihybrid cross ratio

A dihybrid cross of two double heterozygotes, AaBb by AaBb, with
the two genes assorting independently, gives phenotypes in the
ratio 9 to 3 to 3 to 1, counted over each group of 16 offspring:
9 show both dominant traits, 3 show the first dominant trait only,
3 show the second dominant trait only, and 1 shows both recessive
traits. The four phenotype counts sum to the full group of 16.
-/

/-- Offspring showing both dominant traits in `groups` groups
of 16 dihybrid offspring. -/
def diBothDominant (groups : Nat) : Nat :=
  9 * groups

/-- Offspring showing only the first dominant trait in `groups`
groups of 16. -/
def diFirstDominant (groups : Nat) : Nat :=
  3 * groups

/-- Offspring showing only the second dominant trait in `groups`
groups of 16. -/
def diSecondDominant (groups : Nat) : Nat :=
  3 * groups

/-- Offspring showing both recessive traits in `groups` groups
of 16. -/
def diBothRecessive (groups : Nat) : Nat :=
  1 * groups

/-- Total offspring in `groups` groups of 16. -/
def diTotal (groups : Nat) : Nat :=
  16 * groups

theorem di_phenotype_sum (groups : Nat) :
    diBothDominant groups + diFirstDominant groups +
      diSecondDominant groups + diBothRecessive groups =
      diTotal groups := by
  simp only [diBothDominant, diFirstDominant, diSecondDominant,
    diBothRecessive, diTotal]
  omega

theorem di_both_dominant_ratio (groups : Nat) :
    diBothDominant groups = 9 * diBothRecessive groups := by
  simp only [diBothDominant, diBothRecessive]
  omega

theorem di_first_eq_second (groups : Nat) :
    diFirstDominant groups = diSecondDominant groups := rfl

theorem di_one_group_counts :
    diBothDominant 1 = 9 ∧ diFirstDominant 1 = 3 ∧
    diSecondDominant 1 = 3 ∧ diBothRecessive 1 = 1 := by
  decide

theorem di_one_group_total : diTotal 1 = 16 := rfl

theorem di_dominant_first_gene (groups : Nat) :
    diBothDominant groups + diFirstDominant groups = 12 * groups := by
  simp only [diBothDominant, diFirstDominant]
  omega

/-! ## Problem 25: Linked genes and recombination

Offspring of a cross involving two genes are counted as parental
type or recombinant type. The total offspring count is the
parental count plus the recombinant count, so neither count
exceeds the total. Complete linkage gives no recombinant
offspring at all, so the total is then just the parental count.
Genes far apart or on different chromosomes recombine freely, so
parental and recombinant counts are equal and the total is twice
each count. The recombination frequency is the recombinant share
of the total: it is 0 under complete linkage and one half under
free recombination, recorded here by counts rather than division.
-/

/-- Total offspring from parental and recombinant counts. -/
def linkedTotal (parental recombinant : Nat) : Nat :=
  parental + recombinant

/-- The parental count recovered from a total and a recombinant
count. -/
def parentalFromTotal (total recombinant : Nat) : Nat :=
  total - recombinant

theorem linkedTotal_eq (parental recombinant : Nat) :
    linkedTotal parental recombinant = parental + recombinant := rfl

theorem recombinant_le_total (parental recombinant : Nat) :
    recombinant ≤ linkedTotal parental recombinant := by
  simp only [linkedTotal]
  omega

theorem parental_le_total (parental recombinant : Nat) :
    parental ≤ linkedTotal parental recombinant := by
  simp only [linkedTotal]
  omega

theorem linked_complete_linkage (parental : Nat) :
    linkedTotal parental 0 = parental := by
  simp [linkedTotal]

theorem linked_free_recombination (n : Nat) :
    linkedTotal n n = 2 * n := by
  simp only [linkedTotal]
  omega

theorem linked_free_recombinant_half (n : Nat) :
    2 * n = linkedTotal n n ∧ linkedTotal n n = n + n := by
  constructor
  · exact (linked_free_recombination n).symm
  · rfl

theorem parentalFromTotal_recovers (parental recombinant : Nat) :
    parentalFromTotal (linkedTotal parental recombinant) recombinant =
      parental := by
  simp [parentalFromTotal, linkedTotal]

theorem linkedTotal_example : linkedTotal 92 8 = 100 := rfl

/-! ## Problem 26: Hardy-Weinberg frequencies

With two alleles at frequencies recorded as counts `p` and `q` out
of a common total, so the allele shares are `p` and `q` parts of
`p + q`, the Hardy-Weinberg genotype frequencies are `p * p` for
the homozygous dominant genotype, `2 * p * q` for the heterozygote,
and `q * q` for the homozygous recessive genotype. The three
genotype counts sum to `(p + q) * (p + q)`, the square of the allele
total: genotype shares are the square of the allele shares. So at
allele counts 3 and 1 the genotype counts are 9, 6, and 1 out of
16, and at allele counts 70 and 30 they are 4900, 4200, and 900
out of 10000.
-/

/-- Homozygous dominant genotype count at allele counts `p`, `q`. -/
def hwAA (p q : Nat) : Nat :=
  p * p

/-- Heterozygote genotype count at allele counts `p`, `q`. -/
def hwAa (p q : Nat) : Nat :=
  2 * (p * q)

/-- Homozygous recessive genotype count at allele counts `p`, `q`. -/
def hwaa (p q : Nat) : Nat :=
  q * q

/-- Total genotype count: the sum of the three genotype counts. -/
def hwGenotypeTotal (p q : Nat) : Nat :=
  hwAA p q + hwAa p q + hwaa p q

/-- The square of the allele total, `(p + q) * (p + q)`. -/
def hwAlleleSquare (p q : Nat) : Nat :=
  (p + q) * (p + q)

theorem hw_genotype_sum_eq_allele_square (p q : Nat) :
    hwGenotypeTotal p q = hwAlleleSquare p q := by
  simp only [hwGenotypeTotal, hwAlleleSquare, hwAA, hwAa, hwaa,
    Nat.add_mul, Nat.mul_add]
  rw [Nat.mul_comm q p]
  omega

theorem hwAa_symm (p q : Nat) : hwAa p q = hwAa q p := by
  simp only [hwAa]
  rw [Nat.mul_comm p q]

theorem hw_genotype_total_symm (p q : Nat) :
    hwGenotypeTotal p q = hwGenotypeTotal q p := by
  simp only [hw_genotype_sum_eq_allele_square, hwAlleleSquare]
  rw [Nat.add_comm p q]

theorem hw_counts_three_one :
    hwAA 3 1 = 9 ∧ hwAa 3 1 = 6 ∧ hwaa 3 1 = 1 ∧
    hwGenotypeTotal 3 1 = 16 := by
  decide

theorem hw_counts_seventy_thirty :
    hwAA 70 30 = 4900 ∧ hwAa 70 30 = 4200 ∧ hwaa 70 30 = 900 ∧
    hwGenotypeTotal 70 30 = 10000 := by
  decide

theorem hw_total_at_hundred (p q : Nat) (h : p + q = 100) :
    hwGenotypeTotal p q = 10000 := by
  rw [hw_genotype_sum_eq_allele_square]
  simp [hwAlleleSquare, h]

theorem hwAA_le_total (p q : Nat) :
    hwAA p q ≤ hwGenotypeTotal p q := by
  simp only [hwGenotypeTotal]
  omega

/-! ## Problem 27: Pedigree risk count

A pedigree risk count gives the expected outcome counts for the
children of a recorded cross. For two carrier parents (Aa by Aa)
at an autosomal recessive locus, each group of 4 children holds
1 affected child (aa), 2 carrier children (Aa), and 1 clear child
(AA), so 3 of the 4 are unaffected and the affected risk is
exactly one quarter of the children. For a carrier by affected
cross (Aa by aa), each pair of children holds 1 affected and
1 carrier. For an affected by clear cross (aa by AA), no child
is affected and every child is a carrier.
-/

/-- Affected children of two carriers, in `groups` groups of 4. -/
def pedigreeAffected (groups : Nat) : Nat :=
  1 * groups

/-- Carrier children of two carriers, in `groups` groups of 4. -/
def pedigreeCarrier (groups : Nat) : Nat :=
  2 * groups

/-- Clear children of two carriers, in `groups` groups of 4. -/
def pedigreeClear (groups : Nat) : Nat :=
  1 * groups

/-- Unaffected children of two carriers, in `groups` groups of 4:
the carrier and clear children together. -/
def pedigreeUnaffected (groups : Nat) : Nat :=
  3 * groups

/-- Total children in `groups` groups of 4. -/
def pedigreeTotal (groups : Nat) : Nat :=
  4 * groups

/-- Affected children of a carrier by affected cross, in `pairs`
pairs of children. -/
def testCrossAffected (pairs : Nat) : Nat :=
  1 * pairs

/-- Carrier children of a carrier by affected cross, in `pairs`
pairs of children. -/
def testCrossCarrier (pairs : Nat) : Nat :=
  1 * pairs

/-- Affected children of an affected by clear cross, in `groups`
groups of 4: none. -/
def clearCrossAffected (_groups : Nat) : Nat :=
  0

/-- Carrier children of an affected by clear cross, in `groups`
groups of 4: all of them. -/
def clearCrossCarrier (groups : Nat) : Nat :=
  4 * groups

theorem pedigree_outcome_sum (groups : Nat) :
    pedigreeAffected groups + pedigreeCarrier groups +
      pedigreeClear groups = pedigreeTotal groups := by
  simp only [pedigreeAffected, pedigreeCarrier, pedigreeClear,
    pedigreeTotal]
  omega

theorem pedigree_unaffected_eq (groups : Nat) :
    pedigreeUnaffected groups =
      pedigreeCarrier groups + pedigreeClear groups := by
  simp only [pedigreeUnaffected, pedigreeCarrier, pedigreeClear]
  omega

theorem pedigree_affected_quarter (groups : Nat) :
    4 * pedigreeAffected groups = pedigreeTotal groups := by
  simp only [pedigreeAffected, pedigreeTotal]
  omega

theorem pedigree_one_group_counts :
    pedigreeAffected 1 = 1 ∧ pedigreeCarrier 1 = 2 ∧
    pedigreeClear 1 = 1 ∧ pedigreeUnaffected 1 = 3 := by
  decide

theorem testCross_sum (pairs : Nat) :
    testCrossAffected pairs + testCrossCarrier pairs = 2 * pairs := by
  simp only [testCrossAffected, testCrossCarrier]
  omega

theorem testCross_affected_half (pairs : Nat) :
    2 * testCrossAffected pairs =
      testCrossAffected pairs + testCrossCarrier pairs := by
  simp only [testCrossAffected, testCrossCarrier]
  omega

theorem clearCross_no_affected (groups : Nat) :
    clearCrossAffected groups = 0 := rfl

theorem clearCross_all_carriers (groups : Nat) :
    clearCrossCarrier groups = pedigreeTotal groups := rfl

/-! ## Problem 28: Sex-linked inheritance pattern

For an X-linked recessive trait with a carrier mother and a normal
father, each group of 4 children, 2 sons and 2 daughters on
average, holds 1 affected son, 1 normal son, 1 carrier daughter,
and 1 normal daughter. No daughter is affected, so all affected
children are sons, half the sons are affected, and the affected
share of all children is one quarter. For an affected father and
a normal mother the pattern flips: every daughter is a carrier
and no son is affected, since sons get their X from their mother.
-/

/-- Affected sons of a carrier mother, in `groups` groups of 4
children. -/
def sexLinkedAffectedSons (groups : Nat) : Nat :=
  1 * groups

/-- Normal sons of a carrier mother, in `groups` groups of 4. -/
def sexLinkedNormalSons (groups : Nat) : Nat :=
  1 * groups

/-- Carrier daughters of a carrier mother, in `groups` groups
of 4. -/
def sexLinkedCarrierDaughters (groups : Nat) : Nat :=
  1 * groups

/-- Normal daughters of a carrier mother, in `groups` groups
of 4. -/
def sexLinkedNormalDaughters (groups : Nat) : Nat :=
  1 * groups

/-- Affected daughters of a carrier mother and a normal father,
in `groups` groups of 4: none. -/
def sexLinkedAffectedDaughters (_groups : Nat) : Nat :=
  0

/-- Total affected children in `groups` groups of 4. -/
def sexLinkedAffectedTotal (groups : Nat) : Nat :=
  1 * groups

/-- Total children in `groups` groups of 4. -/
def sexLinkedTotal (groups : Nat) : Nat :=
  4 * groups

/-- Carrier daughters of an affected father, in `pairs` pairs of
daughters: all of them. -/
def fatherCrossCarrierDaughters (pairs : Nat) : Nat :=
  2 * pairs

/-- Affected sons of an affected father and a normal mother, in
`pairs` pairs of sons: none. -/
def fatherCrossAffectedSons (_pairs : Nat) : Nat :=
  0

theorem sexLinked_outcome_sum (groups : Nat) :
    sexLinkedAffectedSons groups + sexLinkedNormalSons groups +
      sexLinkedCarrierDaughters groups +
      sexLinkedNormalDaughters groups = sexLinkedTotal groups := by
  simp only [sexLinkedAffectedSons, sexLinkedNormalSons,
    sexLinkedCarrierDaughters, sexLinkedNormalDaughters,
    sexLinkedTotal]
  omega

theorem sexLinked_affected_eq_sons (groups : Nat) :
    sexLinkedAffectedTotal groups =
      sexLinkedAffectedSons groups +
        sexLinkedAffectedDaughters groups := by
  simp only [sexLinkedAffectedTotal, sexLinkedAffectedSons,
    sexLinkedAffectedDaughters]
  omega

theorem sexLinked_half_sons_affected (groups : Nat) :
    2 * sexLinkedAffectedSons groups =
      sexLinkedAffectedSons groups + sexLinkedNormalSons groups := by
  simp only [sexLinkedAffectedSons, sexLinkedNormalSons]
  omega

theorem sexLinked_affected_quarter (groups : Nat) :
    4 * sexLinkedAffectedTotal groups = sexLinkedTotal groups := by
  simp only [sexLinkedAffectedTotal, sexLinkedTotal]
  omega

theorem sexLinked_one_group_counts :
    sexLinkedAffectedSons 1 = 1 ∧ sexLinkedNormalSons 1 = 1 ∧
    sexLinkedCarrierDaughters 1 = 1 ∧
    sexLinkedNormalDaughters 1 = 1 ∧
    sexLinkedAffectedDaughters 1 = 0 := by
  decide

theorem fatherCross_all_daughters_carriers (pairs : Nat) :
    fatherCrossCarrierDaughters pairs = 2 * pairs := rfl

theorem fatherCross_no_affected_sons (pairs : Nat) :
    fatherCrossAffectedSons pairs = 0 := rfl

/-! ## Problem 29: Polygenic trait bins

A polygenic trait is set by `n` loci acting additively. Each locus
contributes 0, 1, or 2 copies of the increasing allele, so the
total increasing allele count runs from 0 to `2 * n`, and the
trait falls into `2 * n + 1` bins, one per allele count. Adding a
locus adds 2 bins. Each locus has 3 genotypes, so `n` loci have
`3 ^ n` genotype combinations in total: 3 loci give 27 genotype
combinations and 7 trait bins, the classic textbook case.
-/

/-- The number of trait bins for `n` additive loci: one bin per
increasing allele count from 0 to `2 * n`. -/
def polyBins (n : Nat) : Nat :=
  2 * n + 1

/-- The largest increasing allele count for `n` loci. -/
def polyAlleleMax (n : Nat) : Nat :=
  2 * n

/-- The smallest increasing allele count: always 0. -/
def polyAlleleMin : Nat :=
  0

/-- The number of genotype combinations for `n` loci: 3 genotypes
per locus. -/
def polyGenotypeCombos (n : Nat) : Nat :=
  3 ^ n

theorem polyBins_eq_max_add_one (n : Nat) :
    polyBins n = polyAlleleMax n + 1 := rfl

theorem polyBins_succ (n : Nat) :
    polyBins (n + 1) = polyBins n + 2 := by
  simp only [polyBins]
  omega

theorem polyBins_zero : polyBins 0 = 1 := rfl

theorem polyBins_three : polyBins 3 = 7 := rfl

theorem polyAlleleMax_three : polyAlleleMax 3 = 6 := rfl

theorem polyAlleleMin_eq : polyAlleleMin = 0 := rfl

theorem polyBins_pos (n : Nat) : 0 < polyBins n := by
  simp only [polyBins]
  omega

theorem polyGenotypeCombos_zero : polyGenotypeCombos 0 = 1 := rfl

theorem polyGenotypeCombos_succ (n : Nat) :
    polyGenotypeCombos (n + 1) = 3 * polyGenotypeCombos n := by
  simp only [polyGenotypeCombos]
  rw [Nat.pow_succ, Nat.mul_comm]

theorem polyGenotypeCombos_one : polyGenotypeCombos 1 = 3 := rfl

theorem polyGenotypeCombos_three : polyGenotypeCombos 3 = 27 := rfl

theorem poly_three_loci_case :
    polyBins 3 = 7 ∧ polyGenotypeCombos 3 = 27 ∧
    polyAlleleMax 3 = 6 := by
  decide

/-! ## Problem 30: Selection changes allele share

Selection gives copies of a favoured allele a higher fitness.
Recorded in counts: with `a` copies of the favoured allele, `b`
copies of the other allele, and fitness factor `f`, one round of
selection leaves `f * a` favoured copies and `b` other copies.
So the favoured count never falls when `f ≥ 1`, it grows strictly
when the fitness is at least 2 and any favoured copy exists, and
at fitness 2 the favoured to other odds exactly double: the
favoured share of the population rises.
-/

/-- Favoured allele copies after selection: fitness times the
starting favoured count. -/
def selFavoured (a f : Nat) : Nat :=
  f * a

/-- Other allele copies after selection: unchanged, fitness 1. -/
def selOther (b : Nat) : Nat :=
  b

/-- Total allele copies after selection. -/
def selTotal (a b f : Nat) : Nat :=
  selFavoured a f + selOther b

theorem selTotal_eq (a b f : Nat) :
    selTotal a b f = f * a + b := rfl

theorem selFavoured_double (a : Nat) :
    selFavoured a 2 = 2 * a := rfl

theorem selOther_eq (b : Nat) : selOther b = b := rfl

theorem sel_favoured_ge (a : Nat) {f : Nat} (hf : 1 ≤ f) :
    a ≤ selFavoured a f := by
  show a ≤ f * a
  calc a = 1 * a := (Nat.one_mul a).symm
    _ ≤ f * a := Nat.mul_le_mul_right a hf

theorem sel_favoured_strict (a f : Nat) (ha : 0 < a) (hf : 2 ≤ f) :
    a < selFavoured a f := by
  show a < f * a
  calc a < a + a := by omega
    _ = 2 * a := (Nat.two_mul a).symm
    _ ≤ f * a := Nat.mul_le_mul_right a hf

theorem sel_odds_double (a b : Nat) :
    selFavoured a 2 * selOther b = 2 * (a * b) := by
  simp only [selFavoured, selOther]
  rw [Nat.mul_assoc]

theorem sel_odds_increase (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    a * b < selFavoured a 2 * selOther b := by
  rw [sel_odds_double]
  have h : 0 < a * b := Nat.mul_pos ha hb
  omega

theorem sel_total_increases (a b : Nat) (ha : 0 < a) :
    a + b < selTotal a b 2 := by
  simp only [selTotal, selFavoured, selOther]
  omega

theorem sel_example :
    selFavoured 30 2 = 60 ∧ selTotal 30 70 2 = 130 := by
  decide

/-! ## Problem 31: Genetic drift in small populations

Genetic drift is the random change of an allele copy count in a
finite population. Recorded in counts for a population of `n`
copies: one drift step moves the favoured copy count up by one,
bounded by the population size, or down by one, bounded below by
zero. The endpoints are absorbing: a lost allele, count 0, cannot
drift down, and a fixed allele, count `n`, cannot drift up. Drift
also erodes heterozygosity: scaled by `2 * n`, the heterozygosity
after one generation is the old heterozygosity times `2 * n - 1`
instead of `2 * n`, so it never grows under drift alone.
-/

/-- Copy count after an upward drift step in a population of `n`:
one more copy, but never above the population size. -/
def driftUp (n k : Nat) : Nat :=
  Nat.min (k + 1) n

/-- Copy count after a downward drift step: one fewer copy, but
never below zero. -/
def driftDown (k : Nat) : Nat :=
  k - 1

/-- Heterozygosity after one drift generation, scaled by `2 * n`:
the starting heterozygosity times `2 * n - 1`. -/
def driftHeteroAfter (h n : Nat) : Nat :=
  h * (2 * n - 1)

/-- Heterozygosity before drift, on the same `2 * n` scale. -/
def driftHeteroBefore (h n : Nat) : Nat :=
  h * (2 * n)

theorem driftUp_le_population (n k : Nat) :
    driftUp n k ≤ n :=
  Nat.min_le_right (k + 1) n

theorem driftDown_le (k : Nat) : driftDown k ≤ k := by
  simp only [driftDown]
  omega

theorem driftUp_at_fixation (n : Nat) : driftUp n n = n := by
  simp [driftUp]

theorem driftDown_at_loss : driftDown 0 = 0 := rfl

theorem driftUp_zero_population : driftUp 0 0 = 0 := rfl

theorem driftUp_example : driftUp 10 3 = 4 := rfl

theorem driftDown_example : driftDown 3 = 2 := rfl

theorem drift_hetero_le (h n : Nat) :
    driftHeteroAfter h n ≤ driftHeteroBefore h n := by
  simp only [driftHeteroAfter, driftHeteroBefore]
  apply Nat.mul_le_mul_left
  omega

theorem drift_hetero_example :
    driftHeteroAfter 10 5 = 90 ∧ driftHeteroBefore 10 5 = 100 := by
  decide

/-! ## Problem 32: Mutation-selection balance

Mutation adds copies of a deleterious allele and selection removes
them. The copy count next generation is the current count plus the
mutation gain minus the selection loss, so the count is fixed
exactly at the balance point where the gain equals the loss, it
grows when mutation gains more than selection removes, and it
falls when selection removes more. At the textbook balance the
equilibrium count is the mutation input divided by the selection
strength, recorded here in whole copies: when the mutation input
is `s * k`, the balance count is exactly `k`.
-/

/-- Allele copies next generation: current copies plus the
mutation gain minus the selection loss. -/
def mutSelNext (m gain loss : Nat) : Nat :=
  m + gain - loss

/-- The balance allele count for mutation input `mu` and
selection strength `s`: `mu` divided by `s`. -/
def balanceAlleleCount (mu s : Nat) : Nat :=
  mu / s

theorem mutSelNext_at_balance (m gain : Nat) :
    mutSelNext m gain gain = m := by
  simp only [mutSelNext]
  omega

theorem mutSelNext_grows (m gain loss : Nat)
    (h : loss < gain) (hl : loss ≤ m + gain) :
    m < mutSelNext m gain loss := by
  simp only [mutSelNext]
  omega

theorem mutSelNext_falls (m gain loss : Nat)
    (h : gain < loss) (hl : loss ≤ m + gain) :
    mutSelNext m gain loss < m := by
  simp only [mutSelNext]
  omega

theorem balanceAlleleCount_exact (s k : Nat) (hs : 0 < s) :
    balanceAlleleCount (s * k) s = k := by
  simp only [balanceAlleleCount]
  exact Nat.mul_div_cancel_left k hs

theorem balanceAlleleCount_example :
    balanceAlleleCount 20 10 = 2 := rfl

theorem balance_selection_loss (s k : Nat) (hs : 0 < s) :
    s * balanceAlleleCount (s * k) s = s * k := by
  rw [balanceAlleleCount_exact s k hs]

theorem mutSelNext_example : mutSelNext 5 3 3 = 5 := rfl

/-! ## Problem 33: Phylogenetic tree parsimony

A phylogenetic tree here is a rooted binary tree whose nodes and
leaves carry a character state. The parsimony score of a labelled
tree is the number of edges along which the state changes: a leaf
scores 0, and an internal node adds 1 for each child whose root
state differs from its own, plus the scores of the two subtrees.
A tree whose states never change scores 0, and each state change
on an edge adds exactly 1 to the score, so the most parsimonious
labelling is the one with the smallest score.
-/

inductive PhyloTree where
  | leaf (state : Nat)
  | node (state : Nat) (left right : PhyloTree)
  deriving DecidableEq, Repr

/-- The state at the root of a labelled tree. -/
def rootState : PhyloTree → Nat
  | .leaf s => s
  | .node s _ _ => s

/-- The parsimony score: the number of state changes along the
edges of the tree. -/
def parsimonyScore : PhyloTree → Nat
  | .leaf _ => 0
  | .node s l r =>
    (if rootState l = s then 0 else 1) +
    (if rootState r = s then 0 else 1) +
    parsimonyScore l + parsimonyScore r

theorem rootState_leaf (s : Nat) :
    rootState (.leaf s) = s := rfl

theorem rootState_node (s : Nat) (l r : PhyloTree) :
    rootState (.node s l r) = s := rfl

theorem parsimony_leaf (s : Nat) :
    parsimonyScore (.leaf s) = 0 := rfl

theorem parsimony_matching_children (s : Nat) (l r : PhyloTree)
    (hl : rootState l = s) (hr : rootState r = s) :
    parsimonyScore (.node s l r) =
      parsimonyScore l + parsimonyScore r := by
  simp [parsimonyScore, hl, hr]

theorem parsimony_uniform_cherry :
    parsimonyScore (.node 0 (.leaf 0) (.leaf 0)) = 0 := rfl

theorem parsimony_one_change :
    parsimonyScore (.node 0 (.leaf 0) (.leaf 1)) = 1 := rfl

theorem parsimony_two_changes :
    parsimonyScore (.node 0 (.leaf 1) (.leaf 2)) = 2 := rfl

theorem parsimony_nested_example :
    parsimonyScore
      (.node 0 (.node 1 (.leaf 1) (.leaf 1)) (.leaf 0)) = 1 := rfl

theorem parsimony_ge_left (s : Nat) (l r : PhyloTree) :
    parsimonyScore l ≤ parsimonyScore (.node s l r) := by
  simp only [parsimonyScore]
  omega

theorem parsimony_ge_right (s : Nat) (l r : PhyloTree) :
    parsimonyScore r ≤ parsimonyScore (.node s l r) := by
  simp only [parsimonyScore]
  omega

/-! ## Problem 34: Molecular clock distance

The molecular clock says that differences between two lineages
accumulate at a steady rate after they split from a common
ancestor. If each lineage gains differences at `rate` per unit
time and the lineages split `time` units ago, each lineage has
gained `rate * time` differences, so the total distance between
the two lineages is twice that: `2 * rate * time`. The distance
is zero at the split itself, it grows with the time since the
split, and it adds over consecutive time intervals.
-/

/-- Differences gained by one lineage since the split: the rate
times the time since divergence. -/
def lineageDivergence (rate time : Nat) : Nat :=
  rate * time

/-- Molecular clock distance between two lineages: the sum of the
differences gained by both lineages since the split. -/
def clockDistance (rate time : Nat) : Nat :=
  2 * rate * time

theorem clockDistance_eq_two_lineages (rate time : Nat) :
    clockDistance rate time =
      lineageDivergence rate time + lineageDivergence rate time := by
  simp only [clockDistance, lineageDivergence]
  rw [← Nat.two_mul (rate * time), Nat.mul_assoc]

theorem clockDistance_zero_time (rate : Nat) :
    clockDistance rate 0 = 0 := by
  simp [clockDistance]

theorem clockDistance_zero_rate (time : Nat) :
    clockDistance 0 time = 0 := by
  simp [clockDistance]

theorem lineageDivergence_example :
    lineageDivergence 3 10 = 30 := rfl

theorem clockDistance_example : clockDistance 3 10 = 60 := rfl

theorem clockDistance_mono_time (rate : Nat) {a b : Nat}
    (h : a ≤ b) :
    clockDistance rate a ≤ clockDistance rate b := by
  simp only [clockDistance]
  exact Nat.mul_le_mul_left (2 * rate) h

theorem clockDistance_add_time (rate a b : Nat) :
    clockDistance rate (a + b) =
      clockDistance rate a + clockDistance rate b := by
  simp only [clockDistance, Nat.mul_add]

theorem clockDistance_double_time (rate time : Nat) :
    clockDistance rate (2 * time) = 2 * clockDistance rate time := by
  simp only [clockDistance]
  ac_rfl

/-! ## Problem 35: Speciation by isolation

When two populations are geographically isolated, gene flow
between them stops and genetic differences accumulate freely.
Recorded in counts: an isolated population pair gains `perGen`
differences per generation, so after `gens` generations the
divergence is `gens * perGen`. Speciation is reached once the
divergence reaches the reproductive isolation threshold: no
divergence means no speciation, divergence grows with the number
of isolated generations, and enough generations of isolation
always reach any fixed threshold when differences keep arising.
-/

/-- Gene flow between two populations: zero when they are
isolated, the recorded flow otherwise. -/
def effectiveGeneFlow (isolated : Bool) (flow : Nat) : Nat :=
  if isolated then 0 else flow

/-- Divergence accumulated after `gens` generations of isolation
at `perGen` new differences per generation. -/
def isolationDivergence (gens perGen : Nat) : Nat :=
  gens * perGen

/-- Speciation is reached when the accumulated divergence is at
least the reproductive isolation threshold. -/
def IsSpeciated (gens perGen threshold : Nat) : Prop :=
  threshold ≤ isolationDivergence gens perGen

theorem effectiveGeneFlow_isolated (flow : Nat) :
    effectiveGeneFlow true flow = 0 := rfl

theorem effectiveGeneFlow_connected (flow : Nat) :
    effectiveGeneFlow false flow = flow := rfl

theorem isolationDivergence_zero : isolationDivergence 0 5 = 0 := rfl

theorem isolationDivergence_one (perGen : Nat) :
    isolationDivergence 1 perGen = perGen := by
  simp [isolationDivergence]

theorem isolationDivergence_succ (gens perGen : Nat) :
    isolationDivergence (gens + 1) perGen =
      isolationDivergence gens perGen + perGen := by
  simp only [isolationDivergence, Nat.add_mul, Nat.one_mul]

theorem not_speciated_at_split (perGen threshold : Nat)
    (h : 0 < threshold) :
    ¬ IsSpeciated 0 perGen threshold := by
  simp only [IsSpeciated, isolationDivergence, Nat.zero_mul]
  omega

theorem speciated_at_threshold :
    IsSpeciated 5 4 20 :=
  show (20 : Nat) ≤ 20 from Nat.le_refl 20

theorem speciated_example : IsSpeciated 10 3 25 :=
  show (25 : Nat) ≤ 30 from by decide

theorem speciation_mono_gens (perGen threshold : Nat) {a b : Nat}
    (h : a ≤ b) (ha : IsSpeciated a perGen threshold) :
    IsSpeciated b perGen threshold := by
  simp only [IsSpeciated, isolationDivergence] at ha ⊢
  calc threshold ≤ a * perGen := ha
    _ ≤ b * perGen := Nat.mul_le_mul_right perGen h

theorem speciation_eventually (perGen threshold : Nat)
    (h : 0 < perGen) :
    IsSpeciated threshold perGen threshold := by
  simp only [IsSpeciated, isolationDivergence]
  calc threshold = threshold * 1 := (Nat.mul_one threshold).symm
    _ ≤ threshold * perGen := Nat.mul_le_mul_left threshold h

/-! ## Problem 36: Fitness landscape peaks

A fitness landscape assigns a fitness to each genotype. A
genotype sits at a local peak when its fitness is at least the
fitness of each neighbouring genotype: no single step to a
neighbour improves fitness. A flat landscape, where every
genotype has the same fitness, makes every genotype a local
peak, and a peak value is an upper bound for its two neighbours.
The recorded example landscape has fitness values 1, 4, 2, 5, 3
at genotypes 0 to 4 and 3 beyond, so genotypes 1 and 3 are local
peaks and genotype 2, sitting in the valley between them, is not.
-/

/-- A centre fitness is a local peak over its two neighbours
when it is at least each neighbour's fitness. -/
def isLocalPeak (left centre right : Nat) : Prop :=
  left ≤ centre ∧ right ≤ centre

/-- A genotype is at a local peak of landscape `f` when its
fitness is a local peak over its two neighbours' fitnesses. -/
def peakAt (f : Nat → Nat) (g : Nat) : Prop :=
  isLocalPeak (f (g - 1)) (f g) (f (g + 1))

/-- The recorded example fitness landscape. -/
def landscapeFitness (g : Nat) : Nat :=
  if g = 0 then 1
  else if g = 1 then 4
  else if g = 2 then 2
  else if g = 3 then 5
  else 3

theorem isLocalPeak_flat (v : Nat) : isLocalPeak v v v :=
  ⟨Nat.le_refl v, Nat.le_refl v⟩

theorem isLocalPeak_left_le (left centre right : Nat)
    (h : isLocalPeak left centre right) : left ≤ centre :=
  h.1

theorem isLocalPeak_right_le (left centre right : Nat)
    (h : isLocalPeak left centre right) : right ≤ centre :=
  h.2

theorem isLocalPeak_symm (left centre right : Nat)
    (h : isLocalPeak left centre right) :
    isLocalPeak right centre left :=
  ⟨h.2, h.1⟩

theorem landscapeFitness_values :
    landscapeFitness 0 = 1 ∧ landscapeFitness 1 = 4 ∧
    landscapeFitness 2 = 2 ∧ landscapeFitness 3 = 5 ∧
    landscapeFitness 4 = 3 := by
  decide

theorem landscape_peak_at_one : peakAt landscapeFitness 1 :=
  show (1 : Nat) ≤ 4 ∧ (2 : Nat) ≤ 4 from ⟨by decide, by decide⟩

theorem landscape_peak_at_three : peakAt landscapeFitness 3 :=
  show (2 : Nat) ≤ 5 ∧ (3 : Nat) ≤ 5 from ⟨by decide, by decide⟩

theorem landscape_not_peak_at_two :
    ¬ peakAt landscapeFitness 2 := by
  show ¬ ((4 : Nat) ≤ 2 ∧ (5 : Nat) ≤ 2)
  intro h
  exact absurd h.1 (by decide)

theorem landscape_peak_three_is_highest_neighbourhood :
    landscapeFitness 2 ≤ landscapeFitness 3 ∧
    landscapeFitness 4 ≤ landscapeFitness 3 := by
  decide

/-! ## Problem 37: Bacterial growth doubling

A bacterial population doubles in every generation: starting
from `initial` cells, after one generation there are twice as
many, and after `gens` generations there are
`initial * 2 ^ gens` cells. So no generations means no growth,
each extra generation doubles the count, the count never falls
below the starting count, and growth over two consecutive spans
of generations is the growth over the first span followed by
growth over the second. The number of generations elapsed in a
span of time is the time divided by the doubling time.
-/

/-- The number of bacteria after `gens` doublings, starting from
`initial` cells. -/
def bacteriaCount (initial gens : Nat) : Nat :=
  initial * 2 ^ gens

/-- The number of generations elapsed in `time` units when each
generation takes `doublingTime` units. -/
def generationsElapsed (time doublingTime : Nat) : Nat :=
  time / doublingTime

theorem bacteriaCount_zero_gens (initial : Nat) :
    bacteriaCount initial 0 = initial := by
  simp [bacteriaCount]

theorem bacteriaCount_one_gen (initial : Nat) :
    bacteriaCount initial 1 = 2 * initial := by
  simp [bacteriaCount]
  omega

theorem bacteriaCount_succ (initial gens : Nat) :
    bacteriaCount initial (gens + 1) =
      2 * bacteriaCount initial gens := by
  simp only [bacteriaCount, Nat.pow_succ]
  ac_rfl

theorem bacteriaCount_example : bacteriaCount 100 3 = 800 := rfl

theorem bacteriaCount_ge_initial (initial gens : Nat) :
    initial ≤ bacteriaCount initial gens := by
  simp only [bacteriaCount]
  calc initial = initial * 1 := (Nat.mul_one initial).symm
    _ ≤ initial * 2 ^ gens :=
        Nat.mul_le_mul_left initial (Nat.one_le_two_pow)

theorem bacteriaCount_add_gens (initial a b : Nat) :
    bacteriaCount initial (a + b) =
      bacteriaCount (bacteriaCount initial a) b := by
  simp only [bacteriaCount, Nat.pow_add, Nat.mul_assoc]

theorem generationsElapsed_example :
    generationsElapsed 60 20 = 3 := rfl

theorem bacteriaCount_after_time :
    bacteriaCount 50 (generationsElapsed 60 20) = 400 := rfl

/-! ## Problem 38: Virus replication cycle order

A virus replication cycle runs through five stages in a fixed
order: attachment to a host cell, then entry into the cell, then
replication of the viral genome, then assembly of new virus
particles, and then release from the cell, after which the cycle
starts again with attachment. Each stage has an index in this
order, from 0 for attachment to 4 for release, and the next stage
after release is attachment again, so applying the next stage
step five times returns to the start.
-/

inductive VirusStage where
  | attachment | entry | replication | assembly | release
  deriving DecidableEq, Repr

/-- The index of a stage in the virus replication cycle order. -/
def virusStageIndex : VirusStage → Nat
  | .attachment => 0
  | .entry => 1
  | .replication => 2
  | .assembly => 3
  | .release => 4

/-- The next stage in the virus replication cycle. -/
def nextVirusStage : VirusStage → VirusStage
  | .attachment => .entry
  | .entry => .replication
  | .replication => .assembly
  | .assembly => .release
  | .release => .attachment

/-- The number of stages in the virus replication cycle. -/
def virusStageCount : Nat := 5

theorem nextVirusStage_attachment :
    nextVirusStage .attachment = .entry := rfl

theorem nextVirusStage_entry :
    nextVirusStage .entry = .replication := rfl

theorem nextVirusStage_replication :
    nextVirusStage .replication = .assembly := rfl

theorem nextVirusStage_assembly :
    nextVirusStage .assembly = .release := rfl

theorem nextVirusStage_release :
    nextVirusStage .release = .attachment := rfl

theorem virusStageIndex_order :
    virusStageIndex .attachment < virusStageIndex .entry ∧
    virusStageIndex .entry < virusStageIndex .replication ∧
    virusStageIndex .replication < virusStageIndex .assembly ∧
    virusStageIndex .assembly < virusStageIndex .release := by
  decide

theorem nextVirusStage_index_mod (s : VirusStage) :
    virusStageIndex (nextVirusStage s) =
      (virusStageIndex s + 1) % virusStageCount := by
  cases s <;> rfl

theorem nextVirusStage_cycle_five (s : VirusStage) :
    nextVirusStage (nextVirusStage (nextVirusStage
      (nextVirusStage (nextVirusStage s)))) = s := by
  cases s <;> rfl

theorem virusStageCount_eq : virusStageCount = 5 := rfl

/-! ## Problem 39: Antibody and antigen binding count

Each antibody in this recorded schema has 2 antigen binding
sites, one at the tip of each arm, so `a` antibodies have
`2 * a` binding sites in total. An antigen is bound only at a
free binding site, and each site binds at most one antigen at
a time, so with `a` antibodies and `n` antigens the number
bound is the smaller of `2 * a` and `n`: binding never exceeds
the site count, never exceeds the antigen count, and every
antigen is bound when there are at least as many sites as
antigens.
-/

/-- The binding sites per antibody: one at each arm tip. -/
def bindingSitesPerAntibody : Nat := 2

/-- The total antigen binding sites for `a` antibodies. -/
def totalBindingSites (a : Nat) : Nat :=
  bindingSitesPerAntibody * a

/-- The number of antigens bound, given `a` antibodies and
`n` available antigens. -/
def boundAntigens (a n : Nat) : Nat :=
  Nat.min (totalBindingSites a) n

theorem totalBindingSites_eq (a : Nat) :
    totalBindingSites a = 2 * a := rfl

theorem totalBindingSites_zero : totalBindingSites 0 = 0 := rfl

theorem totalBindingSites_one : totalBindingSites 1 = 2 := rfl

theorem totalBindingSites_three : totalBindingSites 3 = 6 := rfl

theorem totalBindingSites_add (a b : Nat) :
    totalBindingSites (a + b) =
      totalBindingSites a + totalBindingSites b := by
  simp only [totalBindingSites, bindingSitesPerAntibody, Nat.mul_add]

theorem boundAntigens_le_sites (a n : Nat) :
    boundAntigens a n ≤ totalBindingSites a :=
  Nat.min_le_left _ _

theorem boundAntigens_le_antigens (a n : Nat) :
    boundAntigens a n ≤ n :=
  Nat.min_le_right _ _

theorem boundAntigens_eq_antigens (a n : Nat)
    (h : n ≤ totalBindingSites a) :
    boundAntigens a n = n :=
  Nat.min_eq_right h

theorem boundAntigens_saturated (a n : Nat)
    (h : totalBindingSites a ≤ n) :
    boundAntigens a n = totalBindingSites a :=
  Nat.min_eq_left h

theorem boundAntigens_example : boundAntigens 3 10 = 6 := rfl

theorem boundAntigens_no_antigen (a : Nat) :
    boundAntigens a 0 = 0 := by
  simp [boundAntigens]

/-! ## Problem 40: Immune memory response speed

After a first exposure the immune system keeps memory cells, so
a second exposure is answered faster and more strongly. In this
recorded textbook account the primary response has a lag of 7
days before antibody appears and the secondary, memory response
has a lag of 2 days, so the memory response starts 5 days sooner.
The peak antibody level of the secondary response is also 10
times the primary peak for the same recorded unit, so it is
never below the primary peak and it grows strictly whenever the
primary peak is positive.
-/

/-- Lag in days before the primary response produces antibody. -/
def primaryLagDays : Nat := 7

/-- Lag in days before the secondary, memory response produces
antibody. -/
def secondaryLagDays : Nat := 2

/-- Peak antibody level of the secondary response, for a primary
peak of `units`: ten times the primary peak. -/
def secondaryPeak (units : Nat) : Nat :=
  10 * units

/-- Peak antibody level of the primary response, in the same
recorded units. -/
def primaryPeak (units : Nat) : Nat :=
  units

theorem secondaryLag_lt_primary :
    secondaryLagDays < primaryLagDays := by
  decide

theorem lag_saved_by_memory :
    primaryLagDays - secondaryLagDays = 5 := rfl

theorem primaryLagDays_eq : primaryLagDays = 7 := rfl

theorem secondaryLagDays_eq : secondaryLagDays = 2 := rfl

theorem secondaryPeak_eq (units : Nat) :
    secondaryPeak units = 10 * primaryPeak units := rfl

theorem secondaryPeak_ge_primary (units : Nat) :
    primaryPeak units ≤ secondaryPeak units := by
  simp only [primaryPeak, secondaryPeak]
  omega

theorem secondaryPeak_strict (units : Nat) (h : 0 < units) :
    primaryPeak units < secondaryPeak units := by
  simp only [primaryPeak, secondaryPeak]
  omega

theorem secondaryPeak_zero : secondaryPeak 0 = 0 := rfl

theorem secondaryPeak_example : secondaryPeak 5 = 50 := rfl

theorem secondaryPeak_add (a b : Nat) :
    secondaryPeak (a + b) = secondaryPeak a + secondaryPeak b := by
  simp only [secondaryPeak, Nat.mul_add]

/-! ## Problem 41: Antibiotic resistance spread

Under antibiotic treatment, sensitive bacteria are killed while
resistant bacteria keep dividing. Recorded in counts over
`gens` generations of treatment: the resistant count doubles
each generation, so it is `initial * 2 ^ gens`, while the
sensitive count halves each generation, so it is
`initial / 2 ^ gens`. So the resistant count never falls below
its starting count, the sensitive count never rises above its
starting count, and a resistant population that starts equal to
a sensitive one overtakes it after any positive number of
treatment generations when the starting count is large enough
to survive the first halving, as the recorded example shows.
-/

/-- Resistant bacteria after `gens` generations under treatment,
starting from `initial` resistant cells: doubling each
generation. -/
def resistantAfter (initial gens : Nat) : Nat :=
  initial * 2 ^ gens

/-- Sensitive bacteria after `gens` generations under treatment,
starting from `initial` sensitive cells: halving each
generation. -/
def sensitiveAfter (initial gens : Nat) : Nat :=
  initial / 2 ^ gens

theorem resistantAfter_zero_gens (initial : Nat) :
    resistantAfter initial 0 = initial := by
  simp [resistantAfter]

theorem resistantAfter_one_gen (initial : Nat) :
    resistantAfter initial 1 = 2 * initial := by
  simp [resistantAfter]
  omega

theorem resistantAfter_succ (initial gens : Nat) :
    resistantAfter initial (gens + 1) =
      2 * resistantAfter initial gens := by
  simp only [resistantAfter, Nat.pow_succ]
  ac_rfl

theorem resistantAfter_ge_initial (initial gens : Nat) :
    initial ≤ resistantAfter initial gens := by
  simp only [resistantAfter]
  calc initial = initial * 1 := (Nat.mul_one initial).symm
    _ ≤ initial * 2 ^ gens :=
        Nat.mul_le_mul_left initial (Nat.one_le_two_pow)

theorem sensitiveAfter_le_initial (initial gens : Nat) :
    sensitiveAfter initial gens ≤ initial :=
  Nat.div_le_self initial _

theorem sensitiveAfter_zero_gens (initial : Nat) :
    sensitiveAfter initial 0 = initial := by
  simp [sensitiveAfter]

theorem sensitiveAfter_example : sensitiveAfter 800 3 = 100 := rfl

theorem resistantAfter_example : resistantAfter 100 3 = 800 := rfl

theorem resistant_overtakes_sensitive_example :
    sensitiveAfter 800 3 < resistantAfter 100 3 := by
  decide

theorem resistantAfter_add_gens (initial a b : Nat) :
    resistantAfter initial (a + b) =
      resistantAfter (resistantAfter initial a) b := by
  simp only [resistantAfter, Nat.pow_add, Nat.mul_assoc]

/-! ## Problem 42: Phage lysis timing

A bacteriophage infects a cell, stays inside for a latent period
while new phages are assembled, and then lyses the cell, releasing
a burst of new phages. In this recorded account the latent period
is 30 minutes, so a cell infected at time `start` lyses at
`start + 30`, and the burst size is 100 phages per infected cell,
so `cells` infected cells release `100 * cells` phages in total.
A later infection therefore lyses later, by exactly the same
amount, and the released phage count grows with the cell count.
-/

/-- The latent period of the phage, in minutes. -/
def latentPeriod : Nat := 30

/-- The burst size: phages released by one infected cell. -/
def burstSize : Nat := 100

/-- The lysis time for a cell infected at minute `start`. -/
def lysisTime (start : Nat) : Nat :=
  start + latentPeriod

/-- The total phages released when `cells` infected cells lyse. -/
def phagesReleased (cells : Nat) : Nat :=
  cells * burstSize

theorem latentPeriod_eq : latentPeriod = 30 := rfl

theorem burstSize_eq : burstSize = 100 := rfl

theorem lysisTime_eq (start : Nat) :
    lysisTime start = start + 30 := rfl

theorem lysisTime_zero : lysisTime 0 = 30 := rfl

theorem lysisTime_example : lysisTime 10 = 40 := rfl

theorem lysisTime_mono {a b : Nat} (h : a ≤ b) :
    lysisTime a ≤ lysisTime b := by
  simp only [lysisTime]
  omega

theorem lysisTime_strict_mono {a b : Nat} (h : a < b) :
    lysisTime a < lysisTime b := by
  simp only [lysisTime]
  omega

theorem lysisTime_iff (start target : Nat) :
    lysisTime start = target ↔ target = start + 30 := by
  simp only [lysisTime, latentPeriod]
  constructor <;> intro h <;> omega

theorem phagesReleased_zero : phagesReleased 0 = 0 := rfl

theorem phagesReleased_one : phagesReleased 1 = 100 := rfl

theorem phagesReleased_example : phagesReleased 3 = 300 := rfl

theorem phagesReleased_add (a b : Nat) :
    phagesReleased (a + b) = phagesReleased a + phagesReleased b := by
  simp only [phagesReleased, Nat.add_mul]

theorem phagesReleased_mono {a b : Nat} (h : a ≤ b) :
    phagesReleased a ≤ phagesReleased b :=
  Nat.mul_le_mul_right burstSize h

/-! ## Problem 43: Biofilm growth layers

A biofilm grows layer by layer on a surface. Recorded in layers:
a biofilm that starts with `initial` layers and adds `growth`
new layers each day has `initial + growth * days` layers after
`days` days. So after no days it has its starting layers, each
extra day adds exactly `growth` more layers, the layer count
never falls as days pass when the growth is positive in the
sense that more days give at least as many layers, and counts
for two periods in a row add up to the count for the combined
period.
-/

/-- The layer count after `days` days, starting from `initial`
layers and adding `growth` layers per day. -/
def biofilmLayers (initial growth days : Nat) : Nat :=
  initial + growth * days

theorem biofilmLayers_zero_days (initial growth : Nat) :
    biofilmLayers initial growth 0 = initial := by
  simp [biofilmLayers]

theorem biofilmLayers_one_day (initial growth : Nat) :
    biofilmLayers initial growth 1 = initial + growth := by
  simp [biofilmLayers]

theorem biofilmLayers_succ (initial growth days : Nat) :
    biofilmLayers initial growth (days + 1) =
      biofilmLayers initial growth days + growth := by
  simp only [biofilmLayers, Nat.mul_succ]
  omega

theorem biofilmLayers_example : biofilmLayers 2 3 4 = 14 := rfl

theorem biofilmLayers_mono_days (initial growth : Nat)
    {a b : Nat} (h : a ≤ b) :
    biofilmLayers initial growth a ≤
      biofilmLayers initial growth b := by
  simp only [biofilmLayers]
  have h1 : growth * a ≤ growth * b :=
    Nat.mul_le_mul_left growth h
  omega

theorem biofilmLayers_mono_initial {a b : Nat} (growth days : Nat)
    (h : a ≤ b) :
    biofilmLayers a growth days ≤ biofilmLayers b growth days := by
  simp only [biofilmLayers]
  omega

theorem biofilmLayers_add_days (initial growth a b : Nat) :
    biofilmLayers initial growth (a + b) =
      biofilmLayers (biofilmLayers initial growth a) growth b := by
  simp only [biofilmLayers, Nat.mul_add]
  omega

theorem biofilmLayers_ge_initial (initial growth days : Nat) :
    initial ≤ biofilmLayers initial growth days := by
  simp only [biofilmLayers]
  omega

/-! ## Problem 44: Gene network motif count

In a gene network with `n` genes, a directed regulatory edge can
run from any gene to any different gene, so there are
`n * (n - 1)` possible directed edges. A feed forward loop is a
three gene motif: a regulator gene acting on a second gene and
on a target gene, with the second gene also acting on the
target. Choosing the three distinct genes in order gives
`n * (n - 1) * (n - 2)` feed forward loops in a complete network.
So 3 genes give 6 loops, 4 genes give 24 loops, and fewer than
3 genes give no loops at all. Both counts grow as genes are added.
-/

/-- The possible directed edges in a network of `n` genes: each
gene can regulate each different gene. -/
def directedEdges (n : Nat) : Nat :=
  n * (n - 1)

/-- The feed forward loops in a complete network of `n` genes:
ordered choices of three distinct genes. -/
def feedForwardLoops (n : Nat) : Nat :=
  n * (n - 1) * (n - 2)

theorem directedEdges_zero : directedEdges 0 = 0 := rfl

theorem directedEdges_one : directedEdges 1 = 0 := rfl

theorem directedEdges_three : directedEdges 3 = 6 := rfl

theorem directedEdges_four : directedEdges 4 = 12 := rfl

theorem directedEdges_mono {a b : Nat} (h : a ≤ b) :
    directedEdges a ≤ directedEdges b := by
  simp only [directedEdges]
  have h1 : a - 1 ≤ b - 1 := by omega
  calc a * (a - 1) ≤ a * (b - 1) :=
        Nat.mul_le_mul_left a h1
    _ ≤ b * (b - 1) := Nat.mul_le_mul_right (b - 1) h

theorem feedForwardLoops_zero : feedForwardLoops 0 = 0 := rfl

theorem feedForwardLoops_two : feedForwardLoops 2 = 0 := rfl

theorem feedForwardLoops_three : feedForwardLoops 3 = 6 := rfl

theorem feedForwardLoops_four : feedForwardLoops 4 = 24 := rfl

theorem feedForwardLoops_mono {a b : Nat} (h : a ≤ b) :
    feedForwardLoops a ≤ feedForwardLoops b := by
  simp only [feedForwardLoops]
  have h1 : a - 1 ≤ b - 1 := by omega
  have h2 : a - 2 ≤ b - 2 := by omega
  calc a * (a - 1) * (a - 2) ≤ a * (a - 1) * (b - 2) :=
        Nat.mul_le_mul_left (a * (a - 1)) h2
    _ ≤ a * (b - 1) * (b - 2) := by
        have h3 : a * (a - 1) ≤ a * (b - 1) :=
          Nat.mul_le_mul_left a h1
        exact Nat.mul_le_mul_right (b - 2) h3
    _ ≤ b * (b - 1) * (b - 2) := by
        have h4 : a * (b - 1) ≤ b * (b - 1) :=
          Nat.mul_le_mul_right (b - 1) h
        exact Nat.mul_le_mul_right (b - 2) h4

theorem feedForwardLoops_le_edges_cube (n : Nat) :
    feedForwardLoops n ≤ directedEdges n * n := by
  simp only [feedForwardLoops, directedEdges]
  have h1 : n - 2 ≤ n := by omega
  calc n * (n - 1) * (n - 2) ≤ n * (n - 1) * n :=
        Nat.mul_le_mul_left (n * (n - 1)) h1

/-! ## Problem 45: Metabolic pathway flux balance

At a steady state a metabolic pathway balances: the total flux
in equals the total flux out, so the net flux is zero. Recorded
with two inflows and two outflows: the total in is their sum,
the total out is their sum, and the net flux, as an integer, is
the total in minus the total out. The pathway is balanced
exactly when the net flux is zero, a surplus gives a positive
net flux, and a deficit gives a negative net flux.
-/

/-- The total flux into a pathway from two inflows. -/
def fluxIn (a b : Nat) : Nat :=
  a + b

/-- The total flux out of a pathway through two outflows. -/
def fluxOut (a b : Nat) : Nat :=
  a + b

/-- The net flux of a pathway, as an integer: flux in minus
flux out. -/
def netFlux (inA inB outA outB : Nat) : Int :=
  (fluxIn inA inB : Int) - (fluxOut outA outB : Int)

/-- A pathway is balanced when its total flux in equals its
total flux out. -/
def fluxBalanced (inA inB outA outB : Nat) : Prop :=
  fluxIn inA inB = fluxOut outA outB

theorem fluxIn_eq (a b : Nat) : fluxIn a b = a + b := rfl

theorem fluxOut_eq (a b : Nat) : fluxOut a b = a + b := rfl

theorem fluxBalanced_example : fluxBalanced 3 4 5 2 := by
  simp [fluxBalanced, fluxIn, fluxOut]

theorem fluxBalanced_iff_netFlux_zero (inA inB outA outB : Nat) :
    fluxBalanced inA inB outA outB ↔
      netFlux inA inB outA outB = 0 := by
  simp only [fluxBalanced, netFlux, fluxIn, fluxOut]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem netFlux_balanced_example :
    netFlux 3 4 5 2 = 0 := rfl

theorem netFlux_surplus_example :
    netFlux 10 0 3 2 = 5 := rfl

theorem netFlux_deficit_example :
    netFlux 3 2 10 0 = -5 := rfl

theorem netFlux_pos_of_surplus (inA inB outA outB : Nat)
    (h : fluxOut outA outB < fluxIn inA inB) :
    0 < netFlux inA inB outA outB := by
  simp only [netFlux]
  omega

theorem netFlux_neg_of_deficit (inA inB outA outB : Nat)
    (h : fluxIn inA inB < fluxOut outA outB) :
    netFlux inA inB outA outB < 0 := by
  simp only [netFlux]
  omega

theorem fluxBalanced_add (inA inB outA outB extra : Nat)
    (h : fluxBalanced inA inB outA outB) :
    fluxBalanced (inA + extra) inB (outA + extra) outB := by
  simp only [fluxBalanced, fluxIn, fluxOut] at h ⊢
  omega

theorem netFlux_add_inflows (a b c outA outB : Nat) :
    netFlux (a + c) b outA outB =
      netFlux a b outA outB + (c : Int) := by
  simp only [netFlux, fluxIn, fluxOut]
  omega

/-! ## Problem 46: Feedback loop sign product

Each edge in a feedback loop has a sign: an activating edge is
positive and a repressing edge is negative. The sign of the whole
loop is the product of the edge signs, recorded here with a sign
enum and its multiplication table instead of integers. A loop
with an even count of repressing edges is positive, and a loop
with an odd count is negative: a negative loop is a negative
feedback loop, which stabilises, and a positive loop is a
positive feedback loop, which amplifies. The empty loop is
positive, and the sign of two loops joined in series is the
product of their signs.
-/

inductive LoopSign where
  | positive | negative
  deriving DecidableEq, Repr

/-- The product of two edge signs: positive times any sign is
that sign, and negative times negative is positive. -/
def signMul : LoopSign → LoopSign → LoopSign
  | .positive, s => s
  | .negative, .positive => .negative
  | .negative, .negative => .positive

/-- The sign of a whole feedback loop: the product of its edge
signs, with the empty loop positive. -/
def loopSign : List LoopSign → LoopSign
  | [] => .positive
  | s :: rest => signMul s (loopSign rest)

/-- A loop is a negative feedback loop when its sign is
negative. -/
def IsNegativeFeedback (edges : List LoopSign) : Prop :=
  loopSign edges = .negative

/-- A loop is a positive feedback loop when its sign is
positive. -/
def IsPositiveFeedback (edges : List LoopSign) : Prop :=
  loopSign edges = .positive

theorem signMul_positive_positive :
    signMul .positive .positive = .positive := rfl

theorem signMul_positive_negative :
    signMul .positive .negative = .negative := rfl

theorem signMul_negative_positive :
    signMul .negative .positive = .negative := rfl

theorem signMul_negative_negative :
    signMul .negative .negative = .positive := rfl

theorem signMul_positive_left (s : LoopSign) :
    signMul .positive s = s := rfl

theorem signMul_comm (a b : LoopSign) :
    signMul a b = signMul b a := by
  cases a <;> cases b <;> rfl

theorem signMul_assoc (a b c : LoopSign) :
    signMul (signMul a b) c = signMul a (signMul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem loopSign_empty : loopSign [] = .positive := rfl

theorem loopSign_single_negative :
    loopSign [.negative] = .negative := rfl

theorem loopSign_two_negatives :
    loopSign [.negative, .negative] = .positive := rfl

theorem loopSign_three_negatives :
    loopSign [.negative, .negative, .negative] = .negative := rfl

theorem loopSign_all_positive :
    loopSign [.positive, .positive, .positive] = .positive := rfl

theorem negativeFeedback_single_repressing :
    IsNegativeFeedback [.positive, .negative, .positive] := rfl

theorem positiveFeedback_two_repressing :
    IsPositiveFeedback [.negative, .positive, .negative] := rfl

theorem loopSign_append (l1 l2 : List LoopSign) :
    loopSign (l1 ++ l2) = signMul (loopSign l1) (loopSign l2) := by
  induction l1 with
  | nil => simp [loopSign, signMul_positive_left]
  | cons s rest ih =>
    simp only [List.cons_append, loopSign, ih, signMul_assoc]

/-! ## Problem 47: Repressilator oscillation

The repressilator is a ring of three genes, where each gene
represses the next one in the ring. Recorded in levels: the
state is the level triple of the three genes, and one step of
the ring rotates the levels, since each gene takes the level
set by the gene that represses it. Applying the step three
times returns to the starting state, so the ring has period 3
and never settles at a step: the gene with the highest level
cycles through the three genes in turn, one new gene per step.
-/

/-- One step of the repressilator ring: the level triple
rotates, each gene taking the level of the gene before it in
the ring. -/
def repressNext (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (s.2.2, s.1, s.2.1)

/-- The number of genes in the repressilator ring. -/
def repressGeneCount : Nat := 3

/-- The gene holding the highest level at a step of the cycle:
the step count modulo the three genes. -/
def repressHighGene (step : Nat) : Nat :=
  step % repressGeneCount

theorem repressGeneCount_eq : repressGeneCount = 3 := rfl

theorem repressNext_apply (a b c : Nat) :
    repressNext (a, b, c) = (c, a, b) := rfl

theorem repressNext_example :
    repressNext (3, 0, 0) = (0, 3, 0) := rfl

theorem repressNext_thrice (s : Nat × Nat × Nat) :
    repressNext (repressNext (repressNext s)) = s := by
  obtain ⟨a, b, c⟩ := s
  rfl

theorem repressHighGene_zero : repressHighGene 0 = 0 := rfl

theorem repressHighGene_one : repressHighGene 1 = 1 := rfl

theorem repressHighGene_two : repressHighGene 2 = 2 := rfl

theorem repressHighGene_period (step : Nat) :
    repressHighGene (step + 3) = repressHighGene step := by
  simp only [repressHighGene, repressGeneCount]
  omega

theorem repressHighGene_changes (step : Nat) :
    repressHighGene (step + 1) ≠ repressHighGene step := by
  simp only [repressHighGene, repressGeneCount]
  omega

theorem repressHighGene_three_distinct (step : Nat) :
    repressHighGene step ≠ repressHighGene (step + 1) ∧
    repressHighGene (step + 1) ≠ repressHighGene (step + 2) ∧
    repressHighGene step ≠ repressHighGene (step + 2) := by
  simp only [repressHighGene, repressGeneCount]
  omega

theorem repressHighGene_lt_three (step : Nat) :
    repressHighGene step < 3 := by
  simp only [repressHighGene, repressGeneCount]
  omega

/-! ## Problem 48: Metabolic rate scaling

Kleiber's law says the metabolic rate of an animal grows with
its body mass to the three quarters power: rate is proportional
to mass raised to 3/4. Recorded without fractions on a scale
set by a whole number `k`: a mass of `k ^ 4` mass units pairs
with a rate of `k ^ 3` rate units, and the pairing states the
law exactly, since the rate to the fourth power equals the mass
to the third power for every `k`. So doubling `k` multiplies
the mass by 16 and the rate by 8: the rate grows, but more
slowly than the mass.
-/

/-- The body mass on the Kleiber scale set by `k`: `k ^ 4`
mass units. -/
def kleiberMass (k : Nat) : Nat :=
  k ^ 4

/-- The metabolic rate on the Kleiber scale set by `k`:
`k ^ 3` rate units. -/
def kleiberRate (k : Nat) : Nat :=
  k ^ 3

theorem kleiberRate_zero : kleiberRate 0 = 0 := rfl

theorem kleiberMass_zero : kleiberMass 0 = 0 := rfl

theorem kleiberRate_one : kleiberRate 1 = 1 := rfl

theorem kleiberMass_one : kleiberMass 1 = 1 := rfl

theorem kleiber_example_two :
    kleiberRate 2 = 8 ∧ kleiberMass 2 = 16 := by
  decide

theorem kleiber_example_three :
    kleiberRate 3 = 27 ∧ kleiberMass 3 = 81 := by
  decide

theorem kleiber_law (k : Nat) :
    kleiberRate k ^ 4 = kleiberMass k ^ 3 := by
  simp only [kleiberRate, kleiberMass, ← Nat.pow_mul]

theorem kleiberRate_mono {a b : Nat} (h : a ≤ b) :
    kleiberRate a ≤ kleiberRate b :=
  Nat.pow_le_pow_left h 3

theorem kleiberMass_mono {a b : Nat} (h : a ≤ b) :
    kleiberMass a ≤ kleiberMass b :=
  Nat.pow_le_pow_left h 4

theorem kleiberRate_le_mass (k : Nat) (hk : 1 ≤ k) :
    kleiberRate k ≤ kleiberMass k := by
  simp only [kleiberRate, kleiberMass]
  exact Nat.pow_le_pow_right hk (by decide)

theorem kleiberRate_double (k : Nat) :
    kleiberRate (2 * k) = 8 * kleiberRate k := by
  show (2 * k) ^ 3 = 8 * k ^ 3
  rw [Nat.mul_pow]

theorem kleiberMass_double (k : Nat) :
    kleiberMass (2 * k) = 16 * kleiberMass k := by
  show (2 * k) ^ 4 = 16 * k ^ 4
  rw [Nat.mul_pow]

/-! ## Problem 49: Development pattern gradient

A morphogen spreads from a source in a developing tissue and
sets cell fates by its local concentration, which falls with
distance from the source. Recorded in whole units: at distance
`dist` from the source the concentration is the source level
minus `slope` units per step of distance, never below zero. So
the concentration at the source is the full source level, it
falls by exactly `slope` per step while it stays in range, it
never rises as distance grows, and past the end of the range it
is zero, so distant cells see no morphogen at all.
-/

/-- The morphogen concentration at distance `dist` from a
source of level `source`, falling by `slope` per step and
never below zero. -/
def morphogenConc (source slope dist : Nat) : Nat :=
  source - slope * dist

/-- The range of the gradient: the distance at which the
concentration reaches zero, the source level divided by the
slope. -/
def morphogenRange (source slope : Nat) : Nat :=
  source / slope

theorem morphogenConc_at_source (source slope : Nat) :
    morphogenConc source slope 0 = source := by
  simp [morphogenConc]

theorem morphogenConc_example :
    morphogenConc 100 10 3 = 70 := rfl

theorem morphogenConc_le_source (source slope dist : Nat) :
    morphogenConc source slope dist ≤ source :=
  Nat.sub_le source (slope * dist)

theorem morphogenConc_mono_dist (source slope : Nat)
    {a b : Nat} (h : a ≤ b) :
    morphogenConc source slope b ≤
      morphogenConc source slope a :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left slope h) source

theorem morphogenConc_step (source slope dist : Nat)
    (_h : slope * (dist + 1) ≤ source) :
    morphogenConc source slope (dist + 1) =
      morphogenConc source slope dist - slope := by
  simp only [morphogenConc, Nat.mul_succ]
  omega

theorem morphogenConc_zero_beyond (source slope dist : Nat)
    (h : source ≤ slope * dist) :
    morphogenConc source slope dist = 0 := by
  simp only [morphogenConc]
  omega

theorem morphogenConc_at_range_end :
    morphogenConc 100 10 10 = 0 := rfl

theorem morphogenConc_near_range_end :
    morphogenConc 100 10 9 = 10 := rfl

theorem morphogenRange_example :
    morphogenRange 100 10 = 10 := rfl

theorem morphogenConc_add_dist (source slope a b : Nat) :
    morphogenConc source slope (a + b) =
      morphogenConc (morphogenConc source slope a) slope b := by
  simp only [morphogenConc, Nat.mul_add]
  omega

/-! ## Problem 50: Cell differentiation tree

A cell differentiation tree records how cell types arise from a
stem cell by successive differentiation steps. Here the tree is
a rooted binary tree whose nodes carry a cell type code: a leaf
is a terminal, fully differentiated cell type with no recorded
children, and a branch node is an intermediate type with a left
and a right descendant subtree. The depth of the tree is the
longest chain of differentiation steps from the root to a leaf,
the leaf count is the number of terminal cell types, and the
node count is the total number of cell types in the tree. Every
tree has at least one terminal type, and the terminal types
never outnumber all the types in the tree.
-/

inductive DiffTree where
  | leaf (kind : Nat)
  | branch (kind : Nat) (left right : DiffTree)
  deriving DecidableEq, Repr

/-- The cell type code at the root of a differentiation tree. -/
def diffRootKind : DiffTree → Nat
  | .leaf k => k
  | .branch k _ _ => k

/-- The depth of a differentiation tree: the longest number of
differentiation steps from the root to a terminal type. -/
def diffDepth : DiffTree → Nat
  | .leaf _ => 0
  | .branch _ l r => 1 + Nat.max (diffDepth l) (diffDepth r)

/-- The number of terminal cell types in a differentiation tree. -/
def diffLeafCount : DiffTree → Nat
  | .leaf _ => 1
  | .branch _ l r => diffLeafCount l + diffLeafCount r

/-- The total number of cell types in a differentiation tree. -/
def diffNodeCount : DiffTree → Nat
  | .leaf _ => 1
  | .branch _ l r => 1 + diffNodeCount l + diffNodeCount r

/-- A recorded example: a stem type branching to one terminal
type and to an intermediate type that branches to two more
terminal types. -/
def diffExample : DiffTree :=
  .branch 0 (.leaf 1) (.branch 0 (.leaf 2) (.leaf 3))

theorem diffRootKind_leaf (k : Nat) :
    diffRootKind (.leaf k) = k := rfl

theorem diffRootKind_branch (k : Nat) (l r : DiffTree) :
    diffRootKind (.branch k l r) = k := rfl

theorem diffDepth_leaf (k : Nat) :
    diffDepth (.leaf k) = 0 := rfl

theorem diffLeafCount_leaf (k : Nat) :
    diffLeafCount (.leaf k) = 1 := rfl

theorem diffLeafCount_branch (k : Nat) (l r : DiffTree) :
    diffLeafCount (.branch k l r) =
      diffLeafCount l + diffLeafCount r := rfl

theorem diffNodeCount_leaf (k : Nat) :
    diffNodeCount (.leaf k) = 1 := rfl

theorem diffLeafCount_example :
    diffLeafCount diffExample = 3 := rfl

theorem diffDepth_example :
    diffDepth diffExample = 2 := rfl

theorem diffNodeCount_example :
    diffNodeCount diffExample = 5 := rfl

theorem diffLeafCount_pos (t : DiffTree) :
    0 < diffLeafCount t := by
  induction t with
  | leaf k => rw [diffLeafCount_leaf k]; exact Nat.zero_lt_one
  | branch _ _ _ ihl _ =>
    simp only [diffLeafCount]
    omega

theorem diffLeafCount_le_nodeCount (t : DiffTree) :
    diffLeafCount t ≤ diffNodeCount t := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | branch _ _ _ ihl ihr =>
    simp only [diffLeafCount, diffNodeCount]
    omega

theorem diffDepth_branch_ge_left (k : Nat) (l r : DiffTree) :
    diffDepth l ≤ diffDepth (.branch k l r) := by
  by_cases h : diffDepth l ≤ diffDepth r
  · simp only [diffDepth, Nat.max_eq_right h]
    omega
  · have h' : diffDepth r ≤ diffDepth l := by omega
    simp only [diffDepth, Nat.max_eq_left h']
    omega

theorem diffDepth_branch_ge_right (k : Nat) (l r : DiffTree) :
    diffDepth r ≤ diffDepth (.branch k l r) := by
  by_cases h : diffDepth l ≤ diffDepth r
  · simp only [diffDepth, Nat.max_eq_right h]
    omega
  · have h' : diffDepth r ≤ diffDepth l := by omega
    simp only [diffDepth, Nat.max_eq_left h']
    omega

end Biology.Core
