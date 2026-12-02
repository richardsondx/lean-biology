# Coverage, Biology, to Mathlib Standard
Date: 2 Dec 2026.
Repo proposed: richardsondx/lean-biology.
Rule: a claim needs a definition before Lean can check it.
Rule: phases run in order: floor, core, then advanced.

## Boundary owner decisions for this field
- Owns: genetic code, inheritance, evolution, cell biology, phylogenetics. Watches: chemistry of molecules, medicine for disease claims.
- Chemistry owns molecular structure and reactions. Medicine owns diagnosis and treatment. Ecology owns population change in wild systems.
- PROGRAM.md holds the full map. This file follows that map.

## What exists today, honest note
- Mathlib holds combinatorics, probability, and graph theory that biology needs. A small checked DNA to RNA to protein model exists, per the prior chat note. That claim stays unverified in this run. No checked broad biology library was verified in this run.
- Items marked unverified need a live check before any claim.
- This run did no web check and no Lean build.

## Floor: definitions that must exist first
- Sequence types over DNA, RNA, and amino acid alphabets.
- Genetic code as a total checked function.
- Base pairing and complement rules.
- Replication and translation as state maps.
- Allele, genotype, and phenotype types.
- Hardy-Weinberg equilibrium statement.
- Selection and drift as population update rules.
- Phylogenetic tree type and distance rules.

## Coverage tree, in dependency order
- Part 1: Molecules of life: proteins, nucleic acids, lipids.
- Part 2: The genetic code and sequence alphabets.
- Part 3: DNA replication, transcription, and translation.
- Part 4: Gene regulation and expression levels.
- Part 5: Cell structure and membrane transport.
- Part 6: Enzymes and metabolic pathways.
- Part 7: Cell division and inheritance.
- Part 8: Mendel genetics and population genetics.
- Part 9: Evolution, selection, and drift.
- Part 10: Phylogenetics and tree models.
- Part 11: Development and cell differentiation.
- Part 12: Immunology basics, owned with medicine.
- Part 13: Microbiology and viruses, owned with medicine.
- Part 14: Systems biology and network models.

## Phases
- Floor phase: the floor list above, plus units and basic lemmas.
- Floor phase ends when sample claims state and check in Lean.
- Core phase: parts 1 to 8 of the tree, with textbook level theorems.
- Core phase ends when each part holds definitions and main results.
- Advanced phase: parts 9 to 14, plus research level results.
- Advanced phase ends at no fixed date. Health bounds govern it.
- Each phase needs CI green, sorry 0, and the axiom check green.

## Dependency note
- This library depends on: lean-chemistry, Mathlib probability and combinatorics.
- A floor file may not import a later phase file.
- A shared topic imports from its owning repo only, after that repo exists.
