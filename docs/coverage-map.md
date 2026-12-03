# Coverage map data: Biology

Date: 2 Dec 2026.
Repo: richardsondx/lean-biology.
Bench: 50 problems, 7 subfields, each problem in exactly one subfield and exactly one set.
Counts: Science in Lean covers 17. Other Lean work covers 4. Neither covers (the gap) 29. Total 50.

## Molecules of life (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 1 | Amino acid count in a chain | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02, AminoAcid, Chain, aminoAcidCount, aminoAcidCount_empty, aminoAcidCount_cons, aminoAcidCount_append, aminoAcidCount_three |
| 2 | Peptide bond formation count | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02, peptideBonds, waterReleased, peptideBonds_one, peptideBonds_two, peptideBonds_ten, peptideBonds_succ, waterReleased_eq_peptideBonds, peptideBonds_grows_by_one |
| 3 | Lipid bilayer leaflet count | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02, Leaflet, bilayerLeaflets, bilayer_leaflet_count, totalLeaflets, totalLeaflets_one, totalLeaflets_zero, totalLeaflets_three, totalLeaflets_succ, totalLeaflets_add |
| 4 | Carbohydrate ring forms | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02, RingForm, ringCarbons, ringOxygens, ringSize, ringSize_pyranose, ringSize_furanose, ringSize_eq_carbons_plus_one, pyranose_larger_than_furanose |
| 5 | Enzyme active site binding | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave2, SubstrateKind, binds, binds_same, binds_glucose_lactose, binds_iff_eq, boundSubstrates, boundSubstrates_le_sites, boundSubstrates_le_substrates, boundSubstrates_eq_substrates, boundSubstrates_saturated, boundSubstrates_three_sites, boundSubstrates_no_substrate |
| 6 | Michaelis-Menten rate form | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave2, mmDenominator, mmNumerator, mmNumerator_zero_substrate, mmDenominator_zero_substrate, mmDenominator_mono, mmNumerator_mono, mmNumerator_double, mm_half_max, mmDenominator_pos |
| 7 | ATP yield bookkeeping per glucose | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave2, atpGlycolysis, atpKrebs, atpOxidative, totalATP, totalATP_one, totalATP_zero, totalATP_eq, totalATP_two, totalATP_add, atpGlycolysis_le_total |

## Genetic code and central dogma (8)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 8 | DNA base complement rule | Science in Lean covers | richardsondx/lean-biology, Floor.lean landed file, complement function, complement twice is the identity, proved for all bases |
| 9 | Genetic code redundancy | Other Lean work covers | Jones and Josephson, Reasoning about the Genetic Code in Lean, arXiv 2610.36343, ATOMS Lab source, checked 2 Dec 2026 |
| 10 | Transcription is injective | Other Lean work covers | Jones and Josephson, Reasoning about the Genetic Code in Lean, arXiv 2610.36343, ATOMS Lab source, checked 2 Dec 2026 |
| 11 | Translation is not injective | Other Lean work covers | Jones and Josephson, Reasoning about the Genetic Code in Lean, arXiv 2610.36343, ATOMS Lab source, checked 2 Dec 2026 |
| 12 | Point mutation keeps sequence length | Other Lean work covers | Jones and Josephson, Reasoning about the Genetic Code in Lean, arXiv 2610.36343, ATOMS Lab source, checked 2 Dec 2026 |
| 13 | Codon count from bases | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave2, codonCount, leftoverBases, basesForCodons, possibleCodons, possibleCodons_eq, codonCount_basesForCodons, leftoverBases_basesForCodons, codonCount_nine, codonCount_ten, leftoverBases_ten, basesForCodons_add, codonCount_add_basesForCodons |
| 14 | Reading frame shift effect | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave3, readingFrame, shiftedFrame, readingFrame_lt_three, shiftedFrame_by_three, shiftedFrame_period, shiftedFrame_by_one_ne, shiftedFrame_by_two_ne |
| 15 | Stop codon termination | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave3, CodonKind, isStop, terminates, stopCodonCount, senseCodonCount, isStop_stopUAA, isStop_stopUAG, isStop_stopUGA, isStop_sense, stop_plus_sense_eq_total |

## Cells and membranes (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 16 | Membrane transport direction | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave3, TransportDirection, transportDirection, transportDirection_in, transportDirection_out, transportDirection_equal, transportDirection_swap_in_out |
| 17 | Osmosis water flow sign | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave3, WaterFlow, osmosisFlow, osmosisSign, osmosisFlow_in, osmosisFlow_out, osmosisFlow_equal, osmosisSign_pos, osmosisSign_zero, osmosisSign_neg |
| 18 | Cell cycle phase order | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave4, CellPhase, phaseIndex, nextPhase, phaseCount, nextPhase_g1, nextPhase_s, nextPhase_g2, nextPhase_m, phaseIndex_order, nextPhase_index_mod, nextPhase_cycle_four |
| 19 | Mitosis chromosome count | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave4, mitosisDaughters, chromosomesPerDaughter, totalAfterMitosis, mitosisDaughters_eq, chromosomesPerDaughter_eq, chromosomesPerDaughter_diploid, chromosomesPerDaughter_human, totalAfterMitosis_eq, totalAfterMitosis_human, totalAfterMitosis_add |
| 20 | Meiosis halving count | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave4, meiosisDaughters, gameteChromosomes, totalAfterMeiosis, meiosisDaughters_eq, gameteChromosomes_diploid, gameteChromosomes_human, gameteChromosomes_zero, gamete_half_restores, fertilisation_restores_diploid, totalAfterMeiosis_diploid |
| 21 | Organelle compartment count | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave4, Organelle, animalCellOrganelles, plantCellOrganelles, animalCompartmentCount, plantCompartmentCount, animalCompartmentCount_eq, plantCompartmentCount_eq, plant_eq_animal_add_one, animal_lt_plant, chloroplast_in_plant, nucleus_in_animal |
| 22 | Signal cascade amplification | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |

## Genetics and inheritance (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 23 | Mendel monohybrid ratio | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 24 | Dihybrid cross ratio | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 25 | Linked genes and recombination | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 26 | Hardy-Weinberg frequencies | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 27 | Pedigree risk count | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 28 | Sex-linked inheritance pattern | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 29 | Polygenic trait bins | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |

## Evolution and phylogeny (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 30 | Selection changes allele share | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 31 | Genetic drift in small populations | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 32 | Mutation-selection balance | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 33 | Phylogenetic tree parsimony | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 34 | Molecular clock distance | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 35 | Speciation by isolation | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 36 | Fitness landscape peaks | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |

## Microbes and immunity (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 37 | Bacterial growth doubling | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 38 | Virus replication cycle order | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 39 | Antibody and antigen binding count | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 40 | Immune memory response speed | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 41 | Antibiotic resistance spread | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 42 | Phage lysis timing | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 43 | Biofilm growth layers | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |

## Systems and networks (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 44 | Gene network motif count | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 45 | Metabolic pathway flux balance | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 46 | Feedback loop sign product | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 47 | Repressilator oscillation | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 48 | Metabolic rate scaling | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 49 | Development pattern gradient | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 50 | Cell differentiation tree | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |

## Counting rule

Rule: ours means a landed Science in Lean library states the bench task or a recorded schema form of that bench task's class. Other Lean means a named Lean project outside Science in Lean holds a library start for that bench domain. Neither means the rest. Each problem sits in exactly one set. Source: the bench is defined by Science in Lean for this field, from COVERAGE-BIOLOGY.md and standard textbook structure, 2 Dec 2026. There is no OpenRSI bench for this field, and no external bench is implied.
