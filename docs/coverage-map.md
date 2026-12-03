# Coverage map data: Biology

Date: 2 Dec 2026.
Repo: richardsondx/lean-biology.
Bench: 50 problems, 7 subfields, each problem in exactly one subfield and exactly one set.
Counts: Science in Lean covers 45. Other Lean work covers 4. Neither covers (the gap) 1. Total 50.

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
| 22 | Signal cascade amplification | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave5, cascadeSignal, cascadeSignal_zero_steps, cascadeSignal_one_step, cascadeSignal_succ, cascadeSignal_two_steps, cascadeSignal_gain_one, cascadeSignal_ge_initial, cascadeSignal_mono_steps, cascadeSignal_example |

## Genetics and inheritance (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 23 | Mendel monohybrid ratio | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave5, monoAA, monoAa, monoaa, monoDominant, monoRecessive, monoTotal, mono_genotype_sum, mono_phenotype_sum, mono_dominant_eq_aa_add_Aa, mono_recessive_eq_aa, mono_dominant_ratio, mono_one_group_dominant, mono_one_group_recessive, mono_one_group_total |
| 24 | Dihybrid cross ratio | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave5, diBothDominant, diFirstDominant, diSecondDominant, diBothRecessive, diTotal, di_phenotype_sum, di_both_dominant_ratio, di_first_eq_second, di_one_group_counts, di_one_group_total, di_dominant_first_gene |
| 25 | Linked genes and recombination | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave5, linkedTotal, parentalFromTotal, linkedTotal_eq, recombinant_le_total, parental_le_total, linked_complete_linkage, linked_free_recombination, linked_free_recombinant_half, parentalFromTotal_recovers, linkedTotal_example |
| 26 | Hardy-Weinberg frequencies | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave6, hwAA, hwAa, hwaa, hwGenotypeTotal, hwAlleleSquare, hw_genotype_sum_eq_allele_square, hwAa_symm, hw_genotype_total_symm, hw_counts_three_one, hw_counts_seventy_thirty, hw_total_at_hundred, hwAA_le_total |
| 27 | Pedigree risk count | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave6, pedigreeAffected, pedigreeCarrier, pedigreeClear, pedigreeUnaffected, pedigreeTotal, testCrossAffected, testCrossCarrier, clearCrossAffected, clearCrossCarrier, pedigree_outcome_sum, pedigree_unaffected_eq, pedigree_affected_quarter, pedigree_one_group_counts, testCross_sum, testCross_affected_half, clearCross_no_affected, clearCross_all_carriers |
| 28 | Sex-linked inheritance pattern | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave6, sexLinkedAffectedSons, sexLinkedNormalSons, sexLinkedCarrierDaughters, sexLinkedNormalDaughters, sexLinkedAffectedDaughters, sexLinkedAffectedTotal, sexLinkedTotal, fatherCrossCarrierDaughters, fatherCrossAffectedSons, sexLinked_outcome_sum, sexLinked_affected_eq_sons, sexLinked_half_sons_affected, sexLinked_affected_quarter, sexLinked_one_group_counts, fatherCross_all_daughters_carriers, fatherCross_no_affected_sons |
| 29 | Polygenic trait bins | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave6, polyBins, polyAlleleMax, polyAlleleMin, polyGenotypeCombos, polyBins_eq_max_add_one, polyBins_succ, polyBins_zero, polyBins_three, polyAlleleMax_three, polyAlleleMin_eq, polyBins_pos, polyGenotypeCombos_zero, polyGenotypeCombos_succ, polyGenotypeCombos_one, polyGenotypeCombos_three, poly_three_loci_case |

## Evolution and phylogeny (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 30 | Selection changes allele share | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave7, selFavoured, selOther, selTotal, selTotal_eq, selFavoured_double, selOther_eq, sel_favoured_ge, sel_favoured_strict, sel_odds_double, sel_odds_increase, sel_total_increases, sel_example |
| 31 | Genetic drift in small populations | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave7, driftUp, driftDown, driftHeteroAfter, driftHeteroBefore, driftUp_le_population, driftDown_le, driftUp_at_fixation, driftDown_at_loss, driftUp_zero_population, driftUp_example, driftDown_example, drift_hetero_le, drift_hetero_example |
| 32 | Mutation-selection balance | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave7, mutSelNext, balanceAlleleCount, mutSelNext_at_balance, mutSelNext_grows, mutSelNext_falls, balanceAlleleCount_exact, balanceAlleleCount_example, balance_selection_loss, mutSelNext_example |
| 33 | Phylogenetic tree parsimony | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave7, PhyloTree, rootState, parsimonyScore, rootState_leaf, rootState_node, parsimony_leaf, parsimony_matching_children, parsimony_uniform_cherry, parsimony_one_change, parsimony_two_changes, parsimony_nested_example, parsimony_ge_left, parsimony_ge_right |
| 34 | Molecular clock distance | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave8, lineageDivergence, clockDistance, clockDistance_eq_two_lineages, clockDistance_zero_time, clockDistance_zero_rate, lineageDivergence_example, clockDistance_example, clockDistance_mono_time, clockDistance_add_time, clockDistance_double_time |
| 35 | Speciation by isolation | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave8, effectiveGeneFlow, isolationDivergence, IsSpeciated, effectiveGeneFlow_isolated, effectiveGeneFlow_connected, isolationDivergence_zero, isolationDivergence_one, isolationDivergence_succ, not_speciated_at_split, speciated_at_threshold, speciated_example, speciation_mono_gens, speciation_eventually |
| 36 | Fitness landscape peaks | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave8, isLocalPeak, peakAt, landscapeFitness, isLocalPeak_flat, isLocalPeak_left_le, isLocalPeak_right_le, isLocalPeak_symm, landscapeFitness_values, landscape_peak_at_one, landscape_peak_at_three, landscape_not_peak_at_two, landscape_peak_three_is_highest_neighbourhood |

## Microbes and immunity (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 37 | Bacterial growth doubling | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave8, bacteriaCount, generationsElapsed, bacteriaCount_zero_gens, bacteriaCount_one_gen, bacteriaCount_succ, bacteriaCount_example, bacteriaCount_ge_initial, bacteriaCount_add_gens, generationsElapsed_example, bacteriaCount_after_time |
| 38 | Virus replication cycle order | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave9, VirusStage, virusStageIndex, nextVirusStage, virusStageCount, nextVirusStage_attachment, nextVirusStage_entry, nextVirusStage_replication, nextVirusStage_assembly, nextVirusStage_release, virusStageIndex_order, nextVirusStage_index_mod, nextVirusStage_cycle_five, virusStageCount_eq |
| 39 | Antibody and antigen binding count | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave9, bindingSitesPerAntibody, totalBindingSites, boundAntigens, totalBindingSites_eq, totalBindingSites_zero, totalBindingSites_one, totalBindingSites_three, totalBindingSites_add, boundAntigens_le_sites, boundAntigens_le_antigens, boundAntigens_eq_antigens, boundAntigens_saturated, boundAntigens_example, boundAntigens_no_antigen |
| 40 | Immune memory response speed | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave9, primaryLagDays, secondaryLagDays, primaryPeak, secondaryPeak, secondaryLag_lt_primary, lag_saved_by_memory, primaryLagDays_eq, secondaryLagDays_eq, secondaryPeak_eq, secondaryPeak_ge_primary, secondaryPeak_strict, secondaryPeak_zero, secondaryPeak_example, secondaryPeak_add |
| 41 | Antibiotic resistance spread | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-02-wave9, resistantAfter, sensitiveAfter, resistantAfter_zero_gens, resistantAfter_one_gen, resistantAfter_succ, resistantAfter_ge_initial, sensitiveAfter_le_initial, sensitiveAfter_zero_gens, sensitiveAfter_example, resistantAfter_example, resistant_overtakes_sensitive_example, resistantAfter_add_gens |
| 42 | Phage lysis timing | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-03, latentPeriod, burstSize, lysisTime, phagesReleased, latentPeriod_eq, burstSize_eq, lysisTime_eq, lysisTime_zero, lysisTime_example, lysisTime_mono, lysisTime_strict_mono, lysisTime_iff, phagesReleased_zero, phagesReleased_one, phagesReleased_example, phagesReleased_add, phagesReleased_mono |
| 43 | Biofilm growth layers | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-03, biofilmLayers, biofilmLayers_zero_days, biofilmLayers_one_day, biofilmLayers_succ, biofilmLayers_example, biofilmLayers_mono_days, biofilmLayers_mono_initial, biofilmLayers_add_days, biofilmLayers_ge_initial |

## Systems and networks (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 44 | Gene network motif count | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-03, directedEdges, feedForwardLoops, directedEdges_zero, directedEdges_one, directedEdges_three, directedEdges_four, directedEdges_mono, feedForwardLoops_zero, feedForwardLoops_two, feedForwardLoops_three, feedForwardLoops_four, feedForwardLoops_mono, feedForwardLoops_le_edges_cube |
| 45 | Metabolic pathway flux balance | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-03, fluxIn, fluxOut, netFlux, fluxBalanced, fluxIn_eq, fluxOut_eq, fluxBalanced_example, fluxBalanced_iff_netFlux_zero, netFlux_balanced_example, netFlux_surplus_example, netFlux_deficit_example, netFlux_pos_of_surplus, netFlux_neg_of_deficit, fluxBalanced_add, netFlux_add_inflows |
| 46 | Feedback loop sign product | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-03-wave3, LoopSign, signMul, loopSign, IsNegativeFeedback, IsPositiveFeedback, signMul_negative_negative, signMul_comm, signMul_assoc, loopSign_two_negatives, loopSign_three_negatives, negativeFeedback_single_repressing, positiveFeedback_two_repressing, loopSign_append |
| 47 | Repressilator oscillation | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-03-wave3, repressNext, repressGeneCount, repressHighGene, repressNext_apply, repressNext_thrice, repressHighGene_period, repressHighGene_changes, repressHighGene_three_distinct, repressHighGene_lt_three |
| 48 | Metabolic rate scaling | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-03-wave3, kleiberMass, kleiberRate, kleiber_law, kleiber_example_two, kleiber_example_three, kleiberRate_mono, kleiberMass_mono, kleiberRate_le_mass, kleiberRate_double, kleiberMass_double |
| 49 | Development pattern gradient | Science in Lean covers | richardsondx/lean-biology, Core.lean file on branch steward/coverage-2026-12-03-wave3, morphogenConc, morphogenRange, morphogenConc_at_source, morphogenConc_example, morphogenConc_le_source, morphogenConc_mono_dist, morphogenConc_step, morphogenConc_zero_beyond, morphogenConc_add_dist |
| 50 | Cell differentiation tree | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |

## Counting rule

Rule: ours means a landed Science in Lean library states the bench task or a recorded schema form of that bench task's class. Other Lean means a named Lean project outside Science in Lean holds a library start for that bench domain. Neither means the rest. Each problem sits in exactly one set. Source: the bench is defined by Science in Lean for this field, from COVERAGE-BIOLOGY.md and standard textbook structure, 2 Dec 2026. There is no OpenRSI bench for this field, and no external bench is implied.
