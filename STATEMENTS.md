# From the paper to Lean

The numbered results of the paper through which the formal proof passes, in the form in which it uses them. Page numbers are those of the PDF of 24 September 2026. All Lean names have `CriticalFK.` in front.

- *Statement in Lean* is a definition of a proposition (`def … : Prop`); the link leads to its file.
- *Proof in Lean* is the theorem which gives it in the final assembly. It may take earlier statements of the list as hypotheses; [`Theorem12`](CriticalFK/Theorem12.lean) and [`T11`](CriticalFK/T11.lean) put all of them together, and nothing is left open at the end.
- Often one result of the paper is several statements in Lean: its parts, the same for maps of random and of exact size (`_actual`, `_unit`), or a corrected form (`_repaired`). [`CHANGES.md`](CHANGES.md) explains the differences which matter.
- A result which is missing here is not needed as a separate step, or the proof goes another way. The statements without a number in the paper are in the same assembly files.

The three theorems themselves: [`ST4.T1_1_final`](CriticalFK/ST4Final.lean) (Theorem 1.1), [`ST4.T1_2`](CriticalFK/ST4Convergence.lean) (Theorem 1.2), [`ST4.C1_3`](CriticalFK/ST4GHP.lean) (Corollary 1.3).

| Paper | Page | Statement in Lean | Proof in Lean |
|---|---|---|---|
| Theorem 1.1 | 4 | [`S02.T1_1`](CriticalFK/S02StatementsFinal.lean) | `S02.T1_1_of` |
|  |  | [`ST4.T1_1`](CriticalFK/ST4Continuum.lean) | `ST4.T1_1_of_italic` |
|  |  | [`ST4.T1_1_final`](CriticalFK/ST4Final.lean) | `ST4.T1_1_final_of` |
|  |  | [`ST4.T1_1_italic`](CriticalFK/ST4Named.lean) | `P60.T1_1_italic_of` |
| Theorem 1.2 | 5 | [`ST4.T1_2`](CriticalFK/ST4Convergence.lean) | `I01.T1_2_from_extraction` |
| Corollary 1.3 | 5 | [`ST4.C1_3`](CriticalFK/ST4GHP.lean) | `ST4.C1_3_of` |
| Lemma 2.2 | 13 | [`S01.L2_2`](CriticalFK/S01StatementsTransfer.lean) | `P46.compact_chart_local_limits` |
| Lemma 2.3 | 14 | [`S01.L2_3`](CriticalFK/S01StatementsCylinder.lean) | `F12.L2_3_of` |
| Lemma 2.4 | 15 | [`S01.L2_4`](CriticalFK/S01StatementsCylinder.lean) | `P08.L2_4_of` |
| Lemma 2.5 | 16 | [`S01.L2_5`](CriticalFK/S01StatementsLimit.lean) | `P619.L25` |
| Proposition 2.6 | 16 | [`S01.P2_6`](CriticalFK/S01StatementsLimit.lean) | `P705.h26` |
|  |  | [`S01.P2_6_ends`](CriticalFK/S01StatementsLimit.lean) | `P1433.ends` |
| Lemma 2.7 | 17 | [`S01.L2_7`](CriticalFK/S01StatementsLocalLaws.lean) | `P35.translated_slab_ac` |
| Lemma 2.8 | 18 | [`S01.L2_8`](CriticalFK/S01StatementsLocalLaws.lean) | `P1604.l28` |
| Proposition 2.9 | 19 | [`S01.P2_9`](CriticalFK/S01StatementsLocalLaws.lean) | `P1437.sphere_area_input` |
| Lemma 2.10 | 20 | [`S02.L2_10`](CriticalFK/S02StatementsMetric.lean) | `P02.L2_10_of` |
| Proposition 2.14 | 24 | [`S02.P2_14`](CriticalFK/S02StatementsScales.lean) | `P02.P2_14_of` |
| Corollary 2.15 | 24 | [`S02.C2_15`](CriticalFK/S02StatementsSphere.lean) | `S02.C2_15_of` |
|  |  | [`S02.C2_15_detours`](CriticalFK/S02StatementsSphere.lean) | `P03.C2_15_detours_of` |
|  |  | [`S02.C2_15_sample_covariance`](CriticalFK/S02StatementsSphere.lean) | `P46.C2_15_sample_covariance_of` |
|  |  | [`S02.C2_15_sample_measurable`](CriticalFK/S02StatementsSphere.lean) | `P46.C2_15_sample_measurable_of` |
| Proposition 2.16 | 25 | [`S02.P2_16`](CriticalFK/S02StatementsSphere.lean) | `S02.P2_16_of` |
|  |  | [`S02.P2_16_realization`](CriticalFK/S02StatementsSphere.lean) | `P03.P2_16_realization_of` |
|  |  | [`S02.P2_16_unique_length`](CriticalFK/S02StatementsSphere.lean) | `P46.P2_16_unique_length_of` |
| Lemma 4.1 | 35 | [`S04.L4_1_inverse`](CriticalFK/S04Statements2.lean) | `P93.L4_1_inverse_of` |
| Lemma 4.4 | 37 | [`S04.L4_4_joint`](CriticalFK/S04Statements4.lean) | `P149.disk_joint` |
|  |  | [`S04.L4_4_limit`](CriticalFK/S04Statements4.lean) | `P158.l44` |
| Proposition 4.6 | 40 | [`S06.D4_6_proxy_repaired`](CriticalFK/S06StatementsProxyLocal.lean) | `P124.D4_6_proxy_repaired_of` |
| Lemma 4.9 | 48 | [`S06.L4_9`](CriticalFK/S06StatementsBoundary.lean) | `P127.L4_9_of` |
| Lemma 5.1 | 52 | [`S07.L5_1`](CriticalFK/S07StatementsLifetime.lean) | `P149.L5_1_of` |
| Proposition 5.3 | 53 | [`S07.P5_3`](CriticalFK/S07StatementsMain.lean) | `K22.P5_3_same` |
|  |  | [`S44.P5_3`](CriticalFK/S44StatementsTexts.lean) | `H27.p53` |
|  |  | [`S44.P5_3_mixed`](CriticalFK/S44StatementsTexts.lean) | `S44.P5_3_mixed_of` |
| Proposition 5.7 | 63 | [`S07.P5_7`](CriticalFK/S07StatementsContinuations.lean) | `K22.P5_7_same` |
|  |  | [`S07.P5_7a`](CriticalFK/S07StatementsContinuations.lean) | `K22.P5_7a_same` |
|  |  | [`S10.P5_7_line`](CriticalFK/S10StatementsCapture.lean) | `K22.P5_7_line_same` |
|  |  | [`S44.P5_7`](CriticalFK/S44StatementsTexts.lean) | `S44.P5_7_of` |
|  |  | [`S44.P5_7_line`](CriticalFK/S44StatementsLine.lean) | `S44.P5_7_line_of` |
|  |  | [`S44.P5_7a`](CriticalFK/S44StatementsTexts.lean) | `S44.P5_7a_of` |
| Proposition 5.9 | 66 | [`S08.P5_9`](CriticalFK/S08StatementsPalm.lean) | `S49.P5_9_of` |
| Lemma 5.10 | 72 | [`S08.L5_10`](CriticalFK/S08StatementsPeeling.lean) | `P163.L5_10_of` |
|  |  | [`S08.L5_10b`](CriticalFK/S08StatementsPeeling.lean) | `P483.sequences` |
|  |  | [`S08.L5_10d`](CriticalFK/S08StatementsCauchy.lean) | `P161.L5_10d_of` |
|  |  | [`S08.L5_10e`](CriticalFK/S08StatementsCauchy.lean) | `P1262.raw_input` |
|  |  | [`S08.L5_10f`](CriticalFK/S08StatementsCauchy.lean) | `P163.L5_10f_of` |
| Proposition 5.11 | 73 | [`S08.P5_11`](CriticalFK/S08StatementsRoutes.lean) | `P166.P5_11_of_repaired` |
| Lemma 5.12 | 74 | [`S09.L5_12_fresh`](CriticalFK/S09StatementsBoundary.lean) | `P484.no_pinch` |
| Lemma 5.15 | 78 | [`S09.L5_15`](CriticalFK/S09StatementsTopology.lean) | `S09.L5_15_of` |
| Proposition 5.16 | 79 | [`S09.P5_16`](CriticalFK/S09StatementsTours.lean) | `S09.P5_16_of` |
| Proposition 5.17 | 82 | [`S09.P5_17`](CriticalFK/S09StatementsMass.lean) | `P186.P5_17_of` |
| Proposition 5.18 | 83 | [`S09.P5_18`](CriticalFK/S09StatementsExactVolume.lean) | `P191.P5_18_of` |
| Corollary 5.19 | 85 | [`S09.C5_19`](CriticalFK/S09StatementsSampling.lean) | `S09.C5_19_of` |
| Proposition 6.1 | 86 | [`S10.P6_1`](CriticalFK/S10StatementsWalls.lean) | `H27.p61` |
| Lemma 6.5 | 92 | [`S10.L6_5`](CriticalFK/S10StatementsFans.lean) | `P221.FanInput.L6_5_of` |
|  |  | [`S10.L6_5_crosscuts`](CriticalFK/S10StatementsFans.lean) | `P221.FanInput.L6_5_crosscuts_of` |
|  |  | [`S10.L6_5_identification`](CriticalFK/S10StatementsFans.lean) | `P221.FanInput.L6_5_identification_of` |
| Definition 6.6 | 95 | [`S10.D6_6_kernel`](CriticalFK/S10StatementsWalls.lean) | `P211.D6_6_kernel_of` |
| Lemma 6.8 | 97 | [`S10.L6_8`](CriticalFK/S10StatementsEnergy.lean) | `P214.L6_8_of` |
|  |  | [`S10.L6_8_mesh`](CriticalFK/S10StatementsEnergy.lean) | `P214.L6_8_mesh_of` |
| Lemma 7.15 | 121 | [`I01.L7_15_birth_keys_actual`](CriticalFK/I01StatementsActualCharts.lean) | `P558.L7_15_birth_keys_actual_of` |
|  |  | [`I01.L7_15_dense_actual`](CriticalFK/I01StatementsActualCharts.lean) | `P559.L7_15_dense_actual_of` |
|  |  | [`I01.L7_15_projector_exists_actual`](CriticalFK/I01StatementsActualCharts.lean) | `P559.L7_15_projector_exists_actual_of` |
|  |  | [`I01.L7_15_readers`](CriticalFK/I01StatementsActualCharts.lean) | `I01.L7_15_readers_of` |
|  |  | [`I01.L7_15_stabilization_actual`](CriticalFK/I01StatementsActualCharts.lean) | `P1342.stabilization_of` |
|  |  | [`I01.L7_15_volume_actual`](CriticalFK/I01StatementsActualCharts.lean) | `P558.L7_15_volume_actual_of` |
| Lemma 7.16 | 123 | [`I01.L7_16_actual`](CriticalFK/I01StatementsActualDensity.lean) | `I01.L7_16_actual_of` |
| Theorem 7.17 | 125 | [`I01.T7_17_actual`](CriticalFK/I01StatementsActualCharts.lean) | `P561.T7_17_actual_of` |
| Proposition 7.19 | 126 | [`I01.P7_19_actual`](CriticalFK/I01StatementsActualSpatial.lean) | `P594.P7_19_actual_of` |
| Lemma 7.20 | 127 | [`I01.L7_20_kernels_actual`](CriticalFK/I01StatementsActualSpatial.lean) | `P596.L7_20_kernels_actual_of` |
|  |  | [`I01.L7_20_product_actual`](CriticalFK/I01StatementsActualSpatial.lean) | `P1629.L7_20_product_actual_plan` |
|  |  | [`I01.L7_20_readout_actual`](CriticalFK/I01StatementsActualSpatial.lean) | `P595.L7_20_readout_closed` |
| Lemma 7.21 | 128 | [`I01.L7_21_actual`](CriticalFK/I01StatementsActualSpatial.lean) | `P597.L7_21_actual_of` |
|  |  | [`I01.L7_21_kernels_actual`](CriticalFK/I01StatementsActualSpatial.lean) | `P597.L7_21_kernels_actual_of` |
| Proposition 7.23 | 129 | [`I01.P7_23_actual`](CriticalFK/I01StatementsActualFields.lean) | `P598.P7_23_proved` |
| Theorem 7.24 | 134 | [`I01.T7_24_family_actual`](CriticalFK/I01StatementsActualFamilies.lean) | `P599.T7_24_family_of` |
| Lemma 7.26 | 136 | [`I01.L7_26_actual`](CriticalFK/I01StatementsActualFields.lean) | `K20.L7_26_of_twins` |
| Lemma 7.27 | 137 | [`I01.L7_27_actual`](CriticalFK/I01StatementsActualFields.lean) | `P1998.L7_27_of_twins` |
| Proposition 8.1 | 139 | [`I01.P8_1_ordinary_actual`](CriticalFK/I01StatementsActual9.lean) | `P568.P8_1_ordinary_actual_of` |
| Lemma 8.2 | 144 | [`I01.L8_2_rectangles`](CriticalFK/I01StatementsConformalBridge.lean) | `P541.L8_2_rectangles_of` |
|  |  | [`I01.L8_2_similarity_actual`](CriticalFK/I01StatementsActual8.lean) | `K20.L8_2_of` |
| Proposition 8.3 | 145 | [`I01.D8_3_prototype_realized`](CriticalFK/I01StatementsChartReadouts.lean) | `P515.D8_3_prototype_realized_of` |
|  |  | [`I01.P8_3`](CriticalFK/I01StatementsChartReadouts.lean) | `I01.P8_3_of` |
| Corollary 8.4 | 147 | [`I01.C8_4b`](CriticalFK/I01StatementsChartReadouts.lean) | `P542.C8_4b'_of` |
| Proposition 8.5 | 148 | [`I01.P8_5`](CriticalFK/I01StatementsSpatial.lean) | `P517.P8_5_of` |
|  |  | [`I01.P8_5_surface`](CriticalFK/I01StatementsActualFamilies.lean) | `P703.P8_5_surface_of` |
| Lemma 8.6 | 150 | [`S16.L8_6`](CriticalFK/S16StatementsReconstruction.lean) | `S16.L8_6_of` |
| Proposition 8.7 | 151 | [`I01.P8_7_actual`](CriticalFK/I01StatementsActualFamilies.lean) | `P704.P8_7_of` |
| Lemma 9.4 | 160 | [`S17.L9_4`](CriticalFK/S17StatementsCertificates.lean) | `S17.L9_4_of` |
|  |  | [`S17.L9_4_continuity`](CriticalFK/S17StatementsCertificates.lean) | `P363.L9_4_continuity_of` |
|  |  | [`S17.L9_4_join`](CriticalFK/S17StatementsCertificates.lean) | `P363.L9_4_join_of` |
|  |  | [`S17.L9_4_ports`](CriticalFK/S17StatementsCertificates.lean) | `P364.L9_4_ports_of` |
| Lemma 9.5 | 160 | [`I01.L9_5_density_actual`](CriticalFK/I01StatementsOrdinaryShortcuts.lean) | `P546.L9_5_density_actual_of` |
| Lemma 9.6 | 163 | [`I01.L9_6_actual`](CriticalFK/I01StatementsActual9.lean) | `I01.L9_6_actual_of` |
|  |  | [`I01.L9_6_shells_actual`](CriticalFK/I01StatementsActual9.lean) | `P567.L9_6_shells_actual_closed` |
| Proposition 9.7 | 167 | [`I01.P9_7`](CriticalFK/I01StatementsOrdinary.lean) | `I01.P9_7_of` |
|  |  | [`I01.P9_7_no_gap`](CriticalFK/I01StatementsOrdinary.lean) | `I01.P9_7_no_gap_of` |
|  |  | [`I01.P9_7_no_gap_standard`](CriticalFK/I01StatementsActual9.lean) | `P570.P9_7_no_gap_standard_of_covers` |
|  |  | [`I01.P9_7_optima`](CriticalFK/I01StatementsOrdinary.lean) | `P521.P9_7_optima_of` |
| Lemma 9.8 | 170 | [`I01.L9_8`](CriticalFK/I01StatementsOrdinaryQuantiles.lean) | `I01.L9_8_of` |
| Proposition 9.9 | 171 | [`I01.P9_9`](CriticalFK/I01StatementsMetric.lean) | `P548.P9_9_plan` |
| Definition 10.2 | 173 | [`I01.D10_2`](CriticalFK/I01StatementsFinite.lean) | `P504.D10_2_of` |
| Lemma 10.3 | 173 | [`I01.L10_3`](CriticalFK/I01StatementsSpine.lean) | `P504.L10_3_of` |
| Lemma 10.4 | 173 | [`I01.L10_4`](CriticalFK/I01StatementsSpine.lean) | `P504.L10_4_of` |
| Proposition 10.6 | 175 | [`S19.P10_6`](CriticalFK/S19StatementsSpine.lean) | `I01.P10_6_of` |
| Lemma 10.7 | 176 | [`S19.L10_7`](CriticalFK/S19StatementsGeometry.lean) | `I01.L10_7_of` |
| Proposition 10.10 | 177 | [`I01.P10_10`](CriticalFK/I01StatementsMetric.lean) | `I01.P10_10_of` |
| Lemma 10.11 | 180 | [`S20.L10_11`](CriticalFK/S20StatementsDiscrete.lean) | `P392.L10_11_of` |
| Lemma 10.12 | 182 | [`I01.L10_12_main`](CriticalFK/I01StatementsMainTangents.lean) | `P512.L10_12_main_of` |
|  |  | [`I01.L10_12_passages`](CriticalFK/I01StatementsActual10.lean) | `P574.L10_12_passages_of` |
| Proposition 10.13 | 185 | [`I01.P10_13_actual`](CriticalFK/I01StatementsActual10.lean) | `P580.P10_13_actual_of` |
| Lemma 10.14 | 187 | [`I01.L10_14_actual`](CriticalFK/I01StatementsActual10.lean) | `P577.L10_14_actual_of` |
| Lemma 10.15 | 189 | [`I01.L10_15_actual`](CriticalFK/I01StatementsActual10.lean) | `P578.L10_15_actual_of` |
| Lemma 10.16 | 191 | [`I01.L10_16_actual`](CriticalFK/I01StatementsActual10.lean) | `I01.TopActual10.L10_16_actual_of` |
| Lemma 11.1 | 197 | [`I01.L11_1_actual`](CriticalFK/I01StatementsActual11.lean) | `P581.L11_1_actual_of` |
