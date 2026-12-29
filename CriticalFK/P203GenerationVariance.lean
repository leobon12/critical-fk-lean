import CriticalFK.P203GenerationCells
import CriticalFK.P203SmallCellEnergy
import CriticalFK.P38MeshBound

/-! Vanishing conditional variance along the finite generations of the
disk reader. No content measure or whole-plane assertion is used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P201 P38

theorem iUnion_cells (W : Window) : (⋃ i, points (cel W i)) = points W := by
  ext z
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hz⟩
    exact cel_le W i hz
  · intro hz
    exact mem_iUnion.2 ⟨ix W z, mem_cel_ix hz⟩

theorem disjoint_cells (W : Window) :
    Pairwise fun i j => Disjoint (points (cel W i)) (points (cel W j)) := by
  intro i j hij
  apply Set.disjoint_left.2
  intro z hi hj
  exact hij ((mem_cel.1 hi).2.1.symm.trans (mem_cel.1 hj).2.1)

theorem green_le_of_cell_diameters {U W : Window}
    (hU : Bornology.IsBounded (points U)) (hW : W ≤ U)
    {δ : ℝ} (hδ : 0 < δ) (hd : ∀ i, Metric.diam (points (cel W i)) ≤ δ)
    (φ : Test U) :
    gv (points W) φ ≤ ((2 * δ) ^ 2 * (2 * Real.pi)) *
      ∫ z in points U, φ z ^ 2 := by
  simpa only [iUnion_cells] using green_union_le_of_diameter hU
    (fun i => (cel_le W i).trans hW) (disjoint_cells W) hδ hd φ

theorem ae_generation_cell_diameters (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      ∀ i, Metric.diam (points (cel (off U (generationLayer U c n h)) i)) ≤ δ := by
  letI := P201.gff_prob hU.2 c
  have hm : ∀ᵐ h ∂gffLaw U (fun _ => c), MeshShrinks U c h :=
    (ae_meshShrinks_iff_level_prob hF.1 hU.2 c _).2
      (fun _ hδ => s43_tendsto_largeLevel_probability hF hU c hδ)
  filter_upwards [hm, ae_generationCells hF hU c] with h hh hc δ hδ
  obtain ⟨N, hN⟩ := hh δ hδ
  filter_upwards [eventually_ge_atTop N] with n hn i
  by_cases hi : idx (off U (generationLayer U c n h)) i
  · obtain ⟨s, hs, ha, he⟩ := (hc n).2 i hi
    apply le_of_lt
    apply lt_of_not_ge
    intro hd
    apply hN (n + 1) (by omega)
    refine ⟨s, hs, ha, ?_⟩
    simpa only [planeNodeWeight, he] using hd
  · simpa only [cel, ite_eq_right hi, points, TopologicalSpace.Opens.coe_bot,
      Metric.diam_empty] using hδ.le

theorem ae_generation_variance_tendsto (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (φ : Test U) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), Tendsto
      (fun n => gv (points (off U (generationLayer U c n h))) φ) atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => ((2 * (1 / ((j : ℝ) + 1))) ^ 2 * (2 * Real.pi)) *
      ∫ z in points U, φ z ^ 2) atTop (𝓝 0) := by
    simpa using (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).pow 2
      |>.mul_const (2 * Real.pi) |>.mul_const (∫ z in points U, φ z ^ 2))
  filter_upwards [ae_generation_cell_diameters hF hU c] with h hh
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (gv_nonneg hU.2 (off_le U _) φ)
  · intro b hb
    obtain ⟨j, hj⟩ := (ht.eventually_lt_const hb).exists
    filter_upwards [hh _ (Nat.one_div_pos_of_nat (n := j))] with n hn
    exact (green_le_of_cell_diameters hU.2 (off_le U _) Nat.one_div_pos_of_nat hn φ).trans_lt hj

theorem measurable_generation_variance (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (n : ℕ) (φ : Test U) :
    Measurable fun h => gv (points (off U (generationLayer U c n h))) φ := by
  have hm := ((meas_gv hU.2 φ).comp (meas_offU (U := U))).comp
    (generationLayer_reveals hF hU c n).meas
  convert hm using 1
  funext h
  simp only [Function.comp_def, inf_eq_left.2 (off_le U _)]
  rfl

theorem generation_variance_integral_tendsto (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) (φ : Test U) :
    Tendsto (fun n => ∫ h, gv (points (off U (generationLayer U c n h))) φ
      ∂gffLaw U (fun _ => c)) atTop (𝓝 0) := by
  letI := P201.gff_prob hU.2 c
  have ht := tendsto_integral_of_dominated_convergence (fun _ => gv (points U) φ)
    (fun n => (measurable_generation_variance hF hU c n φ).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun h => by
      exact (Real.norm_of_nonneg (gv_nonneg hU.2 (off_le U _) φ)).le.trans
        (gv_mono hU.2 (off_le U _) le_rfl φ))
    (ae_generation_variance_tendsto hF hU c φ)
  simpa only [integral_zero] using ht

end CriticalFK.P203
