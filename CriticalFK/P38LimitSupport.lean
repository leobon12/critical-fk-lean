import CriticalFK.P38OpenLoopEvents

/-! A separating-cell tail prevents a loop through the omitted plane point
from appearing in the spherical weak limit. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem disk_large_outside_closed_le (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) {r N δ : ℝ}
    (hδ : 0 ≤ δ)
    (hr : ∀ x : Sphere, x ∉ S43.disk r → dist x OnePoint.infty < δ / 2)
    {C : Set Sphere} (hC : IsClosed C) (hNC : S43.disk N ⊆ C) :
    (s43DiskLaw h U hU : Measure LoopCollection)
      {Γ | ∃ a : NonconstantLoop,
        Γ.multiplicity a ≠ 0 ∧ δ < a.val.diameter ∧ ¬ a.val.trace ⊆ C} ≤
      (gffLaw U (fun _ => 0)) {k | ¬ AnnularCell U 0 k 0 r N} := by
  change (gffLaw U (fun _ => 0)).map (nestingCollectionReader U 0) _ ≤ _
  rw [Measure.map_apply (measurable_nestingCollectionReader_at h.1 hU.2 0)
    (isOpen_large_loop_outside_closed δ hC).measurableSet]
  apply measure_mono_ae
  filter_upwards [ae_childClosureInside h.1 hU 0, s43_ae_sibling_boundaries h hU 0,
    s43_ae_nestingCollectionReader h hU 0] with k hc hs hΓ hb ha
  obtain ⟨a, hz, hd, ho⟩ := hb
  exact ho ((annularCell_large_trace_subset hc
    (fun s i j hi hj hij => (hs s hi.1).2 i j hi hj hij) hΓ.1 hδ hr ha hz hd).trans hNC)

theorem wholePlane_no_large_loop_through_infty (h : S43.U6_1a)
    (hs : UniformAnnularSeparation) {ν : ProbabilityMeasure LoopCollection}
    (hν : S43.IsWholePlaneNestedCLE4 ν) {δ : ℝ} (hδ : 0 < δ) :
    (ν : Measure LoopCollection) {Γ | ∃ a : NonconstantLoop,
      Γ.multiplicity a ≠ 0 ∧ δ < a.val.diameter ∧ OnePoint.infty ∈ a.val.trace} = 0 := by
  apply le_antisymm ?_ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨r, hr, hfar⟩ := sphere_outside_disk_small (ε := δ / 2) (by positivity)
  obtain ⟨N, _, R₀, _, hb⟩ := hs r (ε : ℝ) hr hε'
  let C : Set Sphere := OnePoint.some '' Metric.closedBall (0 : ℂ) N
  have hC : IsClosed C :=
    ((isCompact_closedBall (0 : ℂ) N).image OnePoint.continuous_coe).isClosed
  let B : Set LoopCollection := {Γ | ∃ a : NonconstantLoop,
    Γ.multiplicity a ≠ 0 ∧ δ < a.val.diameter ∧ ¬ a.val.trace ⊆ C}
  have hB : IsOpen B := isOpen_large_loop_outside_closed δ hC
  have ht := (s43_wholePlane_iff_exhaustion h ν).1 hν
  have hrad : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have he : ∀ᶠ n : ℕ in atTop,
      (s43ExhaustionLaw h n : Measure LoopCollection) B ≤ ENNReal.ofReal (ε : ℝ) := by
    filter_upwards [hrad.eventually_ge_atTop R₀] with n hn
    have hU := roundWindow_boundedDisk (show 0 < (n : ℝ) + 1 by positivity)
    exact (disk_large_outside_closed_le h hU hδ.le hfar hC
      (image_mono Metric.ball_subset_closedBall)).trans
        (hb _ hU (Metric.ball_subset_ball hn))
  have hlim : (ν : Measure LoopCollection) B ≤ ENNReal.ofReal (ε : ℝ) :=
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hB).trans
      (liminf_le_of_frequently_le he.frequently)
  have hsub : {Γ : LoopCollection | ∃ a : NonconstantLoop,
      Γ.multiplicity a ≠ 0 ∧ δ < a.val.diameter ∧ OnePoint.infty ∈ a.val.trace} ⊆ B := by
    rintro Γ ⟨a, hz, hd, hi⟩
    refine ⟨a, hz, hd, ?_⟩
    intro hc
    obtain ⟨z, _, hz⟩ := hc hi
    exact OnePoint.coe_ne_infty z hz
  simpa using (measure_mono hsub).trans hlim

theorem wholePlane_planeSupported_of_separation (h : S43.U6_1a)
    (hs : UniformAnnularSeparation) {ν : ProbabilityMeasure LoopCollection}
    (hν : S43.IsWholePlaneNestedCLE4 ν) :
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), PlaneSupported Γ := by
  have hn : ∀ n : ℕ, ∀ᵐ Γ ∂(ν : Measure LoopCollection),
      ¬ ∃ a : NonconstantLoop, Γ.multiplicity a ≠ 0 ∧
        1 / ((n : ℝ) + 1) < a.val.diameter ∧ OnePoint.infty ∈ a.val.trace := by
    intro n
    rw [ae_iff]
    simpa only [not_not] using
      wholePlane_no_large_loop_through_infty h hs hν (δ := 1 / ((n : ℝ) + 1))
        (by positivity)
  filter_upwards [ae_all_iff.2 hn] with Γ hΓ
  intro a ha hi
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt a.property
  exact hΓ n ⟨a, ha, hn, hi⟩

#print axioms wholePlane_planeSupported_of_separation

end CriticalFK.P38
