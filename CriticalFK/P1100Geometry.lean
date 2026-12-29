import CriticalFK.P1100Existence
import CriticalFK.P1100Couplings

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1100
open ST3 P38

theorem no_large_loop_through_infty (h : S43.U6_1a) (hd : P801.StableDiskCouplings)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsWholePlaneNestedCLE4 ν)
    {δ : ℝ} (hδ : 0 < δ) :
    (ν : Measure LoopCollection) {Γ | ∃ a : NonconstantLoop,
      Γ.multiplicity a ≠ 0 ∧ δ < a.val.diameter ∧ OnePoint.infty ∈ a.val.trace} = 0 := by
  apply le_antisymm ?_ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨r, hr, hfar⟩ := sphere_outside_disk_small (ε := δ / 2) (by positivity)
  obtain ⟨n, N, _, _, hb⟩ := annular_bound h hd r (ε : ℝ) hr hε'
  let C : Set Sphere := OnePoint.some '' Metric.closedBall (0 : ℂ) ((n : ℝ) + 1)
  have hC : IsClosed C :=
    ((isCompact_closedBall (0 : ℂ) ((n : ℝ) + 1)).image OnePoint.continuous_coe).isClosed
  let B : Set LoopCollection := {Γ | ∃ a : NonconstantLoop,
    Γ.multiplicity a ≠ 0 ∧ δ < a.val.diameter ∧ ¬ a.val.trace ⊆ C}
  have hB : IsOpen B := isOpen_large_loop_outside_closed δ hC
  have ht := (s43_wholePlane_iff_exhaustion h ν).1 hν
  have he : ∀ᶠ R : ℕ in atTop,
      (s43ExhaustionLaw h R : Measure LoopCollection) B ≤ ENNReal.ofReal (ε : ℝ) := by
    filter_upwards [eventually_ge_atTop N] with R hR
    have hU := roundWindow_boundedDisk (show 0 < (R : ℝ) + 1 by positivity)
    exact (disk_large_outside_closed_le h hU hδ.le hfar hC
      (image_mono Metric.ball_subset_closedBall)).trans (hb R hR)
  have hlim : (ν : Measure LoopCollection) B ≤ ENNReal.ofReal (ε : ℝ) :=
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hB).trans
      (liminf_le_of_frequently_le he.frequently)
  have hsub : {Γ : LoopCollection | ∃ a : NonconstantLoop,
      Γ.multiplicity a ≠ 0 ∧ δ < a.val.diameter ∧ OnePoint.infty ∈ a.val.trace} ⊆ B := by
    rintro Γ ⟨a, hz, hd', hi⟩
    refine ⟨a, hz, hd', ?_⟩
    intro hc
    obtain ⟨z, _, hz⟩ := hc hi
    exact OnePoint.coe_ne_infty z hz
  simpa using (measure_mono hsub).trans hlim

theorem limitSupport_of : LimitSupport := by
  intro h hd ν hν
  have hn : ∀ n : ℕ, ∀ᵐ Γ ∂(ν : Measure LoopCollection),
      ¬ ∃ a : NonconstantLoop, Γ.multiplicity a ≠ 0 ∧
        1 / ((n : ℝ) + 1) < a.val.diameter ∧ OnePoint.infty ∈ a.val.trace := by
    intro n
    rw [ae_iff]
    simpa only [not_not] using
      no_large_loop_through_infty h hd hν (δ := 1 / ((n : ℝ) + 1)) (by positivity)
  filter_upwards [ae_all_iff.2 hn] with Γ hΓ
  intro a ha hi
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt a.property
  exact hΓ n ⟨a, ha, hn, hi⟩

theorem limitNonempty_of : LimitNonempty := by
  intro h hd ν hν _
  rw [ae_iff]
  simp only [occurrence_nonempty_iff, not_not]
  apply le_antisymm ?_ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hε' : 0 < (ε : ℝ) / 2 := div_pos (by exact_mod_cast hε) two_pos
  obtain ⟨n, N, _, _, hsep⟩ := annular_bound h hd 1 ((ε : ℝ) / 2) zero_lt_one hε'
  obtain ⟨K, hc⟩ := integer_limit_coupling h hd hν ((n : ℝ) + 2)
    ((ε : ℝ) / 2) (by positivity) hε'
  let R := max N K
  have hU := roundWindow_boundedDisk (show 0 < (R : ℝ) + 1 by positivity)
  let μ := s43ExhaustionLaw h R
  obtain ⟨P, h₁, h₂, hb⟩ := hc R (le_max_right _ _)
  let f := localCollection (S43.disk ((n : ℝ) + 2))
  have hf : Measurable f := measurable_localCollection
    (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)
  have he := coupling_event_le (P : Measure (LoopCollection × LoopCollection))
    h₁ h₂ hf hf (measurableSet_singleton emptyCollection)
  have hzero : (μ : Measure LoopCollection) (f ⁻¹' {emptyCollection}) ≤
      ENNReal.ofReal ((ε : ℝ) / 2) := by
    change (gffLaw (roundWindow ((R : ℝ) + 1)) (fun _ => 0)).map
      (nestingCollectionReader (roundWindow ((R : ℝ) + 1)) 0) _ ≤ _
    rw [Measure.map_apply (measurable_nestingCollectionReader_at h.1 hU.2 0)
      ((measurableSet_singleton emptyCollection).preimage hf)]
    exact (local_reader_empty_le h hU (r := 1) (N := (n : ℝ) + 1) (by linarith)).trans
      (hsep R (le_max_left _ _))
  have hb' : (P : Measure (LoopCollection × LoopCollection))
      {p | f p.1 ≠ f p.2} ≤ ENNReal.ofReal ((ε : ℝ) / 2) := by
    simpa only [f, localCollection_ne_iff] using hb
  have hsub : {Γ : LoopCollection | Γ = emptyCollection} ⊆ f ⁻¹' {emptyCollection} := by
    rintro Γ rfl
    exact filterCollection_empty _
  have hh := (measure_mono hsub).trans (he.trans (add_le_add hzero hb'))
  rw [← ENNReal.ofReal_add hε'.le hε'.le] at hh
  simpa using hh

theorem Gap1_of : CriticalFK.P1023.Gap1 :=
  Gap1_of_outline limitExists_of limitCouplings_of limitSupport_of limitNonempty_of

#print axioms Gap1_of
end CriticalFK.P1100
