import CriticalFK.P191Comparison
import CriticalFK.P84Area

/-! P1702: weak convergence of probability measures on the sphere from matched small cells, with limit cells which may overlap. -/
noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1702

/-- `ν` is, up to `η`, a finite sum of pieces carried by small sets `K i`; the masses of the pieces near which a set
lies are taken by `μ j` from some `j` on. -/
def Matched (μ : ℕ → Measure ST3.Sphere) (ν : Measure ST3.Sphere) (ε : ℝ) (η : ℝ≥0) : Prop :=
  ∃ (I : Type) (J : Finset I) (m : I → Measure ST3.Sphere) (K : I → Set ST3.Sphere),
    (∀ S, MeasurableSet S → ν S ≤ ∑ i ∈ J, m i S + η) ∧ (∀ i ∈ J, ∀ᵐ x ∂m i, x ∈ K i) ∧
    (∀ i ∈ J, ∀ x ∈ K i, ∀ y ∈ K i, dist x y ≤ ε) ∧
    ∀ᶠ j in atTop, ∀ J' ⊆ J, ∀ S, MeasurableSet S → (∀ i ∈ J', ∀ p, (∃ x ∈ K i, dist p x < ε) → p ∈ S) →
      ∑ i ∈ J', m i univ ≤ μ j S + η

theorem Matched.lower {μ : ℕ → Measure ST3.Sphere} {ν : Measure ST3.Sphere} {ε : ℝ} {η : ℝ≥0} (h : Matched μ ν ε η)
    {G : Set ST3.Sphere} (hG : IsOpen G) : ∀ᶠ j in atTop, ν (cthickening (2 * ε) Gᶜ)ᶜ ≤ μ j G + η + η := by
  obtain ⟨I, J, m, K, h1, h2, h3, h4⟩ := h
  filter_upwards [h4] with j hj
  let S : Set ST3.Sphere := (cthickening (2 * ε) Gᶜ)ᶜ
  have hS : MeasurableSet S := isClosed_cthickening.measurableSet.compl
  let J' := J.filter fun i => (K i ∩ S).Nonempty
  have e1 : ∑ i ∈ J, m i S ≤ ∑ i ∈ J', m i univ := by
    rw [← Finset.sum_filter_add_sum_filter_not J (fun i => (K i ∩ S).Nonempty)]
    have : ∑ i ∈ J.filter (fun i => ¬ (K i ∩ S).Nonempty), m i S = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨hi, hn⟩ := Finset.mem_filter.1 hi
      exact measure_mono_null (fun x hx hK => hn ⟨x, hK, hx⟩) (ae_iff.1 (h2 i hi))
    rw [this, add_zero]
    exact Finset.sum_le_sum fun i _ => measure_mono (subset_univ _)
  have e2 := hj J' (Finset.filter_subset _ _) G hG.measurableSet fun i hi p ⟨x, hx, hpx⟩ => by
    obtain ⟨hi, y, hy, hyS⟩ := Finset.mem_filter.1 hi
    by_contra hp
    refine hyS (mem_cthickening_of_dist_le y p _ _ hp ?_)
    have a1 := h3 i hi y hy x hx
    have a2 := dist_triangle y x p
    rw [dist_comm x p] at a2
    linarith
  calc ν S ≤ ∑ i ∈ J, m i S + η := h1 S hS
    _ ≤ (μ j G + η) + η := by gcongr; exact e1.trans e2

theorem weakly_of_matched {μ : ℕ → Measure ST3.Sphere} [∀ j, IsProbabilityMeasure (μ j)] {ν : Measure ST3.Sphere}
    [IsProbabilityMeasure ν] (h : ∀ ε > 0, ∀ η : ℝ≥0, 0 < η → Matched μ ν ε η) : S09.FiniteWeakly μ ν := by
  have key : ∀ G, IsOpen G → ν G ≤ liminf (fun j => μ j G) atTop := by
    intro G hG
    refine le_of_forall_lt fun c hc => ?_
    have hF : IsClosed Gᶜ := hG.isClosed_compl
    have t1 : Tendsto (fun r => ν (cthickening r Gᶜ)) (𝓝[>] 0) (𝓝 (ν Gᶜ)) :=
      (tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hF).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun r => ν (cthickening r Gᶜ)ᶜ) (𝓝[>] 0) (𝓝 (ν G)) := by
      have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) t1 (.inl ENNReal.one_ne_top)
      rw [← prob_compl_eq_one_sub hF.measurableSet, compl_compl] at this
      refine this.congr fun r => (prob_compl_eq_one_sub isClosed_cthickening.measurableSet).symm
    obtain ⟨r, hr, hr0⟩ := ((t2.eventually (lt_mem_nhds hc)).and self_mem_nhdsWithin).exists
    have hr0 : 0 < r := hr0
    obtain ⟨η, hη, h1⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hr
    have h2 := (h (r / 2) (half_pos hr0) (η / 4) (by positivity)).lower hG
    rw [mul_div_cancel₀ _ (two_ne_zero)] at h2
    have hη2 : (η : ℝ≥0∞) = ((η / 2 : ℝ≥0) : ℝ≥0∞) + (((η / 4 : ℝ≥0) : ℝ≥0∞) + ((η / 4 : ℝ≥0) : ℝ≥0∞)) := by
      rw [← ENNReal.coe_add, ← ENNReal.coe_add]; congr 1; ext; push_cast; ring
    have h3 : ∀ᶠ j in atTop, c + ((η / 2 : ℝ≥0) : ℝ≥0∞) ≤ μ j G := by
      filter_upwards [h2] with j hj
      have h4 := h1.le.trans hj
      rw [hη2, ← add_assoc, add_assoc (μ j G)] at h4
      exact (ENNReal.add_le_add_iff_right (by finiteness)).1 h4
    refine lt_of_lt_of_le ?_ (le_liminf_of_le (by isBoundedDefault) h3)
    exact ENNReal.lt_add_right (ne_top_of_lt hc) (by simpa using (half_pos hη).ne')
  let μ' : ℕ → ProbabilityMeasure ST3.Sphere := fun j => ⟨μ j, inferInstance⟩
  let ν' : ProbabilityMeasure ST3.Sphere := ⟨ν, inferInstance⟩
  have h1 : Tendsto μ' atTop (𝓝 ν') := tendsto_of_forall_isOpen_le_liminf_nat' key
  refine ⟨fun _ => inferInstance, inferInstance, fun f hf hb => ?_⟩
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf C fun x => hC _ (mem_range_self x))

/-- Whole flags inside of a set. -/
theorem area_many {n : ℕ+} (σ : ST1.Rotation n) {S : Set (ST1.FlagSphere σ)} (hS : MeasurableSet S) (L : Finset (ST1.Flag n))
    (hL : ∀ t ∈ L, ∀ p, ST1.flagInclusion σ t p ∈ S) : (4 * (n : ℝ≥0∞))⁻¹ * L.card ≤ ST1.area σ S := by
  rw [P84.area_apply σ hS]
  gcongr
  calc (L.card : ℝ≥0∞) = ∑ t ∈ L, ST1.triangleArea (ST1.flagInclusion σ t ⁻¹' S) := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) fun t ht => ?_]
        · simp
        · have : ST1.flagInclusion σ t ⁻¹' S = univ := eq_univ_of_forall fun p => hL t ht p
          rw [this, measure_univ]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end CriticalFK.P1702
#print axioms CriticalFK.P1702.weakly_of_matched
#print axioms CriticalFK.P1702.area_many
