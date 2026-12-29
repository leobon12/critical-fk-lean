import CriticalFK.P706Plan
import CriticalFK.P618Pole

/-! P869: a Möbius-invariant law of simple disjoint loops charges no loop through the pole.
The argument of `P618Pole` (there for the one law `S49.whole`), for an arbitrary law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace CriticalFK.P869
open ST3 (LoopCollection Loop Occurrence occurrenceLoop mapCollection)
open P618 (Same two two_eq same_of_invariant trace_ne_univ)

theorem measurableSet_through (x : ST3.Sphere) : MeasurableSet {L : Loop | x ∈ L.trace} :=
  (measurable_id.prodMk measurable_const) P170.measurableSet_trace

/-- A law kept by `f` has the same mean number of loops through two points and through their images. -/
theorem two_mean {ν : Measure LoopCollection} {f : ST3.Sphere ≃ₜ ST3.Sphere}
    (hf : ν.map (mapCollection f) = ν) {z w z' w' : ℂ}
    (h1 : f (OnePoint.some z) = OnePoint.some z') (h2 : f (OnePoint.some w) = OnePoint.some w') :
    ∫⁻ Γ, two Γ z' w' ∂ν = ∫⁻ Γ, two Γ z w ∂ν := by
  have hms : Measurable ({L : Loop | (OnePoint.some z' : ST3.Sphere) ∈ L.trace ∧
      OnePoint.some w' ∈ L.trace}.indicator (1 : Loop → ℝ≥0∞)) :=
    measurable_one.indicator ((measurableSet_through _).inter (measurableSet_through _))
  have h := P170.meanSum_map hf hms
  unfold P170.meanSum at h
  simp only [two_eq]
  rw [h]
  refine lintegral_congr fun Γ => tsum_congr fun i => ?_
  have e : (occurrenceLoop i).map f ∈ {L : Loop | (OnePoint.some z' : ST3.Sphere) ∈ L.trace ∧ OnePoint.some w' ∈ L.trace} ↔
      occurrenceLoop i ∈ {L : Loop | (OnePoint.some z : ST3.Sphere) ∈ L.trace ∧ OnePoint.some w ∈ L.trace} := by
    simp only [mem_ofPred_eq, P170.trace_map, ← h1, ← h2, f.injective.mem_set_image]
  beta_reduce
  by_cases hi : occurrenceLoop i ∈ {L : Loop | (OnePoint.some z : ST3.Sphere) ∈ L.trace ∧ OnePoint.some w ∈ L.trace}
  · rw [indicator_of_mem hi, indicator_of_mem (e.2 hi)]; rfl
  · rw [indicator_of_notMem hi, indicator_of_notMem (fun h => hi (e.1 h))]

/-- A simple loop through 0 cannot pass through a dense set of points: its trace is closed and is not the whole sphere. -/
theorem not_same_dense {Γ : LoopCollection} (hΓ : Γ.IsSimpleDisjoint)
    (h3 : ∀ n : ℕ, TopologicalSpace.denseSeq ℂ n ≠ 0 → Same Γ 0 0 → Same Γ 0 (TopologicalSpace.denseSeq ℂ n)) :
    ¬ Same Γ 0 0 := by
  intro h0
  obtain ⟨i, hi, -⟩ := id h0
  have hcl : IsClosed (OnePoint.some ⁻¹' (occurrenceLoop i).trace : Set ℂ) :=
    (P170.trace_isClosed _).preimage OnePoint.continuous_coe
  have hsub : range (TopologicalSpace.denseSeq ℂ) \ {0} ⊆ OnePoint.some ⁻¹' (occurrenceLoop i).trace := by
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    obtain ⟨j, hj, hj'⟩ := h3 n hn h0
    have : j = i := by
      by_contra hne
      exact disjoint_left.1 (hΓ.2 j i hne) hj hi
    rwa [this] at hj'
  have hall : (OnePoint.some ⁻¹' (occurrenceLoop i).trace : Set ℂ) = univ :=
    eq_univ_of_univ_subset ((((TopologicalSpace.denseRange_denseSeq ℂ).sdiff_singleton 0).closure_eq).symm.subset.trans
      (closure_minimal hsub hcl))
  refine trace_ne_univ (hΓ.1 i) (eq_univ_of_univ_subset ?_)
  have hdr : DenseRange (OnePoint.some : ℂ → ST3.Sphere) := OnePoint.denseRange_coe
  rw [← hdr.closure_range]
  exact closure_minimal (by rintro _ ⟨z, rfl⟩; exact (hall ▸ mem_univ z : z ∈ OnePoint.some ⁻¹' (occurrenceLoop i).trace))
    (P170.trace_isClosed _)

/-- Affine maps keep the law. -/
theorem affine {ν : ProbabilityMeasure LoopCollection} (hM : P706.MobiusInvariant ν) (a b : ℂ) (ha : a ≠ 0) :
    (ν : Measure LoopCollection).map (mapCollection (P65.affineMap a b ha)) = ν := by
  have h1 := hM a b 0 1 (by simpa using ha) (P65.affineMap a b ha) fun w _ => by
    have := P65.affineMap_pt a b ha w
    rw [zero_mul, zero_add, div_one]; exact this
  exact congrArg (fun ν : ProbabilityMeasure LoopCollection => (ν : Measure LoopCollection)) h1

/-- No loop passes through 0. -/
theorem no_origin {ν : ProbabilityMeasure LoopCollection}
    (hd : ∀ᵐ Γ ∂(ν : Measure LoopCollection), Γ.IsSimpleDisjoint) (hM : P706.MobiusInvariant ν) :
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), ¬ Same Γ 0 0 := by
  have h1 : ∀ w : ℂ, w ≠ 0 → ∀ᵐ Γ ∂(ν : Measure LoopCollection), Same Γ 0 0 → Same Γ 0 w := fun w hw =>
    same_of_invariant hd (fun z v w hv hw => by
      refine two_mean (f := P65.affineMap (v / w) z (div_ne_zero hv hw)) (affine hM _ _ _) ?_ ?_
      · have := P65.affineMap_pt (v / w) z (div_ne_zero hv hw) 0
        rwa [mul_zero, zero_add] at this
      · have := P65.affineMap_pt (v / w) z (div_ne_zero hv hw) w
        rwa [div_mul_cancel₀ _ hw, add_comm] at this) (fun z => by
      have := P65.affineMap_pt 1 z one_ne_zero 0
      rw [mul_zero, zero_add] at this
      exact two_mean (affine hM 1 z one_ne_zero) this this) hw
  have h2 : ∀ᵐ Γ ∂(ν : Measure LoopCollection), ∀ n : ℕ, TopologicalSpace.denseSeq ℂ n ≠ 0 →
      Same Γ 0 0 → Same Γ 0 (TopologicalSpace.denseSeq ℂ n) :=
    ae_all_iff.2 fun n => by
      by_cases hn : TopologicalSpace.denseSeq ℂ n = 0
      · exact ae_of_all _ fun Γ h => absurd hn h
      · exact (h1 _ hn).mono fun Γ hΓ _ => hΓ
  filter_upwards [hd, h2] with Γ hΓ h3 using not_same_dense hΓ h3

/-- **No loop passes through the pole.** Inversion carries 0 to the pole and keeps the law. -/
theorem Gap2_of : P706.Gap2 := by
  intro ν hd hM
  obtain ⟨f, hf⟩ := P10.exists_frac 0 1 1 0 (by norm_num)
  have hinv : (ν : Measure LoopCollection).map (mapCollection f) = ν := by
    have h1 := hM 0 1 1 0 (by norm_num) f fun w hw => by
      rw [hf]; exact (P10.frac_pt 0 1 1 0 w).trans (ite_eq_right hw)
    exact congrArg (fun ν : ProbabilityMeasure LoopCollection => (ν : Measure LoopCollection)) h1
  have hf0 : f (OnePoint.some 0) = OnePoint.infty := by
    rw [hf]; exact (P10.frac_pt 0 1 1 0 0).trans (ite_eq_left (by norm_num))
  have hms : Measurable ({L : Loop | (OnePoint.infty : ST3.Sphere) ∈ L.trace}.indicator (1 : Loop → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_through OnePoint.infty)
  have h := P170.meanSum_map hinv hms
  have h0 : P170.meanSum (ν : Measure LoopCollection)
      (fun η => ({L : Loop | (OnePoint.infty : ST3.Sphere) ∈ L.trace}.indicator (1 : Loop → ℝ≥0∞)) (η.map f)) = 0 := by
    unfold P170.meanSum
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [no_origin hd hM] with Γ hΓ
    refine ENNReal.tsum_eq_zero.2 fun i =>
      indicator_of_notMem (s := {L : Loop | (OnePoint.infty : ST3.Sphere) ∈ L.trace}) (fun hi => hΓ ⟨i, ?_⟩) _
    have hi : (OnePoint.infty : ST3.Sphere) ∈ ((occurrenceLoop i).map f).trace := hi
    rw [P170.trace_map, ← hf0, f.injective.mem_set_image] at hi
    exact ⟨hi, hi⟩
  rw [h0] at h
  unfold P170.meanSum at h
  rw [lintegral_eq_zero_iff (P170.measurable_sum hms)] at h
  filter_upwards [h] with Γ hΓ i hi
  have := ENNReal.tsum_eq_zero.1 hΓ i
  rw [indicator_of_mem (show occurrenceLoop i ∈ {L : Loop | (OnePoint.infty : ST3.Sphere) ∈ L.trace} from hi)] at this
  exact one_ne_zero this

#check (Gap2_of : CriticalFK.P706.Gap2)
#print axioms Gap2_of
end CriticalFK.P869
