import CriticalFK.P618Same
import CriticalFK.P618Shift
import CriticalFK.S43Statements
import CriticalFK.S49Statements1
import CriticalFK.P38Mobius

/-! P618: almost surely no loop of the whole-plane collection passes through `∞`; dilations keep the law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace CriticalFK.P618
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior mapCollection)

/-- A continuous injective function from the plane to the line does not exist. -/
theorem no_line {g : ℂ → ℝ} (hc : Continuous g) (hi : Function.Injective g) : False := by
  have h1 : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0).isPreconnected
  have h2 := (h1.image g hc.continuousOn).ordConnected
  have hr : Continuous fun t : ℝ => g t := hc.comp Complex.continuous_ofReal
  have hri : Function.Injective fun t : ℝ => g t := hi.comp Complex.ofReal_injective
  have m1 : g ((1 : ℝ) : ℂ) ∈ g '' {0}ᶜ := ⟨_, by simp, rfl⟩
  have m2 : g ((-1 : ℝ) : ℂ) ∈ g '' {0}ᶜ := ⟨_, by simp, rfl⟩
  have h0 : g ((0 : ℝ) : ℂ) ∈ g '' {0}ᶜ := by
    rcases hr.strictMono_of_inj hri with h | h
    · exact h2.out m2 m1 ⟨(h (by norm_num : (-1 : ℝ) < 0)).le, (h (by norm_num : (0 : ℝ) < 1)).le⟩
    · exact h2.out m1 m2 ⟨(h (by norm_num : (0 : ℝ) < 1)).le, (h (by norm_num : (-1 : ℝ) < 0)).le⟩
  obtain ⟨z, hz, hz'⟩ := h0
  exact hz (by rw [mem_singleton_iff, hi hz', Complex.ofReal_zero])

/-- A simple loop does not cover the sphere. -/
theorem trace_ne_univ {L : Loop} (hL : L.IsSimple) : L.trace ≠ univ := by
  rintro hu
  obtain ⟨η, rfl, hη⟩ := hL
  rw [ST3.trace_loopOf] at hu
  have hs : Function.Surjective η := range_eq_univ.1 hu
  have hF : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let e : ST3.LoopCircle ≃ₜ ST3.Sphere := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective η ⟨hη, hs⟩) η.continuous
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (e.symm OnePoint.infty)
  let q : ST3.LoopCircle → ℝ := fun x => (AddCircle.equivIco (1 : ℝ) a x : ℝ)
  have hq : Function.Injective q := Subtype.val_injective.comp (AddCircle.equivIco (1 : ℝ) a).injective
  refine no_line (g := fun z => q (e.symm (OnePoint.some z))) ?_ (hq.comp (e.symm.injective.comp OnePoint.coe_injective))
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hne : e.symm (OnePoint.some z) ≠ (a : ST3.LoopCircle) := fun h => by
    have h' : e.symm (OnePoint.some z) = e.symm OnePoint.infty := h.trans ha
    exact OnePoint.coe_ne_infty z (e.symm.injective h')
  have c1 : ContinuousAt q (e.symm (OnePoint.some z)) := continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 a hne)
  have c2 : ContinuousAt (fun w : ℂ => e.symm (OnePoint.some w)) z := (e.symm.continuous.comp OnePoint.continuous_coe).continuousAt
  exact ContinuousAt.comp (f := fun w : ℂ => e.symm (OnePoint.some w)) (g := q) c1 c2

variable (hW : S43.WholePlane) (hM : S43.WholePlaneMobius) (hN : S49.LoopNames)
include hM hN

theorem whole_affine (a b : ℂ) (ha : a ≠ 0) : S49.whole.map (mapCollection (P65.affineMap a b ha)) = S49.whole := by
  have h1 := hM S49.wholeP hN.2.1 a b 0 1 (by simpa using ha) (P65.affineMap a b ha) fun w _ => by
    have := P65.affineMap_pt a b ha w
    rw [zero_mul, zero_add, div_one]; exact this
  exact congrArg (fun ν : ProbabilityMeasure LoopCollection => (ν : Measure LoopCollection)) h1

theorem whole_dil (a : ℝ) : S49.whole.map (mapCollection (dil a)) = S49.whole := whole_affine hM hN _ _ _

theorem two_mean {f : ST3.Sphere ≃ₜ ST3.Sphere} (hf : S49.whole.map (mapCollection f) = S49.whole) {z w z' w' : ℂ}
    (h1 : f (OnePoint.some z) = OnePoint.some z') (h2 : f (OnePoint.some w) = OnePoint.some w') :
    ∫⁻ Γ, two Γ z' w' ∂S49.whole = ∫⁻ Γ, two Γ z w ∂S49.whole := by
  have hms : Measurable ({L : Loop | (OnePoint.some z' : ST3.Sphere) ∈ L.trace ∧ OnePoint.some w' ∈ L.trace}.indicator (1 : Loop → ℝ≥0∞)) := by
    have a : ∀ x : ST3.Sphere, MeasurableSet {L : Loop | x ∈ L.trace} := fun x =>
      (measurable_id.prodMk measurable_const) P170.measurableSet_trace
    exact measurable_one.indicator ((a _).inter (a _))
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

include hW

theorem whole_simple : ∀ᵐ Γ ∂S49.whole, Γ.IsSimpleDisjoint := (hW.2 S49.wholeP hN.2.1).2.1

/-- No loop passes through 0. -/
theorem no_origin : ∀ᵐ Γ ∂S49.whole, ¬ Same Γ 0 0 := by
  have hp : IsProbabilityMeasure S49.whole := inferInstanceAs (IsProbabilityMeasure (S49.wholeP : Measure LoopCollection))
  have hd := whole_simple hW hM hN
  have h1 : ∀ w : ℂ, w ≠ 0 → ∀ᵐ Γ ∂S49.whole, Same Γ 0 0 → Same Γ 0 w := fun w hw => same_of_invariant hd (fun z v w hv hw => by
      refine two_mean hM hN (f := P65.affineMap (v / w) z (div_ne_zero hv hw)) (whole_affine hM hN _ _ _) ?_ ?_
      · have := P65.affineMap_pt (v / w) z (div_ne_zero hv hw) 0
        rwa [mul_zero, zero_add] at this
      · have := P65.affineMap_pt (v / w) z (div_ne_zero hv hw) w
        rwa [div_mul_cancel₀ _ hw, add_comm] at this) (fun z => by
      have := P65.affineMap_pt 1 z one_ne_zero 0
      rw [mul_zero, zero_add] at this
      exact two_mean hM hN (whole_affine hM hN 1 z one_ne_zero) this this) hw
  have h2 : ∀ᵐ Γ ∂S49.whole, ∀ n : ℕ, TopologicalSpace.denseSeq ℂ n ≠ 0 → Same Γ 0 0 → Same Γ 0 (TopologicalSpace.denseSeq ℂ n) :=
    ae_all_iff.2 fun n => by
      by_cases hn : TopologicalSpace.denseSeq ℂ n = 0
      · exact ae_of_all _ fun Γ h => absurd hn h
      · exact (h1 _ hn).mono fun Γ hΓ _ => hΓ
  filter_upwards [hd, h2] with Γ hΓ h3 h0
  obtain ⟨i, hi, -⟩ := id h0
  have hcl : IsClosed (OnePoint.some ⁻¹' (occurrenceLoop i).trace : Set ℂ) := (P170.trace_isClosed _).preimage OnePoint.continuous_coe
  have hsub : range (TopologicalSpace.denseSeq ℂ) \ {0} ⊆ OnePoint.some ⁻¹' (occurrenceLoop i).trace := by
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    obtain ⟨j, hj, hj'⟩ := h3 n hn h0
    have : j = i := by
      by_contra hne
      exact disjoint_left.1 (hΓ.2 j i hne) hj hi
    rwa [this] at hj'
  have hall : (OnePoint.some ⁻¹' (occurrenceLoop i).trace : Set ℂ) = univ :=
    eq_univ_of_univ_subset ((((TopologicalSpace.denseRange_denseSeq ℂ).sdiff_singleton 0).closure_eq).symm.subset.trans (closure_minimal hsub hcl))
  refine trace_ne_univ (hΓ.1 i) (eq_univ_of_univ_subset ?_)
  have hdr : DenseRange (OnePoint.some : ℂ → ST3.Sphere) := OnePoint.denseRange_coe
  rw [← hdr.closure_range]
  exact closure_minimal (by rintro _ ⟨z, rfl⟩; exact (hall ▸ mem_univ z : z ∈ OnePoint.some ⁻¹' (occurrenceLoop i).trace)) (P170.trace_isClosed _)

/-- **No loop passes through `∞`.** -/
theorem no_pole : ∀ᵐ Γ ∂S49.whole, ∀ i : Occurrence Γ, OnePoint.infty ∉ (occurrenceLoop i).trace := by
  obtain ⟨f, hf⟩ := P10.exists_frac 0 1 1 0 (by norm_num)
  have hinv : S49.whole.map (mapCollection f) = S49.whole := by
    have h1 := hM S49.wholeP hN.2.1 0 1 1 0 (by norm_num) f fun w hw => by
      rw [hf]; exact (P10.frac_pt 0 1 1 0 w).trans (if_neg hw)
    exact congrArg (fun ν : ProbabilityMeasure LoopCollection => (ν : Measure LoopCollection)) h1
  have hf0 : f (OnePoint.some 0) = OnePoint.infty := by
    rw [hf]; exact (P10.frac_pt 0 1 1 0 0).trans (if_pos (by norm_num))
  have ha : ∀ x : ST3.Sphere, MeasurableSet {L : Loop | x ∈ L.trace} := fun x =>
    (measurable_id.prodMk measurable_const) P170.measurableSet_trace
  have h := P170.meanSum_map hinv (measurable_one.indicator (ha OnePoint.infty) : Measurable ({L : Loop | (OnePoint.infty : ST3.Sphere) ∈ L.trace}.indicator (1 : Loop → ℝ≥0∞)))
  have h0 : P170.meanSum S49.whole (fun η => ({L : Loop | (OnePoint.infty : ST3.Sphere) ∈ L.trace}.indicator (1 : Loop → ℝ≥0∞)) (η.map f)) = 0 := by
    unfold P170.meanSum
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [no_origin hW hM hN] with Γ hΓ
    refine ENNReal.tsum_eq_zero.2 fun i => indicator_of_notMem (s := {L : Loop | (OnePoint.infty : ST3.Sphere) ∈ L.trace}) (fun hi => hΓ ⟨i, ?_⟩) _
    have hi : (OnePoint.infty : ST3.Sphere) ∈ ((occurrenceLoop i).map f).trace := hi
    rw [P170.trace_map, ← hf0, f.injective.mem_set_image] at hi
    exact ⟨hi, hi⟩
  rw [h0] at h
  unfold P170.meanSum at h
  rw [lintegral_eq_zero_iff (P170.measurable_sum (measurable_one.indicator (ha OnePoint.infty)))] at h
  filter_upwards [h] with Γ hΓ i hi
  have := ENNReal.tsum_eq_zero.1 hΓ i
  rw [indicator_of_mem (show occurrenceLoop i ∈ {L : Loop | (OnePoint.infty : ST3.Sphere) ∈ L.trace} from hi)] at this
  exact one_ne_zero this

theorem all_nice : ∀ᵐ Γ ∂S49.whole, AllNice Γ := by
  filter_upwards [whole_simple hW hM hN, no_pole hW hM hN] with Γ h1 h2 i hi
  exact ⟨h1.1 i, h2 i, hi⟩

#print axioms all_nice
end CriticalFK.P618
