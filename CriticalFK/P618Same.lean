import CriticalFK.P170Nest
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.MetricSpace.Thickening

/-! P618: in a law of disjoint loops which is invariant under translations and dilations, a loop through 0 passes through every point. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace CriticalFK.P618
open ST3 (LoopCollection Loop Occurrence occurrenceLoop)

/-- For a compact set, small translations move little mass. -/
theorem compact_shift {K : Set ℂ} (hK : IsCompact K) {h : ℕ → ℂ} (hh : Tendsto h atTop (𝓝 0)) :
    volume K ≤ liminf (fun n => volume (K ∩ (fun z => z + h n) ⁻¹' K)) atTop := by
  have h1 : Tendsto (fun r : ℝ => volume (cthickening r K)) (𝓝 0) (𝓝 (volume K)) := tendsto_measure_cthickening_of_isCompact hK
  have h2 : Tendsto (fun n => volume (cthickening ‖h n‖ K)) atTop (𝓝 (volume K)) := by
    refine h1.comp ?_
    have := hh.norm
    rwa [norm_zero] at this
  have hKf : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have h3 : Tendsto (fun n => volume (cthickening ‖h n‖ K) - volume K) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.sub h2 (tendsto_const_nhds (x := volume K)) (Or.inl hKf)
    rwa [tsub_self] at this
  have h4 : Tendsto (fun n => volume K - (volume (cthickening ‖h n‖ K) - volume K)) atTop (𝓝 (volume K)) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := volume K)) h3 (Or.inl hKf)
    rwa [tsub_zero] at this
  rw [← h4.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [tsub_le_iff_right]
  have hmK : MeasurableSet K := hK.isClosed.measurableSet
  have e1 : volume ((fun z => z + h n) ⁻¹' K) = volume K := measure_preimage_add_right volume (h n) K
  have hsub : (fun z => z + h n) ⁻¹' K ⊆ cthickening ‖h n‖ K := fun z hz => by
    refine mem_cthickening_of_dist_le z (z + h n) _ _ hz ?_
    simp [dist_eq_norm]
  have hpm : MeasurableSet ((fun z => z + h n) ⁻¹' K) := hmK.preimage (measurable_id.add_const _)
  calc volume K = volume ((fun z => z + h n) ⁻¹' K) := e1.symm
    _ ≤ volume (K ∩ (fun z => z + h n) ⁻¹' K) + volume (cthickening ‖h n‖ K \ K) := by
        rw [← measure_inter_add_diff _ hmK, inter_comm]
        exact add_le_add le_rfl (measure_mono (sdiff_subset_sdiff_left hsub))
    _ = _ := by
        rw [measure_sdiff (self_subset_cthickening K) hmK.nullMeasurableSet hKf]

/-- `z` and `w` are on one loop. -/
def Same (Γ : LoopCollection) (z w : ℂ) : Prop :=
  ∃ i : Occurrence Γ, (OnePoint.some z : ST3.Sphere) ∈ (occurrenceLoop i).trace ∧ OnePoint.some w ∈ (occurrenceLoop i).trace

/-- Number of loops through both. -/
def two (Γ : LoopCollection) (z w : ℂ) : ℝ≥0∞ :=
  ∫⁻ L, {L : Loop | (OnePoint.some z : ST3.Sphere) ∈ L.trace ∧ OnePoint.some w ∈ L.trace}.indicator 1 L ∂P170.countingKernel Γ

theorem measurable_two (h : ℂ) : Measurable fun p : LoopCollection × ℂ => two p.1 p.2 (p.2 + h) := by
  have hm : MeasurableSet {q : (LoopCollection × ℂ) × Loop |
      (OnePoint.some q.1.2 : ST3.Sphere) ∈ q.2.trace ∧ OnePoint.some (q.1.2 + h) ∈ q.2.trace} := by
    have hc : Continuous (OnePoint.some : ℂ → ST3.Sphere) := OnePoint.continuous_coe
    have a1 : Measurable fun q : (LoopCollection × ℂ) × Loop => ((q.2, OnePoint.some q.1.2) : Loop × ST3.Sphere) :=
      measurable_snd.prodMk (hc.measurable.comp (measurable_snd.comp measurable_fst))
    have a2 : Measurable fun q : (LoopCollection × ℂ) × Loop => ((q.2, OnePoint.some (q.1.2 + h)) : Loop × ST3.Sphere) :=
      measurable_snd.prodMk (hc.measurable.comp ((measurable_snd.comp measurable_fst).add_const h))
    exact (a1 P170.measurableSet_trace).inter (a2 P170.measurableSet_trace)
  have h1 : Measurable (Function.uncurry fun (p : LoopCollection × ℂ) (L : Loop) =>
      {L : Loop | (OnePoint.some p.2 : ST3.Sphere) ∈ L.trace ∧ OnePoint.some (p.2 + h) ∈ L.trace}.indicator (1 : Loop → ℝ≥0∞) L) :=
    measurable_one.indicator hm
  exact Measurable.lintegral_kernel_prod_right (κ := P170.countingKernel.comap Prod.fst measurable_fst) h1

theorem two_eq (Γ : LoopCollection) (z w : ℂ) : two Γ z w = ∑' i : Occurrence Γ,
    {L : Loop | (OnePoint.some z : ST3.Sphere) ∈ L.trace ∧ OnePoint.some w ∈ L.trace}.indicator (1 : Loop → ℝ≥0∞) (occurrenceLoop i) := by
  refine P170.count_sum (measurable_one.indicator ?_)
  have a : ∀ x : ST3.Sphere, MeasurableSet {L : Loop | x ∈ L.trace} := fun x =>
    (measurable_id.prodMk measurable_const) P170.measurableSet_trace
  exact (a _).inter (a _)

theorem two_eq_ite {Γ : LoopCollection} (hΓ : Γ.IsSimpleDisjoint) (z w : ℂ) :
    (Same Γ z w → two Γ z w = 1) ∧ (¬ Same Γ z w → two Γ z w = 0) := by
  rw [two_eq]
  constructor
  · rintro ⟨i, h1, h2⟩
    rw [tsum_eq_single i]
    · exact indicator_of_mem (s := {L : Loop | (OnePoint.some z : ST3.Sphere) ∈ L.trace ∧ OnePoint.some w ∈ L.trace}) ⟨h1, h2⟩ _
    intro j hj
    refine indicator_of_notMem (s := {L : Loop | (OnePoint.some z : ST3.Sphere) ∈ L.trace ∧ OnePoint.some w ∈ L.trace}) ?_ _
    exact fun h => disjoint_left.1 (hΓ.2 j i hj) h.1 h1
  · intro h
    refine ENNReal.tsum_eq_zero.2 fun i => indicator_of_notMem
      (s := {L : Loop | (OnePoint.some z : ST3.Sphere) ∈ L.trace ∧ OnePoint.some w ∈ L.trace}) (fun h' => h ⟨i, h'⟩) _

theorem two_le {Γ : LoopCollection} (hΓ : Γ.IsSimpleDisjoint) (z w : ℂ) : two Γ z w ≤ two Γ z z := by
  by_cases h : Same Γ z w
  · obtain ⟨i, h1, h2⟩ := h
    rw [(two_eq_ite hΓ z w).1 ⟨i, h1, h2⟩, (two_eq_ite hΓ z z).1 ⟨i, h1, h1⟩]
  · rw [(two_eq_ite hΓ z w).2 h]; exact bot_le

/-- Continuity of translation, for a collection. -/
theorem two_shift (Γ : LoopCollection) {h : ℕ → ℂ} (hh : Tendsto h atTop (𝓝 0)) :
    ∫⁻ z in closedBall (0 : ℂ) 1, two Γ z (z + 0) ≤
      liminf (fun n => ∫⁻ z in closedBall (0 : ℂ) 1, two Γ z (z + h n)) atTop := by
  have := ST3.occurrence_countable Γ
  let A : Occurrence Γ → Set ℂ := fun i => OnePoint.some ⁻¹' (occurrenceLoop i).trace
  have hA : ∀ i, IsClosed (A i) := fun i => (P170.trace_isClosed _).preimage OnePoint.continuous_coe
  let K : Occurrence Γ → Set ℂ := fun i => A i ∩ closedBall 0 1
  have hK : ∀ i, IsCompact (K i) := fun i => (isCompact_closedBall _ _).inter_left (hA i)
  have e : ∀ v : ℂ, ∫⁻ z in closedBall (0 : ℂ) 1, two Γ z (z + v) =
      ∑' i, volume ((A i ∩ (fun z => z + v) ⁻¹' A i) ∩ closedBall 0 1) := by
    intro v
    have hm : ∀ i, MeasurableSet (A i ∩ (fun z => z + v) ⁻¹' A i) := fun i =>
      (hA i).measurableSet.inter ((hA i).measurableSet.preimage (measurable_id.add_const v))
    simp only [two_eq]
    rw [lintegral_tsum]
    · refine tsum_congr fun i => ?_
      rw [← Measure.restrict_apply (hm i), ← lintegral_indicator_one (hm i)]
      rfl
    · exact fun i => (measurable_one.indicator (hm i)).aemeasurable
  simp only [e]
  calc ∑' i, volume ((A i ∩ (fun z => z + 0) ⁻¹' A i) ∩ closedBall 0 1) = ∑' i, volume (K i) := by
        refine tsum_congr fun i => ?_
        congr 1; ext z; simp [K]
    _ ≤ ∑' i, liminf (fun n => volume ((A i ∩ (fun z => z + h n) ⁻¹' A i) ∩ closedBall 0 1)) atTop := by
        refine ENNReal.tsum_le_tsum fun i => (compact_shift (hK i) hh).trans ?_
        refine liminf_le_liminf (Eventually.of_forall fun n => measure_mono ?_)
        rintro z ⟨h1, h2⟩
        exact ⟨⟨h1.1, h2.1⟩, h1.2⟩
    _ ≤ _ := by
        letI : MeasurableSpace (Occurrence Γ) := ⊤
        have h5 := lintegral_liminf_le (μ := (Measure.count : Measure (Occurrence Γ))) (u := (atTop : Filter ℕ))
          (f := fun (n : ℕ) i => volume ((A i ∩ (fun z => z + h n) ⁻¹' A i) ∩ closedBall 0 1))
          fun n => measurable_of_countable _
        simpa only [lintegral_count] using h5

/-- **A loop through 0 passes through `w`.** -/
theorem same_of_invariant {ν : Measure LoopCollection} [IsProbabilityMeasure ν] (hd : ∀ᵐ Γ ∂ν, Γ.IsSimpleDisjoint)
    (hinv : ∀ z v w : ℂ, v ≠ 0 → w ≠ 0 → ∫⁻ Γ, two Γ z (z + v) ∂ν = ∫⁻ Γ, two Γ 0 w ∂ν)
    (hinv0 : ∀ z : ℂ, ∫⁻ Γ, two Γ z z ∂ν = ∫⁻ Γ, two Γ 0 0 ∂ν) {w : ℂ} (hw : w ≠ 0) :
    ∀ᵐ Γ ∂ν, Same Γ 0 0 → Same Γ 0 w := by
  set q := ∫⁻ Γ, two Γ 0 w ∂ν with hq
  set p := ∫⁻ Γ, two Γ 0 0 ∂ν with hp
  have hv0 : volume (closedBall (0 : ℂ) 1) ≠ 0 := (measure_closedBall_pos volume 0 one_pos).ne'
  have hv1 : volume (closedBall (0 : ℂ) 1) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hswap : ∀ v : ℂ, ∫⁻ Γ, (∫⁻ z in closedBall (0 : ℂ) 1, two Γ z (z + v)) ∂ν =
      ∫⁻ z in closedBall (0 : ℂ) 1, ∫⁻ Γ, two Γ z (z + v) ∂ν := fun v =>
    lintegral_lintegral_swap (measurable_two v).aemeasurable
  let h : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hh : Tendsto h atTop (𝓝 0) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hne : ∀ n, h n ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (by positivity)
  have h1 : p * volume (closedBall (0 : ℂ) 1) ≤ q * volume (closedBall (0 : ℂ) 1) := by
    calc p * volume (closedBall (0 : ℂ) 1) = ∫⁻ z in closedBall (0 : ℂ) 1, ∫⁻ Γ, two Γ z (z + 0) ∂ν := by
          simp only [add_zero, hinv0]; rw [setLIntegral_const]
      _ = ∫⁻ Γ, (∫⁻ z in closedBall (0 : ℂ) 1, two Γ z (z + 0)) ∂ν := (hswap 0).symm
      _ ≤ ∫⁻ Γ, liminf (fun n => ∫⁻ z in closedBall (0 : ℂ) 1, two Γ z (z + h n)) atTop ∂ν :=
          lintegral_mono fun Γ => two_shift Γ hh
      _ ≤ liminf (fun n => ∫⁻ Γ, (∫⁻ z in closedBall (0 : ℂ) 1, two Γ z (z + h n)) ∂ν) atTop :=
          lintegral_liminf_le fun n => (measurable_two (h n)).lintegral_prod_right'
      _ = q * volume (closedBall (0 : ℂ) 1) := by
          have : ∀ n, ∫⁻ Γ, (∫⁻ z in closedBall (0 : ℂ) 1, two Γ z (z + h n)) ∂ν = q * volume (closedBall (0 : ℂ) 1) := by
            intro n
            rw [hswap]
            simp only [fun z => hinv z (h n) w (hne n) hw]
            rw [setLIntegral_const]
          simp only [this]; exact liminf_const _
  have hpq : p ≤ q := (ENNReal.mul_le_mul_iff_left hv0 hv1).1 h1
  have hmeas : ∀ v : ℂ, Measurable fun Γ : LoopCollection => two Γ 0 v := fun v => by
    have := (measurable_two v).comp (measurable_id.prodMk (measurable_const (a := (0 : ℂ))))
    simpa [Function.comp_def] using this
  have hpf : q ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc q ≤ ∫⁻ _, 1 ∂ν := lintegral_mono_ae (hd.mono fun Γ hΓ => by
          by_cases h : Same Γ 0 w
          · rw [(two_eq_ite hΓ 0 w).1 h]
          · rw [(two_eq_ite hΓ 0 w).2 h]; exact bot_le)
      _ = 1 := by simp
  have h2 : (fun Γ => two Γ 0 w) =ᵐ[ν] fun Γ => two Γ 0 0 :=
    ae_eq_of_ae_le_of_lintegral_le (hd.mono fun Γ hΓ => two_le hΓ 0 w) hpf (hmeas 0).aemeasurable hpq
  filter_upwards [hd, h2] with Γ hΓ h3 h4
  by_contra h5
  rw [(two_eq_ite hΓ 0 w).2 h5, (two_eq_ite hΓ 0 0).1 h4] at h3
  exact zero_ne_one h3

#print axioms same_of_invariant
end CriticalFK.P618
