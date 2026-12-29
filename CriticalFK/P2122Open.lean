import CriticalFK.P564Vanish
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! P2122: open sets under weak limits of finite measures, and a comparison through a countable key. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction ENNReal
namespace CriticalFK.P2122

theorem mass_open {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [PseudoMetrizableSpace X] [BorelSpace X]
    {μ : ℕ → Measure X} {ν : Measure X} (hμ : ∀ j, IsFiniteMeasure (μ j)) (hν : IsFiniteMeasure ν)
    (hlim : ∀ f : X →ᵇ ℝ, Tendsto (fun j => ∫ x, f x ∂μ j) atTop (𝓝 (∫ x, f x ∂ν)))
    {G : Set X} (hG : IsOpen G) {r : ℝ} (hr : ∀ᶠ j in atTop, (μ j).real G ≤ r) : ν.real G ≤ r := by
  let _ := pseudoMetrizableSpacePseudoMetric X
  let M : ℕ → FiniteMeasure X := fun j => ⟨μ j,hμ j⟩
  let N : FiniteMeasure X := ⟨ν,hν⟩
  have hM : Tendsto M atTop (𝓝 N) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 hlim
  have h1 := FiniteMeasure.limsup_measure_closed_le_of_tendsto hM hG.isClosed_compl
  have h2 : Tendsto (fun j => (μ j).real univ) atTop (𝓝 (ν.real univ)) := by
    simpa using hlim (BoundedContinuousFunction.const X 1)
  by_contra hlt
  push Not at hlt
  set η := (ν.real G - r) / 3 with hη
  have hη0 : 0 < η := by simp only [η]; linarith
  have h3 : ν Gᶜ < ENNReal.ofReal (ν.real Gᶜ + η) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν Gᶜ)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by have := measureReal_nonneg (μ := ν) (s := Gᶜ); linarith)).2 (by
      change ν.real Gᶜ < _; linarith)
  have h4 := eventually_lt_of_limsup_lt (h1.trans_lt h3)
  obtain ⟨j,j1,j2,j3⟩ := (hr.and (h4.and (h2.eventually (lt_mem_nhds (show ν.real univ - η < _ by linarith))))).exists
  have j4 : (μ j).real Gᶜ < ν.real Gᶜ + η := by
    have := measureReal_nonneg (μ := ν) (s := Gᶜ)
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top (μ j) _)).1 j2
  have e1 := measureReal_add_measureReal_compl (μ := μ j) hG.measurableSet
  have e2 := measureReal_add_measureReal_compl (μ := ν) hG.measurableSet
  linarith

open ProbabilityTheory in
/-- If the set S has conditional probability at least 1/2 at every key in K, then the mass of K is at most twice the mass of S. -/
theorem mass_keys {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    {μ : Measure Z} [IsFiniteMeasure μ] {k : Z → A} (hk : Measurable k) {S : Set Z} (hS : MeasurableSet S) {K : Set A}
    (h : ∀ a ∈ K, μ (k ⁻¹' {a}) ≠ 0 → 1/2 ≤ (μ[|k ⁻¹' {a}]) S) : μ (k ⁻¹' K) ≤ 2 * μ S := by
  have e : k ⁻¹' K = ⋃ a : K, k ⁻¹' {(a:A)} := by ext; simp
  have hd : Pairwise (Function.onFun Disjoint fun a : K => k ⁻¹' {(a:A)}) := fun a b hab =>
    disjoint_left.2 fun z hz hz' => hab (Subtype.ext ((show k z = a from hz).symm.trans hz'))
  have hm : ∀ a : A, MeasurableSet (k ⁻¹' {a}) := fun a => hk (measurableSet_singleton a)
  rw [e, measure_iUnion hd fun a => hm a]
  calc ∑' a : K, μ (k ⁻¹' {(a:A)}) ≤ ∑' a : K, 2 * μ (k ⁻¹' {(a:A)} ∩ S) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases h0 : μ (k ⁻¹' {(a:A)}) = 0
        · rw [h0]; exact zero_le
        have h1 := h a a.2 h0
        rw [cond_apply (hm a), mul_comm] at h1
        have h2 : 1/2 * μ (k ⁻¹' {(a:A)}) ≤ μ (k ⁻¹' {(a:A)} ∩ S) := by
          have := mul_le_mul_left h1 (μ (k ⁻¹' {(a:A)}))
          rwa [mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), mul_one] at this
        calc μ (k ⁻¹' {(a:A)}) = 2 * (1/2 * μ (k ⁻¹' {(a:A)})) := by
              rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
          _ ≤ _ := mul_le_mul_right h2 2
    _ = 2 * ∑' a : K, μ (k ⁻¹' {(a:A)} ∩ S) := ENNReal.tsum_mul_left
    _ = 2 * μ (⋃ a : K, k ⁻¹' {(a:A)} ∩ S) := by
        rw [measure_iUnion (fun a b hab => (hd hab).mono inter_subset_left inter_subset_left) fun a => (hm a).inter hS]
    _ ≤ _ := mul_le_mul_right (measure_mono (iUnion_subset fun a => inter_subset_right)) 2

end CriticalFK.P2122
