import CriticalFK.P564Varying
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Bounded functions which are small near almost every limit of converging readings. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction ENNReal
namespace CriticalFK.P564

theorem integral_vanish {Z X : Type*} [MeasurableSpace Z] [TopologicalSpace X] [MeasurableSpace X]
    [PseudoMetrizableSpace X] [BorelSpace X]
    {ν : ℕ → Measure Z} (hν : ∀ j, IsProbabilityMeasure (ν j)) {y : ℕ → Z → X}
    (hy : ∀ j, Measurable (y j)) {q : Measure X} (hq : IsProbabilityMeasure q)
    (hlim : ∀ f : X →ᵇ ℝ, Tendsto (fun j => ∫ z, f (y j z) ∂ν j) atTop (𝓝 (∫ x, f x ∂q)))
    {d : ℕ → Z → ℝ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ j z, |d j z| ≤ C)
    (h : ∀ᵐ x ∂q, ∀ ε > 0, ∃ U ∈ 𝓝 x, ∃ N : ℕ, ∀ j ≥ N, ∀ z, y j z ∈ U → |d j z| ≤ ε) :
    Tendsto (fun j => ∫ z, d j z ∂ν j) atTop (𝓝 0) := by
  let _ := pseudoMetrizableSpacePseudoMetric X
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ := δ / (2 * (C + 1))
  have hε : 0 < ε := by positivity
  let O : ℕ → Set X := fun n =>
    ⋃₀ {U | IsOpen U ∧ ∀ j ≥ n, ∀ z, y j z ∈ U → |d j z| ≤ ε}
  have hO : ∀ n, IsOpen (O n) := fun n => isOpen_sUnion fun U hU => hU.1
  have hmono : Monotone O := fun a b hab =>
    sUnion_subset_sUnion fun U hU => ⟨hU.1, fun j hj => hU.2 j (hab.trans hj)⟩
  have hsmall : ∀ n, ∀ j ≥ n, ∀ z, y j z ∈ O n → |d j z| ≤ ε := by
    rintro n j hj z ⟨U,hU,hz⟩
    exact hU.2 j hj z hz
  have hone : q (⋃ n, O n) = 1 := by
    rw [← measure_univ (μ := q)]
    refine measure_congr (eventuallyEqSet_univ.2 (h.mono fun x hx => ?_))
    obtain ⟨U,hU,N,hN⟩ := hx ε hε
    exact mem_iUnion.2 ⟨N,interior U,⟨isOpen_interior,fun j hj z hz =>
      hN j hj z (interior_subset hz)⟩,mem_interior_iff_mem_nhds.2 hU⟩
  have hlt : 1 - ENNReal.ofReal ε < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.2 hε).ne'
  obtain ⟨n,hn⟩ := ((tendsto_measure_iUnion_atTop hmono).eventually
    (lt_mem_nhds (hone ▸ hlt : 1 - ENNReal.ofReal ε < q (⋃ n, O n)))).exists
  let P' : ℕ → ProbabilityMeasure X := fun j => ⟨(ν j).map (y j),
    ⟨by rw [Measure.map_apply (hy j) .univ, preimage_univ]; exact measure_univ⟩⟩
  let Q' : ProbabilityMeasure X := ⟨q,hq⟩
  have hP : Tendsto P' atTop (𝓝 Q') := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
    refine (hlim g).congr fun j => ?_
    exact (integral_map (hy j).aemeasurable g.continuous.measurable.aestronglyMeasurable).symm
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP (hO n)
  filter_upwards [eventually_lt_of_lt_liminf (hn.trans_le hle), eventually_ge_atTop n]
    with j h1 hj
  let B : Set Z := y j ⁻¹' O n
  have hB : MeasurableSet B := hy j (hO n).measurableSet
  have h2 : 1 - ENNReal.ofReal ε < ν j B := by
    have h3 : (P' j : Measure X) (O n) = ν j B := Measure.map_apply (hy j) (hO n).measurableSet
    exact h3 ▸ h1
  have hBc : (ν j).real Bᶜ ≤ ε := by
    refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
    rw [prob_compl_eq_one_sub hB]
    refine tsub_le_iff_right.2 ?_
    rw [add_comm]
    exact tsub_le_iff_right.1 h2.le
  have hint : ‖∫ z, d j z ∂ν j‖ ≤ ∫ z, (ε + Bᶜ.indicator (fun _ => C) z) ∂ν j := by
    refine norm_integral_le_of_norm_le
      ((integrable_const _).add ((integrable_const _).indicator hB.compl)) (.of_forall fun z => ?_)
    by_cases hz : z ∈ B
    · rw [indicator_of_notMem (notMem_compl_iff.2 hz), add_zero]
      exact hsmall n j hj z hz
    · rw [indicator_of_mem hz]
      exact (hd j z).trans (le_add_of_nonneg_left hε.le)
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hB.compl),
    integral_indicator_const _ hB.compl] at hint
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  rw [dist_zero_right]
  have h5 : (ν j).real Bᶜ * C ≤ ε * C := mul_le_mul_of_nonneg_right hBc hC
  have h6 : ε * (C + 1) = δ / 2 := by simp only [ε]; field_simp
  linarith [half_lt_self hδ, hint]

#print axioms integral_vanish
end CriticalFK.P564
