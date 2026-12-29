import CriticalFK.P459Side
import MoT.FullVB
import CriticalFK.P149CornerLaw
import CriticalFK.P165Corner

/-! # P459, part 6: a path of `cornerMix` is 0 from its lifetime on -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P459
open S42

/-! ## The path is 0 from its lifetime on -/

theorem cornerMix_zero : ∀ᵐ q ∂cornerMix, ∀ t : ℝ≥0, q.2.1 ≤ (t : ℝ≥0∞) → q.2.2.val t = 0 := by
  have key : ∀ r : ℚ, ∀ᵐ q ∂cornerMix, q.2.1 ≤ ((r : ℝ).toNNReal : ℝ≥0∞) → q.2.2.val (r : ℝ).toNNReal = 0 := by
    intro r
    have hS : MeasurableSet {q : (S07.Side → ℝ) × S07.CornerPath | ¬ (q.2.1 ≤ ((r : ℝ).toNNReal : ℝ≥0∞) → q.2.2.val (r : ℝ).toNNReal = 0)} := by
      have m1 : Measurable fun q : (S07.Side → ℝ) × S07.CornerPath => q.2.2.val (r : ℝ).toNNReal :=
        (measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_snd.snd)
      have m0 : Measurable fun q : (S07.Side → ℝ) × S07.CornerPath => q.2.1 := measurable_snd.fst
      have m2 : MeasurableSet {q : (S07.Side → ℝ) × S07.CornerPath | q.2.1 ≤ ((r : ℝ).toNNReal : ℝ≥0∞)} :=
        measurableSet_le m0 measurable_const
      have m3 := m1 (measurableSet_singleton (0 : ℝ × ℝ))
      convert m2.inter m3.compl using 1
      ext q
      simp
    have hK : Measurable fun z : S07.Side → ℝ => (S07.cornerLaw (z .left, z .right)).map fun v => (z, v) := by
      have hc : Measurable fun z : S07.Side → ℝ => S07.cornerLaw (z .left, z .right) :=
        (P165.measurable_cornerLaw P149.L5_1_of).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
      let κ : Kernel (S07.Side → ℝ) S07.CornerPath := ⟨_, hc⟩
      have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun z => P165.cornerLaw_mass P149.L5_1_of _⟩⟩
      refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      have e : (fun z : S07.Side → ℝ => ((S07.cornerLaw (z .left, z .right)).map fun v => (z, v)) s) =
          fun z => κ z (Prod.mk z ⁻¹' s) := funext fun z => Measure.map_apply measurable_prodMk_left hs
      rw [e]; exact Kernel.measurable_kernel_prodMk_left hs
    rw [ae_iff, cornerMix, Measure.bind_apply hS hK.aemeasurable]
    refine (lintegral_eq_zero_iff ((Measure.measurable_coe hS).comp hK)).2 ?_
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with z hz
    have hq : ((z .left, z .right) : ℝ × ℝ) ∈ F04.positiveQuadrant := ⟨hz .left trivial, hz .right trivial⟩
    show ((S07.cornerLaw (z .left, z .right)).map fun v => (z, v)) _ = 0
    rw [Measure.map_apply measurable_prodMk_left hS]
    have := ((P149.L5_1_of).2 _ hq).1.2.2.1
    refine measure_mono_null ?_ this
    intro v hv hgood
    exact hv fun h => hgood.2.2.2.2 _ h
  filter_upwards [ae_all_iff.2 key] with q hq t ht
  have hr : Tendsto (fun x : ℝ => q.2.2.val x.toNNReal) (𝓝[>] (t : ℝ)) (𝓝 (q.2.2.val t)) := by
    refine (q.2.2.property.isRightContinuous t).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (continuous_real_toNNReal.tendsto (t : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (t : ℝ)))
      rwa [Real.toNNReal_coe] at this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.lt_toNNReal_iff_coe_lt.2 hs
  have hd : ∃ᶠ x in 𝓝[>] (t : ℝ), x ∈ range ((↑) : ℚ → ℝ) := by
    rw [frequently_nhdsWithin_iff, frequently_iff]
    intro U hU
    obtain ⟨b, hb, hbU⟩ := exists_Ico_subset_of_mem_nhds hU (exists_gt _)
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn hb
    exact ⟨r, hbU ⟨h1.le, h2⟩, ⟨r, rfl⟩, h1⟩
  have h0 : ∃ᶠ x in 𝓝[>] (t : ℝ), q.2.2.val x.toNNReal ∈ ({0} : Set (ℝ × ℝ)) := by
    refine (hd.and_eventually self_mem_nhdsWithin).mono ?_
    rintro _ ⟨⟨r, rfl⟩, hx⟩
    refine hq r (ht.trans (ENNReal.coe_le_coe.2 ?_))
    exact NNReal.le_toNNReal_of_coe_le (le_of_lt hx)
  have := isClosed_singleton.mem_of_frequently_of_tendsto h0 hr
  simpa using this

end CriticalFK.P459
