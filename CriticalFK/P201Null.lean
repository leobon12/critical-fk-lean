import CriticalFK.P25Unique
import CriticalFK.P25Small

/-! P201: a two-valued set of a bounded simply connected domain misses every fixed point. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint TopologicalSpace CriticalFK.S10
open SupercriticalConformalCovariance (IsConformalBijection)
open CriticalFK.P25
open scoped ENNReal
namespace CriticalFK.P201

theorem point_null {U : Window} (hU : BoundedDisk U) {c a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {Q : Measure (Fld U × Layer)} (hQ : TwoValuedCoupling U c a b Q) {q : ℂ} (hq : q ∈ U) :
    ∀ᵐ x ∂Q, q ∉ x.2.trace := by
  obtain ⟨φ, hφ⟩ := exists_chart hU
  have hQp : IsProbabilityMeasure Q := hQ.1
  set m := max a b with hm
  have m1 : a ≤ m := le_max_left _ _
  have m2 : b ≤ m := le_max_right _ _
  have hm0 : 0 < m := by linarith
  have q1 : |a| ≤ m := by rw [abs_of_pos ha]; linarith
  have q2 : |b| ≤ m := by rw [abs_of_pos hb]; linarith
  have e1 : (Q.map fun x : Fld U × Layer => (x.1, x.2)) = Q := by
    simp only [Prod.mk.eta]; exact Measure.map_id
  have hP : TwoValuedCoupling U c a b (Q.map fun x : Fld U × Layer => (x.1, x.2)) := e1.symm ▸ hQ
  have hA := lset hφ hU.2 (X := Prod.fst) (L := Prod.snd) measurable_fst measurable_snd hm0.le q1 q2 hP
  have hh := isGFF_fieldH hφ hU.2 (X := Prod.fst) measurable_fst hQ.2.1
  have hae := ae_layer (X := Prod.fst) (L := Prod.snd) measurable_fst measurable_snd hP
  set A : Fld U × Layer → Set ℂ := fun x => setH φ x.2.trace with hAd
  have hgood : ∀ᵐ z : ℂ, ∀ᵐ x ∂Q, z ∉ A x :=
    ae_notMem ((measurable_setH hφ).comp measurable_snd) hA.rel
      (hae.mono fun x h => setH_null hφ h.2.1)
  obtain ⟨p, hp, rfl⟩ := hφ.2.surjOn hq
  have hpi : 0 < p.im := hp
  -- the bound near the point
  set l : ℝ := m⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 hm0
  set s : ℝ := l ^ 2 / 2 with hs
  have hs0 : 0 < s := by positivity
  have key : ∀ r : ℝ, 0 < r → r < p.im / 2 →
      Q {x | p ∈ A x} ≤ ENNReal.ofReal (2 * (24 * r / (p.im / 2)) ^ s) := by
    intro r hr hrp
    obtain ⟨z, hz1, hz2⟩ : ∃ z ∈ ball p r, ∀ᵐ x ∂Q, z ∉ A x := by
      by_contra h
      push Not at h
      have h1 : ball p r ⊆ {z | ¬ ∀ᵐ x ∂Q, z ∉ A x} := fun z hz h2 => h z hz h2
      have h2 : volume (ball p r) = 0 := measure_mono_null h1 hgood
      exact (measure_ball_pos volume p hr).ne' h2
    have hzi : p.im / 2 ≤ z.im := by
      have h1 : |(z - p).im| ≤ ‖z - p‖ := Complex.abs_im_le_norm _
      have h2 : ‖z - p‖ < r := by rw [← dist_eq_norm]; exact hz1
      rw [Complex.sub_im] at h1
      linarith [(abs_lt.1 (h1.trans_lt h2)).1]
    have hz0 : 0 < z.im := by linarith
    have h3 := small_prob hh hA hz0 hz2 (l := l) (fun n => ae_of_all _ fun x => by
      rw [abs_mul, abs_of_pos hl0]
      have := mul_le_mul_of_nonneg_left (pt_bound hφ (c := c) hm0.le x.2 (dn n) (dn_pos n) z) hl0.le
      rwa [hl, inv_mul_cancel₀ hm0.ne'] at this) hr
    refine (measure_mono fun x hx => ?_).trans (h3.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro hF
      have h4 : p ∈ ball z r := by
        rw [mem_ball, dist_comm]; exact mem_ball.1 hz1
      exact disjoint_left.1 hF.2 hx h4
    · refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      refine Real.rpow_le_rpow (by positivity) ?_ hs0.le
      gcongr
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * (24 * r / (p.im / 2)) ^ s)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => 24 * r / (p.im / 2)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => 24 * r / (p.im / 2) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have h2 := ((Real.continuousAt_rpow_const 0 s (Or.inr hs0.le)).tendsto.comp h1).const_mul 2
    rw [Real.zero_rpow hs0.ne', mul_zero] at h2
    have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
    rwa [ENNReal.ofReal_zero] at h3
  have h0 : Q {x | p ∈ A x} = 0 := by
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    have : Iio (p.im / 2) ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [this, self_mem_nhdsWithin] with r hr1 hr2 using key r hr2 hr1
  have h5 : ∀ᵐ x ∂Q, p ∉ A x := by rw [ae_iff]; simpa using h0
  filter_upwards [h5] with x hx h
  exact hx ⟨hp, h⟩

end CriticalFK.P201
