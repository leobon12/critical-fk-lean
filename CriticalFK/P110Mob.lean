import CriticalFK.S05DefsSurfaces
import IGBlueprint.Lib.N13_1FinUniq
import IGBlueprint.Lib.N11_4TfcPla
import IGBlueprint.Lib.N78_MemberCut

/-! P110: the parent chart is an explicit Moebius map on the closed half-plane. -/
noncomputable section
open Set Filter Topology Complex Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P110

/-- Half-plane to disk, `0 ↦ x`, `1 ↦ x m`, `∞ ↦ x m²`. -/
def Mo (x m z : ℂ) : ℂ := x * m * (m * z + 1) / (z + m)

variable {x m : ℂ}

theorem mo_den (hm : 0 < m.im) {z : ℂ} (hz : 0 ≤ z.im) : z + m ≠ 0 := fun h => by
  have := congrArg Complex.im h
  rw [add_im, zero_im] at this; linarith

theorem mo_normSq (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) {z : ℂ} (hz : 0 ≤ z.im) :
    1 - ‖Mo x m z‖ ^ 2 = 4 * m.im * z.im / normSq (z + m) := by
  have hd := normSq_pos.2 (mo_den hm hz)
  have h1 : m.re * m.re + m.im * m.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hm1, one_pow]
  rw [Mo, norm_div, norm_mul, norm_mul, hx, hm1, one_mul, one_mul, div_pow, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne', one_mul]
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, one_re, one_im]
  linear_combination (1 - (z.re * z.re + z.im * z.im)) * h1

theorem mo_lt (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) {z : ℂ} (hz : 0 < z.im) :
    ‖Mo x m z‖ < 1 := by
  have h := mo_normSq hx hm1 hm hz.le
  have h2 : 0 < 4 * m.im * z.im / normSq (z + m) :=
    div_pos (by positivity) (normSq_pos.2 (mo_den hm hz.le))
  nlinarith [norm_nonneg (Mo x m z)]

theorem mo_real (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) {z : ℂ} (hz : z.im = 0) :
    ‖Mo x m z‖ = 1 := by
  have h := mo_normSq hx hm1 hm hz.ge
  rw [hz, mul_zero, zero_div] at h
  have : ‖Mo x m z‖ ^ 2 = 1 := by linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

theorem ne_zero_of_norm {x : ℂ} (hx : ‖x‖ = 1) : x ≠ 0 := by
  rintro rfl; simp at hx

theorem sq_ne (hm : 0 < m.im) (hm1 : ‖m‖ = 1) : 1 - m * m ≠ 0 := fun h => by
  have h1 : m * m = 1 := (sub_eq_zero.1 h).symm
  rcases mul_self_eq_one_iff.1 h1 with h | h <;> simp [h] at hm

theorem mo_inj (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) :
    InjOn (Mo x m) {z | 0 ≤ z.im} := by
  intro z hz w hw h
  have h1 := mo_den hm hz
  have h2 := mo_den hm hw
  have hc := mul_ne_zero (ne_zero_of_norm hx) (ne_zero_of_norm hm1)
  have h3 : x * m * (1 - m * m) * (w - z) = 0 := by
    rw [Mo, Mo, div_eq_div_iff h1 h2] at h
    linear_combination h
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h (mul_ne_zero hc (sq_ne hm hm1))
  · exact (sub_eq_zero.1 h).symm

theorem mo_ne (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) {z : ℂ} (hz : 0 ≤ z.im) :
    Mo x m z ≠ x * m ^ 2 := fun h => by
  have h1 := mo_den hm hz
  have hc := mul_ne_zero (ne_zero_of_norm hx) (ne_zero_of_norm hm1)
  rw [Mo, div_eq_iff h1] at h
  have : x * m * (1 - m * m) = 0 := by linear_combination h
  exact absurd this (mul_ne_zero hc (sq_ne hm hm1))

/-- The inverse of `Mo x m`. -/
def Mi (x m v : ℂ) : ℂ := m * (x - v) / (v - x * m ^ 2)

theorem mo_mi (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) {v : ℂ} (hv : v ≠ x * m ^ 2) :
    Mo x m (Mi x m v) = v := by
  have h1 : v - x * m ^ 2 ≠ 0 := sub_ne_zero.2 hv
  have hx0 := ne_zero_of_norm hx
  have hm0 := ne_zero_of_norm hm1
  have hs := sq_ne hm hm1
  have e1 : m * (x - v) / (v - x * m ^ 2) + m = m * x * (1 - m * m) / (v - x * m ^ 2) := by
    rw [div_add' _ _ _ h1]; congr 1; ring
  have e2 : m * (m * (x - v) / (v - x * m ^ 2)) + 1 = v * (1 - m * m) / (v - x * m ^ 2) := by
    rw [← mul_div_assoc, div_add' _ _ _ h1]; congr 1; ring
  have hc : m * x * (1 - m * m) ≠ 0 := mul_ne_zero (mul_ne_zero hm0 hx0) hs
  rw [Mo, Mi, e1, e2, ← mul_div_assoc, div_div_div_cancel_right₀ h1, div_eq_iff hc]
  ring

theorem mi_im (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) {v : ℂ} (hv : ‖v‖ < 1) :
    0 < (Mi x m v).im := by
  have hw : ‖x * m ^ 2‖ = 1 := by rw [norm_mul, norm_pow, hx, hm1]; norm_num
  have hne : v ≠ x * m ^ 2 := by rintro rfl; linarith
  have hd := normSq_pos.2 (sub_ne_zero.2 hne)
  have h1 : m.re * m.re + m.im * m.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hm1, one_pow]
  have h2 : x.re * x.re + x.im * x.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hx, one_pow]
  have h3 : v.re * v.re + v.im * v.im < 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) hv two_ne_zero
  have e : (Mi x m v).im = m.im * (1 - (v.re * v.re + v.im * v.im)) / normSq (v - x * m ^ 2) := by
    rw [Mi, div_im, ← sub_div]
    congr 1
    simp only [sub_re, sub_im, mul_re, mul_im, pow_two]
    linear_combination (m.im * (x.re * x.re + x.im * x.im) - m.im * (v.re * x.re + v.im * x.im) -
      m.re * (v.re * x.im - v.im * x.re)) * h1 + m.im * h2
  rw [e]
  exact div_pos (mul_pos hm (by linarith)) hd

theorem mo_bij (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) :
    BijOn (Mo x m) IGBlueprint.H IGBlueprint.D := by
  refine ⟨fun z hz => mem_ball_zero_iff.2 (mo_lt hx hm1 hm hz),
    (mo_inj hx hm1 hm).mono fun z (hz : 0 < z.im) => (le_of_lt hz : 0 ≤ z.im), fun v hv => ?_⟩
  have hv' := mem_ball_zero_iff.1 hv
  refine ⟨Mi x m v, mi_im hx hm1 hm hv', mo_mi hx hm1 hm ?_⟩
  rintro rfl
  rw [norm_mul, norm_pow, hx, hm1] at hv'; norm_num at hv'

theorem mo_cont (hm : 0 < m.im) {z : ℂ} (hz : 0 ≤ z.im) : DifferentiableAt ℂ (Mo x m) z :=
  (((differentiableAt_id.const_mul m).add_const 1).const_mul (x * m)).div
    (differentiableAt_id.add_const m) (mo_den hm hz)

theorem mo_infty : Tendsto (Mo x m) (Bornology.cobounded ℂ) (𝓝 (x * m ^ 2)) := by
  have h1 : Tendsto (fun z : ℂ => (z + m)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_add_const_cobounded m)
  have h2 : Tendsto (fun z : ℂ => x * m ^ 2 + x * m * (1 - m * m) * (z + m)⁻¹)
      (Bornology.cobounded ℂ) (𝓝 (x * m ^ 2 + x * m * (1 - m * m) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
  rw [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  have h3 : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ -m := by
    exact Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := -m))
  filter_upwards [h3] with z hz
  have : z + m ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
  rw [Mo]; field_simp; ring

/-- The map on the sphere. -/
def MoS (x m : ℂ) : SphereMap := fun p => p.elim (pt (x * m ^ 2)) fun z => pt (Mo x m z)

theorem moS_pt (z : ℂ) : MoS x m (pt z) = pt (Mo x m z) := rfl
theorem moS_pole : MoS x m pole = pt (x * m ^ 2) := rfl

theorem moS_chart (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) :
    ChordChart (MoS x m) disc (pt x) (pt (x * m ^ 2)) := by
  have hb := mo_bij hx hm1 hm
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hcont : ContinuousOn (MoS x m) (closure half) := by
    intro p hp
    induction p using OnePoint.rec with
    | infty =>
      refine ContinuousAt.continuousWithinAt ?_
      rw [OnePoint.continuousAt_infty']
      have : Tendsto (fun z => pt (Mo x m z)) (Bornology.cobounded ℂ) (𝓝 (pt (x * m ^ 2))) :=
        (hpt.tendsto _).comp mo_infty
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact this
    | coe z =>
      refine ContinuousAt.continuousWithinAt ?_
      rw [OnePoint.continuousAt_coe]
      have hz : 0 ≤ z.im := IGBlueprint.Lib.N11_4Tfc.pt_cl.1 hp
      exact hpt.continuousAt.comp (mo_cont hm hz).continuousAt
  refine ⟨⟨⟨IGBlueprint.Lib.N1_2.isRegion_half, IGBlueprint.Lib.N34_5Fin.isRegion_disc', ?_,
    hcont.mono subset_closure, ?_⟩, hcont⟩, ?_, rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hb.mapsTo hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
      exact congrArg pt (hb.injOn hz hw (OnePoint.coe_injective h))
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hb.surjOn hv
      exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro z ⟨w, hw, h⟩ -
    obtain rfl := OnePoint.coe_injective h
    exact mo_cont hm (le_of_lt hw)
  · rw [moS_pt]
    congr 1
    have := ne_zero_of_norm hm1
    rw [Mo, mul_zero, zero_add, zero_add, mul_one, mul_div_assoc, div_self this, mul_one]

/-- A chart with the three boundary values of `MoS x m` is `MoS x m`. -/
theorem chart_eq (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hm : 0 < m.im) {f : SphereMap}
    (hf : ChordChart f disc (pt x) (pt (x * m ^ 2))) (h1 : f (realPt 1) = pt (x * m)) :
    EqOn f (MoS x m) (closure half) := by
  have hg := moS_chart hx hm1 hm
  have hcl : ∀ y : ℝ, realPt y ∈ closure half := fun y =>
    IGBlueprint.Lib.N11_4Tfc.pt_cl.2 (by simp)
  have hinj : InjOn (MoS x m) (closure half) := by
    intro p hp q hq h
    induction p using OnePoint.rec with
    | infty =>
      induction q using OnePoint.rec with
      | infty => rfl
      | coe w =>
        exact absurd (OnePoint.coe_injective h).symm
          (mo_ne hx hm1 hm (IGBlueprint.Lib.N11_4Tfc.pt_cl.1 hq))
    | coe z =>
      have hz := IGBlueprint.Lib.N11_4Tfc.pt_cl.1 hp
      induction q using OnePoint.rec with
      | infty => exact absurd (OnePoint.coe_injective h) (mo_ne hx hm1 hm hz)
      | coe w =>
        exact congrArg _ (mo_inj hx hm1 hm hz (IGBlueprint.Lib.N11_4Tfc.pt_cl.1 hq)
          (OnePoint.coe_injective h))
  have h0 : pt 0 ∈ closure half := by simpa [realPt] using hcl 0
  have hU : pole ∉ disc := by rintro ⟨v, -, h⟩; exact OnePoint.coe_ne_infty v h
  have hpole : pole ∈ closure half := IGBlueprint.Lib.N17_2Chart.pole_mem
  obtain ⟨a, ha, hfa⟩ := IGBlueprint.Lib.N13_1Fin.chord_unique hU hf hg
    (fun p hp h => hinj hp h0 (h.trans hg.2.1.symm))
    (fun p hp h => hinj hp hpole (h.trans hg.2.2.symm))
  have ha1 : a = 1 := by
    have h2 := hfa (hcl 1)
    rw [h1, Function.comp_apply, realPt, IGBlueprint.Lib.N17_2Chart.aff_pt] at h2
    have h3 : MoS x m (realPt 1) = pt (x * m) := by
      rw [realPt, moS_pt]; congr 1
      have : (1 : ℂ) + m ≠ 0 := mo_den hm (by simp)
      rw [Mo, ofReal_one]; field_simp; ring
    have h4 : realPt a = realPt 1 := by
      refine hinj (hcl a) (hcl 1) ?_
      rw [h3, h2, realPt]; congr 2; simp
    have := OnePoint.coe_injective h4
    exact_mod_cast this
  intro p hp
  rw [hfa hp, ha1, Function.comp_apply]
  congr 1
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => exact (IGBlueprint.Lib.N17_2Chart.aff_pt 1 0 z).trans (by simp [pt])

end CriticalFK.P110
