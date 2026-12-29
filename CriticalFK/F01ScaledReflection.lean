import CriticalFK.F01AnnulusReflection

/-! Reflection at a circle of radius `r` fills the collar from `r²` to `1`. -/

noncomputable section
open Set Metric

namespace CriticalFK.F01

def scaledReflect (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  circleReflectExtension (fun w => f ((r : ℂ) * w)) (z / r)

theorem scaledReflect_outer {r : ℝ} (hr : 0 < r) (f : ℂ → ℂ) {z : ℂ}
    (hz : r ≤ ‖z‖) : scaledReflect r f z = f z := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hn : 1 ≤ ‖z / (r : ℂ)‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (le_div_iff₀ hr).mpr (by simpa using hz)
  rw [scaledReflect, circleReflectExtension_outer _ hn, mul_div_cancel₀ _ hrC]

theorem scale_mem_reciprocalAnnulus {r : ℝ} (hr : 0 < r) {z : ℂ} :
    z / (r : ℂ) ∈ reciprocalAnnulus r⁻¹ ↔ r ^ 2 < ‖z‖ ∧ ‖z‖ < 1 := by
  simp only [reciprocalAnnulus, mem_setOf_eq, inv_inv, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hr.le]
  rw [lt_div_iff₀ hr, div_lt_iff₀ hr, inv_mul_cancel₀ hr.ne']
  simp only [pow_two]

theorem mul_mem_outer_annulus {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : 1 ≤ ‖z‖ ∧ ‖z‖ < r⁻¹) : r ≤ ‖(r : ℂ) * z‖ ∧ ‖(r : ℂ) * z‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  constructor
  · nlinarith [hz.1]
  · calc r * ‖z‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hz.2 hr
      _ = 1 := mul_inv_cancel₀ hr.ne'

theorem scaledReflect_holomorphic {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {f : ℂ → ℂ}
    (hc : ContinuousOn f {z | r ≤ ‖z‖ ∧ ‖z‖ < 1})
    (hd : DifferentiableOn ℂ f {z | r < ‖z‖ ∧ ‖z‖ < 1})
    (hi : InjOn f {z | r ≤ ‖z‖ ∧ ‖z‖ < 1})
    (hb : ∀ z, ‖z‖ = r → ‖f z‖ = 1)
    (hs : ∀ z, r < ‖z‖ → ‖z‖ < 1 → 0 < ‖f z‖ ∧ ‖f z‖ < 1) :
    DifferentiableOn ℂ (scaledReflect r f) {z | r ^ 2 < ‖z‖ ∧ ‖z‖ < 1} ∧
      InjOn (scaledReflect r f) {z | r ^ 2 < ‖z‖ ∧ ‖z‖ < 1} ∧
      ∀ z, r ^ 2 < ‖z‖ → ‖z‖ < r → 1 < ‖scaledReflect r f z‖ := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let g : ℂ → ℂ := fun z => f ((r : ℂ) * z)
  have hmap : MapsTo (fun z : ℂ => (r : ℂ) * z)
      {z | 1 ≤ ‖z‖ ∧ ‖z‖ < r⁻¹} {z | r ≤ ‖z‖ ∧ ‖z‖ < 1} :=
    fun _ hz => mul_mem_outer_annulus hr hz
  have hgc : ContinuousOn g {z | 1 ≤ ‖z‖ ∧ ‖z‖ < r⁻¹} :=
    hc.comp (by fun_prop) hmap
  have hgd : DifferentiableOn ℂ g {z | 1 < ‖z‖ ∧ ‖z‖ < r⁻¹} := by
    apply hd.comp (by fun_prop)
    intro z hz
    have hn := hmap ⟨hz.1.le, hz.2⟩
    refine ⟨?_, hn.2⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    nlinarith [hz.1]
  have hgi : InjOn g {z | 1 ≤ ‖z‖ ∧ ‖z‖ < r⁻¹} :=
    fun z hz w hw he => mul_left_cancel₀ hrC (hi (hmap hz) (hmap hw) he)
  have hgb : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ = 1 := by
    intro z hz
    apply hb
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hz, mul_one]
  have hgs : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r⁻¹ → 0 < ‖g z‖ ∧ ‖g z‖ < 1 := by
    intro z hzl hzu
    apply hs
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      nlinarith
    · exact (hmap ⟨hzl.le, hzu⟩).2
  obtain ⟨hGd, hGi, _, hGs⟩ := reflect_outer_annulus ((one_lt_inv₀ hr).mpr hr1) hgc hgd hgi hgb hgs
  refine ⟨hGd.comp (by fun_prop) (fun z hz => (scale_mem_reciprocalAnnulus hr).mpr hz), ?_, ?_⟩
  · intro z hz w hw he
    exact (div_left_injective₀ hrC) (hGi ((scale_mem_reciprocalAnnulus hr).mpr hz)
      ((scale_mem_reciprocalAnnulus hr).mpr hw) he)
  · intro z hzl hzu
    apply (hGs (z / r) ((scale_mem_reciprocalAnnulus hr).mpr ⟨hzl, hzu.trans hr1⟩)).1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (div_lt_one hr).mpr hzu

end CriticalFK.F01
