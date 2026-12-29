import CriticalFK.P110Raw
import CriticalFK.P101Chart
import CriticalFK.P88Mark

/-! P110: hyperbolic disks and the chart with two marks, under automorphisms of the disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Real ComplexConjugate
namespace CriticalFK.P110
open CriticalFK.S04 CriticalFK.S05

/-- The points at pseudo-hyperbolic distance less than `R` from `a`. -/
def ph (R : ℝ) (a : ℂ) : Set ℂ := {w | ‖w - a‖ < R * ‖1 - conj a * w‖}

theorem aut_sub (g : DiskAut) {p q : ℂ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    autMap g p - autMap g q = g.1.2 * ((1 - Complex.normSq g.1.1 : ℝ) : ℂ) * (p - q) / ((1 - conj g.1.1 * p) * (1 - conj g.1.1 * q)) := by
  have h1 := P88.one_sub_ne g.2.1 hp
  have h2 := P88.one_sub_ne g.2.1 hq
  rw [P88.autMap_def, P88.autMap_def, div_sub_div _ _ h1 h2]
  congr 1
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  ring

theorem ph_ratio {R : ℝ} (hR : 0 ≤ R) (a w : ℂ) : w ∈ ph R a ↔
    Complex.normSq (w - a) < R ^ 2 * Complex.normSq (1 - conj a * w) := by
  unfold ph
  rw [mem_ofPred_eq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← mul_pow]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _)) two_ne_zero).symm

/-- Automorphisms preserve the distance. -/
theorem ph_aut (g : DiskAut) {R : ℝ} (hR : 0 ≤ R) {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    autMap g w ∈ ph R (autMap g a) ↔ w ∈ ph R a := by
  rw [ph_ratio hR, ph_ratio hR]
  have h1 := P88.one_sub_ne g.2.1 hw
  have h2 := P88.one_sub_ne g.2.1 ha.le
  have n1 := Complex.normSq_pos.2 h1
  have n2 := Complex.normSq_pos.2 h2
  have hu : Complex.normSq g.1.2 = 1 := by rw [Complex.normSq_eq_norm_sq, g.2.2]; norm_num
  have hk : 0 < 1 - Complex.normSq g.1.1 := sub_pos.2 (P88.normSq_lt.2 g.2.1)
  set k := 1 - Complex.normSq g.1.1 with hkdef
  set D := Complex.normSq (1 - conj g.1.1 * w) * Complex.normSq (1 - conj g.1.1 * a) with hD
  have hDp : 0 < D := mul_pos n1 n2
  have e1 : Complex.normSq (autMap g w - autMap g a) = k ^ 2 / D * Complex.normSq (w - a) := by
    rw [aut_sub g hw ha.le, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, hu, Complex.normSq_ofReal]
    rw [← hkdef, ← hD]; ring
  have e2 : Complex.normSq (1 - conj (autMap g a) * autMap g w) = k ^ 2 / D * Complex.normSq (1 - conj a * w) := by
    have k1 := P88.key_sq (autMap g a) (autMap g w)
    have k2 := P88.key_sq a w
    rw [P88.autMap_normSq g hw, P88.autMap_normSq g ha.le, ← hkdef, e1] at k1
    have h5 : Complex.normSq (1 - conj a * w) = Complex.normSq (w - a) + (1 - Complex.normSq a) * (1 - Complex.normSq w) := by linarith
    have h6 : Complex.normSq (1 - conj (autMap g a) * autMap g w) = k ^ 2 / D * Complex.normSq (w - a) +
      k * (1 - Complex.normSq a) / Complex.normSq (1 - conj g.1.1 * a) * (k * (1 - Complex.normSq w) / Complex.normSq (1 - conj g.1.1 * w)) := by linarith
    rw [h6, h5, hD]
    field_simp
  rw [e1, e2, mul_left_comm]
  exact mul_lt_mul_iff_right₀ (by positivity)

theorem ph_zero {R : ℝ} {w : ℂ} : w ∈ ph R 0 ↔ ‖w‖ < R := by simp [ph]

/-- **No escape.** A centre whose hyperbolic disk meets a fixed disk stays in a fixed disk. -/
theorem ph_bound {R ρ : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (hρ : ρ < 1) {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < ρ) (h : w ∈ ph R a) :
    ‖a‖ ^ 2 < 1 - (1 - R ^ 2) * (1 - ρ) ^ 2 := by
  rw [ph_ratio hR] at h
  have k := P88.key_sq a w
  have hw0 : 0 ≤ Complex.normSq w := Complex.normSq_nonneg _
  have ha1 : 0 < 1 - Complex.normSq a := sub_pos.2 (P88.normSq_lt.2 ha)
  have h1 : 1 - ρ ≤ ‖1 - conj a * w‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (conj a * w)
    rw [norm_one, norm_mul, RCLike.norm_conj] at h2
    nlinarith [norm_nonneg a, norm_nonneg w]
  have h2 : (1 - ρ) ^ 2 ≤ Complex.normSq (1 - conj a * w) := by
    rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (by linarith) h1 2
  have h3 : (1 - R ^ 2) * Complex.normSq (1 - conj a * w) < (1 - Complex.normSq a) * (1 - Complex.normSq w) := by linarith
  have h4 : (1 - R ^ 2) * (1 - ρ) ^ 2 ≤ (1 - R ^ 2) * Complex.normSq (1 - conj a * w) :=
    mul_le_mul_of_nonneg_left h2 (by nlinarith)
  rw [← Complex.normSq_eq_norm_sq]
  nlinarith

/-! ### The chart with two marks -/

theorem real_pos {k : ℂ} (h : ∀ z : ℂ, 0 < z.im → 0 < (k * z).im) : ∃ t : ℝ, k = Real.exp t := by
  have h1 : 0 < k.re := by simpa using h Complex.I (by simp)
  have h2 : k.im = 0 := by
    by_contra hne
    have h3 := h (((-(k.re + 1) / k.im : ℝ) : ℂ) + Complex.I) (by simp)
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h3
    rw [show k.im * (-(k.re + 1) / k.im + 0) = -(k.re + 1) by field_simp; ring] at h3
    linarith
  exact ⟨Real.log k.re, by rw [Real.exp_log h1]; exact Complex.ext (by simp) (by simp [h2])⟩

/-- **The chart with two marks under an automorphism.** -/
theorem mo_aut (g : DiskAut) {x b : ℂ} (hx : ‖x‖ = 1) (hb : ‖b‖ = 1) (h : x ≠ b) :
    ∃ t : ℝ, ∀ z : ℂ, 0 ≤ z.im → autMap g (Mo x (mid x b) z) = Mo (autMap g x) (mid (autMap g x) (autMap g b)) (Real.exp t * z) := by
  have hx' := P88.autMap_circle g hx
  have hb' := P88.autMap_circle g hb
  have hinj : autMap g x ≠ autMap g b := fun e => h (P88.aut_inj g hx.le hb.le e)
  have hm := mid_im hx hb h
  have hm' := mid_im hx' hb' hinj
  have hm1 := mid_norm x b
  have hm1' := mid_norm (autMap g x) (autMap g b)
  have hsq := mid_sq hx hb
  have hsq' := mid_sq hx' hb'
  set m := mid x b
  set m' := mid (autMap g x) (autMap g b)
  have hm0 := ne_zero_of_norm hm1
  have hm0' := ne_zero_of_norm hm1'
  have dx := P88.one_sub_ne g.2.1 hx.le
  have db := P88.one_sub_ne g.2.1 hb.le
  set k : ℂ := m' / m * ((1 - conj g.1.1 * b) / (1 - conj g.1.1 * x)) with hk
  have hg2 : g.1.2 ≠ 0 := ne_zero_of_norm g.2.2
  have hg1 : ((1 - Complex.normSq g.1.1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.2 (P88.normSq_lt.2 g.2.1)).ne'
  -- the inverse chart at the image
  have key : ∀ z : ℂ, 0 ≤ z.im → Mi (autMap g x) m' (autMap g (Mo x m z)) = k * z ∧ autMap g (Mo x m z) ≠ autMap g x * m' ^ 2 := fun z hz => by
    have hv : ‖Mo x m z‖ ≤ 1 := by
      rcases hz.eq_or_lt with h' | h'
      · exact (mo_real hx hm1 hm h'.symm).le
      · exact (mo_lt hx hm1 hm h').le
    have hvb : Mo x m z ≠ b := by rw [← hsq]; exact mo_ne hx hm1 hm hz
    have hne : autMap g (Mo x m z) ≠ autMap g x * m' ^ 2 := by
      rw [hsq']; exact fun e => hvb (P88.aut_inj g hv hb.le e)
    refine ⟨?_, hne⟩
    have dv := P88.one_sub_ne g.2.1 hv
    have hd := mo_den hm hz
    have hs := sq_ne hm hm1
    have hs' : 1 - m ^ 2 ≠ 0 := by rw [pow_two]; exact hs
    have hx0 := ne_zero_of_norm hx
    have e1 : x - Mo x m z = x * z * (1 - m * m) / (z + m) := by unfold Mo; field_simp; ring
    have e2 : Mo x m z - b = x * m * (1 - m * m) / (z + m) := by rw [← hsq]; unfold Mo; field_simp; ring
    unfold Mi
    rw [hsq', aut_sub g hx.le hv, aut_sub g hv hb.le, e1, e2, hk]
    field_simp
  obtain ⟨t, ht⟩ := real_pos (k := k) fun z hz => by
    rw [← (key z hz.le).1]
    exact mi_im hx' hm1' hm' (P88.autMap_lt g (mo_lt hx hm1 hm hz))
  refine ⟨t, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := key z hz
  rw [← ht, ← h1, mo_mi hx' hm1' hm' h2]

end CriticalFK.P110
