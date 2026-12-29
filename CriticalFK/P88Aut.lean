import CriticalFK.S04DefsCharts

/-! P88, part B: the automorphisms of the disk. Explicit product and inverse,
uniqueness of the parameter, and `autComp` is the product. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical ComplexConjugate

namespace CriticalFK.P88
open S04

theorem unit_mul_conj {u : ℂ} (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num

theorem one_sub_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - conj a * z ≠ 0 := fun h => by
  have h1 : ‖conj a * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

theorem one_add_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 + conj a * z ≠ 0 := by
  have := one_sub_ne (z := -z) ha (by rwa [norm_neg])
  rwa [mul_neg, sub_neg_eq_add] at this

/-- `|1 - ā z|² - |z - a|² = (1 - |a|²)(1 - |z|²)`. -/
theorem key_sq (a z : ℂ) : Complex.normSq (1 - conj a * z) - Complex.normSq (z - a) =
    (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.conj_re, Complex.conj_im]
  ring

theorem autMap_def (g : DiskAut) (z : ℂ) : autMap g z = g.1.2 * (z - g.1.1) / (1 - conj g.1.1 * z) := rfl

theorem autMap_normSq (g : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - Complex.normSq (autMap g z) =
      (1 - Complex.normSq g.1.1) * (1 - Complex.normSq z) / Complex.normSq (1 - conj g.1.1 * z) := by
  have h0 : Complex.normSq (1 - conj g.1.1 * z) ≠ 0 := (Complex.normSq_pos.2 (one_sub_ne g.2.1 hz)).ne'
  have hu : Complex.normSq g.1.2 = 1 := by rw [Complex.normSq_eq_norm_sq, g.2.2]; norm_num
  rw [autMap_def, Complex.normSq_div, Complex.normSq_mul, hu, one_mul, ← key_sq, sub_div, div_self h0]

theorem normSq_lt {a : ℂ} : Complex.normSq a < 1 ↔ ‖a‖ < 1 := by
  rw [Complex.normSq_eq_norm_sq]; exact sq_lt_one_iff₀ (norm_nonneg a)

theorem normSq_le {a : ℂ} : Complex.normSq a ≤ 1 ↔ ‖a‖ ≤ 1 := by
  rw [Complex.normSq_eq_norm_sq]; exact sq_le_one_iff₀ (norm_nonneg a)

theorem autMap_le (g : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖autMap g z‖ ≤ 1 := by
  rw [← normSq_le]
  have h := autMap_normSq g hz
  have : 0 ≤ (1 - Complex.normSq g.1.1) * (1 - Complex.normSq z) / Complex.normSq (1 - conj g.1.1 * z) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 (normSq_lt.2 g.2.1).le) (sub_nonneg.2 (normSq_le.2 hz))) (Complex.normSq_nonneg _)
  linarith

theorem autMap_lt (g : DiskAut) {z : ℂ} (hz : ‖z‖ < 1) : ‖autMap g z‖ < 1 := by
  rw [← normSq_lt]
  have h := autMap_normSq g hz.le
  have : 0 < (1 - Complex.normSq g.1.1) * (1 - Complex.normSq z) / Complex.normSq (1 - conj g.1.1 * z) :=
    div_pos (mul_pos (sub_pos.2 (normSq_lt.2 g.2.1)) (sub_pos.2 (normSq_lt.2 hz)))
      (Complex.normSq_pos.2 (one_sub_ne g.2.1 hz.le))
  linarith

theorem autMap_circle (g : DiskAut) {z : ℂ} (hz : ‖z‖ = 1) : ‖autMap g z‖ = 1 := by
  have h := autMap_normSq g hz.le
  have h1 : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz]; norm_num
  rw [h1, sub_self, mul_zero, zero_div, sub_eq_zero, Complex.normSq_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h.symm

/-! ### Inverse -/

def autI (g : DiskAut) : DiskAut := ⟨(-(g.1.2 * g.1.1), conj g.1.2), by
  constructor
  · simp only [norm_neg, norm_mul, g.2.2, one_mul]; exact g.2.1
  · simp only [RCLike.norm_conj]; exact g.2.2⟩

theorem unit_ne (g : DiskAut) : g.1.2 ≠ 0 := fun h => by have := g.2.2; rw [h, norm_zero] at this; exact zero_ne_one this

theorem unit_inv (g : DiskAut) : g.1.2⁻¹ = conj g.1.2 := by
  exact inv_eq_of_mul_eq_one_right (unit_mul_conj g.2.2)

theorem autInv_eq (g : DiskAut) (z : ℂ) : autInv g z = autMap (autI g) z := by
  unfold autInv
  rw [autMap_def]
  simp only [autI, div_eq_mul_inv z, unit_inv g, map_neg, map_mul, Complex.star_def]
  have h := unit_mul_conj g.2.2
  congr 1
  · linear_combination (-g.1.1) * h
  · ring

theorem autInv_autMap (g : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : autInv g (autMap g z) = z := by
  have hu := unit_ne g
  have h0 := one_sub_ne g.2.1 hz
  have e : autMap g z / g.1.2 = (z - g.1.1) / (1 - conj g.1.1 * z) := by rw [autMap_def]; field_simp
  have h1 : 1 - conj g.1.1 * g.1.1 ≠ 0 := one_sub_ne g.2.1 g.2.1.le
  have h0' : 1 - z * conj g.1.1 ≠ 0 := by rwa [mul_comm z]
  have h1' : 1 - g.1.1 * conj g.1.1 ≠ 0 := by rwa [mul_comm g.1.1]
  unfold autInv
  rw [e, Complex.star_def]
  have h2 : (z - g.1.1) / (1 - conj g.1.1 * z) + g.1.1 = z * (1 - conj g.1.1 * g.1.1) / (1 - conj g.1.1 * z) := by
    field_simp; ring
  have h3 : 1 + conj g.1.1 * ((z - g.1.1) / (1 - conj g.1.1 * z)) = (1 - conj g.1.1 * g.1.1) / (1 - conj g.1.1 * z) := by
    field_simp; ring
  rw [h2, h3]
  field_simp

theorem autI_autI (g : DiskAut) : autI (autI g) = g := by
  apply Subtype.ext
  have h := unit_mul_conj g.2.2
  refine Prod.ext ?_ ?_
  · simp only [autI]
    linear_combination g.1.1 * h
  · simp [autI]

theorem autMap_autInv (g : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : autMap g (autInv g z) = z := by
  have h := autInv_autMap (autI g) hz
  rwa [autInv_eq, autI_autI, ← autInv_eq] at h

/-! ### Uniqueness and product -/

theorem aut_ext {g h : DiskAut} (H : ∀ z ∈ Metric.closedBall (0:ℂ) 1, autMap g z = autMap h z) : g = h := by
  have hb : ∀ {z : ℂ}, ‖z‖ ≤ 1 → z ∈ Metric.closedBall (0:ℂ) 1 := fun h => by simpa using h
  have h1 := H g.1.1 (hb g.2.1.le)
  have e1 : g.1.1 = h.1.1 := by
    rw [autMap_def, sub_self, mul_zero, zero_div, autMap_def, eq_comm, div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (unit_ne h))
    · exact absurd h1 (one_sub_ne h.2.1 g.2.1.le)
  have h2 := H 1 (hb (by simp))
  have h3 : (1:ℂ) - h.1.1 ≠ 0 := fun h4 => by
    have := h.2.1; rw [← sub_eq_zero.1 h4, norm_one] at this; exact lt_irrefl _ this
  have h4 := one_sub_ne h.2.1 (z := 1) (by simp)
  rw [autMap_def, autMap_def, e1, div_left_inj' h4] at h2
  exact Subtype.ext (Prod.ext e1 (mul_right_cancel₀ h3 h2))

def autM (g h : DiskAut) : DiskAut := ⟨(autInv h g.1.1,
    g.1.2 * h.1.2 * ((1 + g.1.1 * conj (h.1.2 * h.1.1)) / (1 + conj g.1.1 * (h.1.2 * h.1.1)))), by
  constructor
  · rw [autInv_eq]; exact autMap_lt _ g.2.1
  · have h0 : 1 + conj g.1.1 * (h.1.2 * h.1.1) ≠ 0 :=
      one_add_ne g.2.1 (by rw [norm_mul, h.2.2, one_mul]; exact h.2.1.le)
    have e : 1 + g.1.1 * conj (h.1.2 * h.1.1) = conj (1 + conj g.1.1 * (h.1.2 * h.1.1)) := by simp
    simp only
    rw [e, norm_mul, norm_mul, g.2.2, h.2.2, norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 h0)]
    norm_num⟩

theorem frac_aux {u v w p q r D N : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hD : D ≠ 0) (h : v * w = 1) :
    u * v * (p / q) * (w * N / p) / (D / q) = u * (N / r) / (D / r) := by
  have e : u * v * (p / q) * (w * N / p) / (D / q) = (v * w) * (u * N / D) := by field_simp
  rw [e, h]; field_simp

theorem autM_map (g h : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : autMap (autM g h) z = autMap g (autMap h z) := by
  obtain ⟨⟨a, u⟩, ha, hu⟩ := g
  obtain ⟨⟨b, v⟩, hb, hv⟩ := h
  simp only at ha hu hb hv
  have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hv; exact zero_ne_one hv
  have hvv : v * conj v = 1 := unit_mul_conj hv
  have ev : v⁻¹ = conj v := inv_eq_of_mul_eq_one_right hvv
  have hvb : ‖v * b‖ ≤ 1 := by rw [norm_mul, hv, one_mul]; exact hb.le
  have d1 : 1 + conj a * (v * b) ≠ 0 := one_add_ne ha hvb
  have d1' : 1 + a * (conj v * conj b) ≠ 0 := by
    intro h; apply d1
    have := congrArg conj h
    simpa using this
  have d2 : 1 - conj b * z ≠ 0 := one_sub_ne hb hz
  have d2' : 1 - z * conj b ≠ 0 := by rwa [mul_comm z]
  have c1 : 1 + conj a * v * b ≠ 0 := by rwa [mul_assoc]
  have c1' : 1 + a * conj v * conj b ≠ 0 := by rwa [mul_assoc]
  have hw := autMap_le ⟨(b, v), hb, hv⟩ hz
  have d3 := one_sub_ne ha hw
  rw [autMap_def] at d3
  simp only at d3
  have hg1 : autInv ⟨(b, v), hb, hv⟩ a = (a * conj v + b) / (1 + a * (conj v * conj b)) := by
    unfold autInv
    simp only [div_eq_mul_inv a, ev, Complex.star_def]
    congr 1; ring
  have hg2 : ‖autInv ⟨(b, v), hb, hv⟩ a‖ < 1 := by rw [autInv_eq]; exact autMap_lt _ ha
  have d4 := one_sub_ne hg2 hz
  rw [autMap_def, autMap_def, autMap_def]
  simp only [autM]
  rw [hg1] at d4 ⊢
  simp only [map_div₀, map_add, map_mul, map_one, Complex.conj_conj] at d4 ⊢
  have d5 : 1 - conj a * (v * (z - b) / (1 - conj b * z)) =
      ((1 - conj b * z) - conj a * (v * (z - b))) / (1 - conj b * z) := by field_simp
  have d6 : 1 - (conj a * v + conj b) / (1 + conj a * (v * b)) * z =
      ((1 - conj b * z) - conj a * (v * (z - b))) / (1 + conj a * (v * b)) := by field_simp; ring
  have d7 : (1 - conj b * z) - conj a * (v * (z - b)) ≠ 0 := fun h => d3 (by rw [d5, h, zero_div])
  rw [d5, d6]
  have n1 : z - (a * conj v + b) / (1 + a * (conj v * conj b)) =
      conj v * (v * (z - b) - a * (1 - conj b * z)) / (1 + a * (conj v * conj b)) := by
    field_simp
    linear_combination (-(z - b)) * hvv
  have n2 : v * (z - b) / (1 - conj b * z) - a = (v * (z - b) - a * (1 - conj b * z)) / (1 - conj b * z) := by
    field_simp
  rw [n1, n2]
  exact frac_aux d1' d1 d2 d7 hvv

theorem autComp_eq (g h : DiskAut) : autComp g h = autM g h := by
  have H : ∃ k : DiskAut, ∀ z ∈ Metric.closedBall (0:ℂ) 1, autMap k z = autMap g (autMap h z) :=
    ⟨autM g h, fun z hz => autM_map g h (by simpa using hz)⟩
  have h1 : ∀ z ∈ Metric.closedBall (0:ℂ) 1, autMap (autComp g h) z = autMap g (autMap h z) := by
    unfold autComp
    rw [dite_eq_left H]
    exact H.choose_spec
  exact aut_ext fun z hz => (h1 z hz).trans (autM_map g h (by simpa using hz)).symm

theorem autMap_autI (g : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : autMap g (autMap (autI g) z) = z := by
  rw [← autInv_eq]; exact autMap_autInv g hz

theorem autI_autMap (g : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : autMap (autI g) (autMap g z) = z := by
  rw [← autInv_eq]; exact autInv_autMap g hz

theorem autM_cancel (g h : DiskAut) : autM g (autM (autI g) h) = h := aut_ext fun z hz => by
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  rw [autM_map _ _ hz', autM_map _ _ hz', autMap_autI _ (autMap_le _ hz')]

theorem autM_cancel_right (g h : DiskAut) : autM (autM h (autI g)) g = h := aut_ext fun z hz => by
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  rw [autM_map _ _ hz', autM_map _ _ (autMap_le _ hz'), autI_autMap _ hz']

theorem autM_inv (g h : DiskAut) : autM g h = autI (autM (autI h) (autI g)) := by
  have e : autM g h = autM (autM g h) (autM (autM (autI h) (autI g)) (autI (autM (autI h) (autI g)))) := aut_ext fun z hz => by
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    have := autMap_le (autI (autM (autI h) (autI g))) hz'
    rw [autM_map _ (autM _ _) hz', autM_map _ (autI _) hz', autMap_autI _ hz']
  refine aut_ext fun z hz => ?_
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  have h1 := autMap_le (autI (autM (autI h) (autI g))) hz'
  conv_lhs => rw [← autMap_autI (autM (autI h) (autI g)) hz']
  rw [autM_map _ _ (autMap_le _ h1), autM_map _ _ h1, autMap_autI _ (autMap_le _ h1), autMap_autI _ h1]

end CriticalFK.P88
