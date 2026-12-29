import CriticalFK.P466Arc
import CriticalFK.P101Chart

/-! P466: the change of the coordinate between the charts of the marks `x, y` and `x, y'`, and the arc in the coordinate. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P466
open P110 (Mo Mi)

/-- The point `x m²` over the coordinate at which its chart is infinite. -/
theorem mi_self {x m : ℂ} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) {v : ℂ} (hv : ‖v‖ = 1) (h : v ≠ x * m ^ 2) : (Mi x m v).im = 0 := by
  have hc : ∀ {z : ℂ}, ‖z‖ = 1 → (starRingEnd ℂ) z = z⁻¹ := fun {z} hz => by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  have x0 := P110.ne_zero_of_norm hx
  have m0 := P110.ne_zero_of_norm hm
  have v0 := P110.ne_zero_of_norm hv
  have h1 : v - x * m ^ 2 ≠ 0 := sub_ne_zero.2 h
  have h2 : v⁻¹ - x⁻¹ * m⁻¹ ^ 2 ≠ 0 := by
    intro k; refine h1 ?_
    have : v⁻¹ = (x * m ^ 2)⁻¹ := by rw [mul_inv, ← inv_pow]; exact sub_eq_zero.1 k
    exact sub_eq_zero.2 (inv_injective this)
  refine Complex.conj_eq_iff_im.1 ?_
  unfold P110.Mi
  rw [map_div₀, map_mul, map_sub, map_sub, map_mul, map_pow, hc hx, hc hm, hc hv, div_eq_div_iff h2 h1]
  field_simp
  ring

/-- `Mo x m` and `Mo x m'` differ by `z ↦ e' z / (z - e)`. -/
theorem mo_change {x m m' : ℂ} (hx : x ≠ 0) (hm : m ≠ 0) (hm' : m' ≠ 0) (h1 : 1 - m * m ≠ 0) (h1' : 1 - m' * m' ≠ 0)
    (hne : m ^ 2 - m' ^ 2 ≠ 0) {z : ℂ} (hz : z + m ≠ 0) (he : z - Mi x m (x * m' ^ 2) ≠ 0) :
    Mi x m' (x * m ^ 2) * z / (z - Mi x m (x * m' ^ 2)) + m' ≠ 0 ∧
      Mo x m' (Mi x m' (x * m ^ 2) * z / (z - Mi x m (x * m' ^ 2))) = Mo x m z := by
  have hne' : m' ^ 2 - m ^ 2 ≠ 0 := fun h => hne (by linear_combination -h)
  have e1 : Mi x m (x * m' ^ 2) = m * (1 - m' ^ 2) / (m' ^ 2 - m ^ 2) := by
    unfold Mi
    rw [show m * (x - x * m' ^ 2) = x * (m * (1 - m' ^ 2)) by ring, show x * m' ^ 2 - x * m ^ 2 = x * (m' ^ 2 - m ^ 2) by ring,
      mul_div_mul_left _ _ hx]
  have e2 : Mi x m' (x * m ^ 2) = m' * (1 - m ^ 2) / (m ^ 2 - m' ^ 2) := by
    unfold Mi
    rw [show m' * (x - x * m ^ 2) = x * (m' * (1 - m ^ 2)) by ring, show x * m ^ 2 - x * m' ^ 2 = x * (m ^ 2 - m' ^ 2) by ring,
      mul_div_mul_left _ _ hx]
  rw [e1] at he ⊢
  rw [e2]
  set D := (m ^ 2 - m' ^ 2) * z + m * (1 - m' ^ 2) with hD
  have e3 : z - m * (1 - m' ^ 2) / (m' ^ 2 - m ^ 2) = D / (m ^ 2 - m' ^ 2) := by
    rw [eq_div_iff hne, sub_mul, hD, show m ^ 2 - m' ^ 2 = -(m' ^ 2 - m ^ 2) by ring, mul_neg, mul_neg, div_mul_cancel₀ _ hne']; ring
  rw [e3] at he ⊢
  have hD0 : D ≠ 0 := fun h => he (by rw [h, zero_div])
  have e4 : m' * (1 - m ^ 2) / (m ^ 2 - m' ^ 2) * z / (D / (m ^ 2 - m' ^ 2)) = m' * (1 - m ^ 2) * z / D := by field_simp
  rw [e4]
  have e5 : m' * (1 - m ^ 2) * z / D + m' = m' * (1 - m' * m') * (z + m) / D := by
    rw [div_add' _ _ _ hD0]; congr 1; rw [hD]; ring
  have e6 : m' * (m' * (1 - m ^ 2) * z / D) + 1 = m * (1 - m' * m') * (m * z + 1) / D := by
    rw [← mul_div_assoc, div_add' _ _ _ hD0]; congr 1; rw [hD]; ring
  refine ⟨by rw [e5]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hm' h1') hz) hD0, ?_⟩
  unfold Mo
  have h1'' : 1 - m' ^ 2 ≠ 0 := by rwa [pow_two]
  rw [e5, e6]
  field_simp

/-- The two coordinates of the other target have opposite signs. -/
theorem change_sign {x m m' : ℂ} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (hm' : ‖m'‖ = 1) (hi : 0 < m.im) (hi' : 0 < m'.im)
    (hne : m ^ 2 - m' ^ 2 ≠ 0) {e e' : ℝ} (he : (e : ℂ) = Mi x m (x * m' ^ 2)) (he' : (e' : ℂ) = Mi x m' (x * m ^ 2)) : e * e' < 0 := by
  have hI : (0 : ℝ) < (Complex.I).im := by simp
  have h1 : Complex.I - (e : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this
  obtain ⟨hw, h2⟩ := mo_change (P110.ne_zero_of_norm hx) (P110.ne_zero_of_norm hm) (P110.ne_zero_of_norm hm') (P110.sq_ne hi hm)
    (P110.sq_ne hi' hm') hne (P110.mo_den hi hI.le) (by rw [← he]; exact h1)
  rw [← he, ← he'] at h2 hw
  have h3 : ‖Mo x m Complex.I‖ < 1 := P110.mo_lt hx hm hi hI
  have h4 := P110.mi_im hx hm' hi' h3
  have h5 : Mi x m' (Mo x m Complex.I) = e' * Complex.I / (Complex.I - e) := by
    set w := (e' : ℂ) * Complex.I / (Complex.I - e)
    have h6 : 0 < (Mi x m' (Mo x m Complex.I)).im := h4
    have h7 : Mo x m' (Mi x m' (Mo x m Complex.I)) = Mo x m Complex.I := P110.mo_mi hx hm' hi' (by
      rintro h; rw [h, norm_mul, norm_pow, hx, hm'] at h3; norm_num at h3)
    have x0 := P110.ne_zero_of_norm hx
    have m0 := P110.ne_zero_of_norm hm'
    have h10 := P110.mo_den hi' h6.le
    have h12 := h2.trans h7.symm
    generalize Mi x m' (Mo x m Complex.I) = v at h10 h12 ⊢
    unfold Mo at h12
    rw [div_eq_div_iff hw h10] at h12
    have h11 : x * m' * (1 - m' * m') * (v - w) = 0 := by linear_combination h12
    exact sub_eq_zero.1 ((mul_eq_zero.1 h11).resolve_left (mul_ne_zero (mul_ne_zero x0 m0) (P110.sq_ne hi' hm')))
  rw [h5] at h4
  have h6 : ((e' : ℂ) * Complex.I / (Complex.I - e)).im = -(e * e') / (1 + e ^ 2) := by
    rw [Complex.div_im]
    simp [Complex.normSq_apply]
    field_simp
    ring
  have h7 : 0 < ((e' : ℂ) * Complex.I / (Complex.I - e)).im := h4
  rw [h6] at h7
  have h8 : 0 < 1 + e ^ 2 := by positivity
  have := (div_pos_iff_of_pos_right h8).1 h7
  linarith

/-- **The arc in the coordinate**: the points behind the other target. -/
theorem arc_real {x m y y' : ℂ} (hx : ‖x‖ = 1) (hm : ‖m‖ = 1) (hi : 0 < m.im) (hy : y = x * m ^ 2) (hy' : ‖y'‖ = 1) (hxy : x ≠ y) (hxy' : x ≠ y')
    (hne : y' ≠ y) {e r : ℝ} (he : (e : ℂ) = Mi x m y') (hr : e ^ 2 ≤ r * e) : Mo x m r ∈ arc x y y' := by
  have x0 := P110.ne_zero_of_norm hx
  have m0 := P110.ne_zero_of_norm hm
  have hyn : ‖y‖ = 1 := by rw [hy, norm_mul, norm_pow, hx, hm]; norm_num
  have e0 : e ≠ 0 := by
    rintro rfl
    have h1 : Mi x m y' = 0 := by rw [← he]; simp
    unfold Mi at h1
    have h2 := (div_eq_zero_iff.1 h1).resolve_right (sub_ne_zero.2 (hy ▸ hne))
    exact hxy' (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left m0))
  have hre : 0 < r * e := (by positivity : 0 < e ^ 2).trans_le hr
  have r0 : r ≠ 0 := by rintro rfl; simp at hre
  let w : ℂ → ℂ := fun v => (v - x * m ^ 2) / (m * (x - v))
  have hs := source_notMem hx hyn hy' hxy hxy'
  have hd : ∀ v ∈ arc x y y', m * (x - v) ≠ 0 := fun v hv => mul_ne_zero m0 (sub_ne_zero.2 fun h => hs (h ▸ hv))
  have hwc : ContinuousOn (fun v => (w v).re) (arc x y y') :=
    Complex.continuous_re.comp_continuousOn ((by fun_prop : Continuous fun v : ℂ => v - x * m ^ 2).continuousOn.div (by fun_prop) hd)
  have hwr : ∀ v ∈ arc x y y', (w v).im = 0 := fun v hv => by
    by_cases h : v = x * m ^ 2
    · show ((v - x * m ^ 2) / _).im = 0; rw [h, sub_self, zero_div]; rfl
    · have h1 := mi_self hx hm (arc_norm hx hv) h
      have h2 : w v = (Mi x m v)⁻¹ := by show _ = (m * (x - v) / (v - x * m ^ 2))⁻¹; rw [inv_div]
      rw [h2, Complex.inv_im, h1]; simp
  have h1 : (w y).re = 0 := by show ((y - x * m ^ 2) / _).re = 0; rw [hy, sub_self, zero_div]; rfl
  have h2 : (w y').re = e⁻¹ := by
    have h2 : w y' = (Mi x m y')⁻¹ := by show _ = (m * (x - y') / (y' - x * m ^ 2))⁻¹; rw [inv_div]
    rw [h2, ← he, ← Complex.ofReal_inv, Complex.ofReal_re]
  have h3 : r⁻¹ ∈ uIcc (0 : ℝ) e⁻¹ := by
    have h4 : 0 ≤ r⁻¹ * e := by
      rw [show r⁻¹ * e = (r * e) / r ^ 2 by field_simp]; positivity
    have h5 : r⁻¹ * e ≤ 1 := by
      rw [show r⁻¹ * e = e ^ 2 / (r * e) by field_simp]; exact (div_le_one hre).2 hr
    rw [mem_uIcc]
    rcases lt_or_gt_of_ne e0 with k | k
    · right
      refine ⟨?_, ?_⟩
      · rw [← div_le_iff_of_neg k, one_div] at h5; exact h5
      · by_contra hn; exact absurd h4 (not_le.2 (mul_neg_of_pos_of_neg (not_le.1 hn) k))
    · left
      refine ⟨?_, ?_⟩
      · by_contra hn; exact absurd h4 (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hn) k))
      · rw [← le_div_iff₀ k, one_div] at h5; exact h5
  have h4 : uIcc (0 : ℝ) e⁻¹ ⊆ (fun v => (w v).re) '' arc x y y' :=
    ((arc_conn x y y').image _ hwc).ordConnected.uIcc_subset ⟨y, left_mem hx hyn, h1⟩ ⟨y', right_mem hx hy', h2⟩
  obtain ⟨v, hv, h5⟩ := h4 h3
  have h6 : w v = (r⁻¹ : ℝ) := Complex.ext h5 (by rw [hwr v hv, Complex.ofReal_im])
  have h7 : v = Mo x m r := by
    have h8 := P110.mo_den hi (z := (r : ℂ)) (by simp)
    have h9 : (v - x * m ^ 2) * r = m * (x - v) := by
      have : w v = (v - x * m ^ 2) / (m * (x - v)) := rfl
      rw [this, div_eq_iff (hd v hv)] at h6
      rw [h6, Complex.ofReal_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 r0), one_mul]
    unfold Mo; rw [eq_div_iff h8]; linear_combination h9
  rw [← h7]; exact hv

end CriticalFK.P466
