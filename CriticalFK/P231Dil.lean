import CriticalFK.P100Cov
import CriticalFK.P88Fields
import CriticalFK.S44DefsSigned
import IGBlueprint.Lib.PullAddCongr
import IGBlueprint.Lib.N4_6FieldCompose

/-! P231: an automorphism of the disk which carries two marks to two marks is a dilation in the half-plane charts of the
marks. So the half-plane fields `S44.chordField` of corresponding inputs differ by a dilation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal ComplexConjugate
namespace CriticalFK.P231
open S05
open S04 (DiskAut autMap)
open P110 (Mo)

theorem mo_norm_low {x m z : ℂ} (hx : ‖x‖ = 1) (hm1 : ‖m‖ = 1) (hd : z + m ≠ 0) :
    1 - ‖Mo x m z‖ ^ 2 = 4 * m.im * z.im / Complex.normSq (z + m) := by
  have hd := Complex.normSq_pos.2 hd
  have h1 : m.re * m.re + m.im * m.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hm1, one_pow]
  rw [Mo, norm_div, norm_mul, norm_mul, hx, hm1, one_mul, one_mul, div_pow, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne', one_mul]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]
  linear_combination (1 - (z.re * z.re + z.im * z.im)) * h1

/-- **An automorphism which carries marks to marks is a dilation in the charts of the marks.** -/
theorem aut_dilation (A : DiskAut) {x y x' y' m m' : ℂ} (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (hy' : ‖y'‖ = 1)
    (hm1 : ‖m‖ = 1) (hm : 0 < m.im) (hm1' : ‖m'‖ = 1) (hm' : 0 < m'.im) (hy : x * m ^ 2 = y) (hyy : x' * m' ^ 2 = y')
    (h1 : autMap A x' = x) (h2 : autMap A y' = y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℂ, 0 ≤ z.im → autMap A (Mo x' m' z) = Mo x m (ρ * z) := by
  have ha := A.2.1
  set a := A.1.1
  set u := A.1.2
  have hQ : 1 - conj a * x' ≠ 0 := P88.one_sub_ne ha hx'.le
  have hP : 1 - conj a * y' ≠ 0 := P88.one_sub_ne ha hy'.le
  set P := 1 - conj a * y' with hPd
  set Q := 1 - conj a * x' with hQd
  have e1 : u * (x' - a) = x * Q := by rw [← h1, P88.autMap_def]; exact (div_mul_cancel₀ _ hQ).symm
  have e2 : u * (y' - a) = y * P := by rw [← h2, P88.autMap_def]; exact (div_mul_cancel₀ _ hP).symm
  have n0 : ∀ {w : ℂ}, ‖w‖ = 1 → w ≠ 0 := fun {w} hw h => by rw [h, norm_zero] at hw; exact zero_ne_one hw
  have hm0 := n0 hm1
  have hm0' := n0 hm1'
  have hx0 := n0 hx
  have hx0' := n0 hx'
  have hy0' := n0 hy'
  have hu0 : u ≠ 0 := P88.unit_ne A
  have cP : y' - a = y' * conj P := by
    have := P88.unit_mul_conj hy'
    rw [hPd]; simp only [map_sub, map_one, map_mul, Complex.conj_conj]; linear_combination a * this
  have cQ : x' - a = x' * conj Q := by
    have := P88.unit_mul_conj hx'
    rw [hQd]; simp only [map_sub, map_one, map_mul, Complex.conj_conj]; linear_combination a * this
  have hcQ : conj Q ≠ 0 := (map_ne_zero _).2 hQ
  let ρ : ℂ := m * P / (m' * Q)
  have hρ : ρ * (m' * Q) = m * P := div_mul_cancel₀ _ (mul_ne_zero hm0' hQ)
  -- the factor is real
  have key : ρ ^ 2 * (Q * conj Q) = P * conj P := by
    have e3 : x * m ^ 2 * P * (x' * conj Q) = x * Q * (x' * m' ^ 2 * conj P) := by
      rw [hy, hyy, ← cP, ← cQ, ← e1, ← e2]; ring
    have e4 : m ^ 2 * P * conj Q = Q * m' ^ 2 * conj P := by
      have := mul_ne_zero hx0 hx0'
      refine mul_left_cancel₀ this ?_
      linear_combination e3
    have e5 : (ρ * (m' * Q)) ^ 2 = (m * P) ^ 2 := by rw [hρ]
    have : m' ^ 2 * Q ≠ 0 := mul_ne_zero (pow_ne_zero _ hm0') hQ
    refine mul_left_cancel₀ this ?_
    linear_combination conj Q * e5 + P * e4
  let r : ℝ := ‖P‖ / ‖Q‖
  have hr : 0 < r := div_pos (norm_pos_iff.2 hP) (norm_pos_iff.2 hQ)
  have hr2 : ρ ^ 2 = (r : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at key
    have hq : ((‖Q‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hQ)
    show _ = ((‖P‖ / ‖Q‖ : ℝ) : ℂ) ^ 2
    rw [Complex.ofReal_div, div_pow ((‖P‖ : ℝ) : ℂ), eq_div_iff (pow_ne_zero _ hq)]
    push_cast at key; exact key
  -- the identity of the maps
  have id1 : ∀ z : ℂ, 0 ≤ z.im → ρ * z + m ≠ 0 ∧ autMap A (Mo x' m' z) = Mo x m (ρ * z) := by
    intro z hz
    have hd := P110.mo_den hm' hz
    have hw : ‖Mo x' m' z‖ ≤ 1 := by
      rcases hz.eq_or_lt with h | h
      · exact (P110.mo_real hx' hm1' hm' h.symm).le
      · exact (P110.mo_lt hx' hm1' hm' h).le
    have hD := P88.one_sub_ne ha hw
    have a1 : (1 - conj a * Mo x' m' z) * (z + m') = P * z + m' * Q := by
      unfold Mo
      rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd, hPd, hQd, ← hyy]; ring
    have a2 : (u * (Mo x' m' z - a)) * (z + m') = y * P * z + x * m' * Q := by
      unfold Mo
      rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hd]
      linear_combination z * e2 + m' * e1 + u * z * hyy
    have h3 : P * z + m' * Q ≠ 0 := a1 ▸ mul_ne_zero hD hd
    have a3 : (ρ * z + m) * (m' * Q) = m * (P * z + m' * Q) := by linear_combination z * hρ
    have h4 : ρ * z + m ≠ 0 := fun h => by
      rw [h, zero_mul] at a3
      exact mul_ne_zero hm0 h3 a3.symm
    refine ⟨h4, ?_⟩
    have a4 : autMap A (Mo x' m' z) = (y * P * z + x * m' * Q) / (P * z + m' * Q) := by
      rw [P88.autMap_def, ← a1, ← a2, mul_div_mul_right _ _ hd]
    rw [a4, Mo, div_eq_div_iff h3 h4, ← hy]
    linear_combination (x * m ^ 2 * z - x * m * 0) * (-1) * hρ + x * z * hρ
  -- the factor is positive
  have pos : ρ = (r : ℂ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hr2 with h | h
    · exact h
    exfalso
    obtain ⟨h5, h6⟩ := id1 Complex.I (by simp)
    have h7 := mo_norm_low hx hm1 h5
    have h8 : ‖autMap A (Mo x' m' Complex.I)‖ < 1 := P88.autMap_lt A (P110.mo_lt hx' hm1' hm' (by simp))
    rw [h6] at h8
    have h9 : (ρ * Complex.I).im = -r := by rw [h]; simp
    rw [h9] at h7
    have h10 : 4 * m.im * -r / Complex.normSq (ρ * Complex.I + m) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [mul_pos hm hr]) (Complex.normSq_pos.2 h5)
    nlinarith [norm_nonneg (Mo x m (ρ * Complex.I))]
  exact ⟨r, hr, fun z hz => by rw [← pos]; exact (id1 z hz).2⟩

/-- **Corresponding marked disks are related as in P100.** -/
theorem cov_of_marks {A : DiskAut} {d d' : MarkedD} (hd : P112.Marks d) (hd' : P112.Marks d')
    (h1 : autMap A d'.1.2 = d.1.2) (h2 : autMap A d'.2 = d.2)
    (hf : unitField 2 d'.1.1 = MoT.chg 2 dWin (autMap A) (unitField 2 d.1.1)) :
    ∃ ρ : ℝ, 0 < ρ ∧ P100.Cov 2 A (ρ ^ 2).toNNReal d d' ∧
      ∀ z : ℂ, 0 ≤ z.im → autMap A (Mo d'.1.2 (P101.mid d'.1.2 d'.2) z) = Mo d.1.2 (P101.mid d.1.2 d.2) (ρ * z) := by
  obtain ⟨ρ, hρ, h⟩ := aut_dilation A hd.1 hd'.1 hd'.2.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2)
    (P101.mid_norm _ _) (P101.mid_im hd'.1 hd'.2.1 hd'.2.2) (P101.mid_sq hd.1 hd.2.1) (P101.mid_sq hd'.1 hd'.2.1) h1 h2
  refine ⟨ρ, hρ, ⟨hd, hd', fun w hw => ?_, h2, hf⟩, h⟩
  rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hρ.le]; exact h w hw

/-! ## The fields in the charts -/

/-- The field `h` seen in the scaled half-plane. -/
def dil (ρ : ℝ) (h : HField) : HField := pullAdd hWin (fun z => (ρ : ℂ) * z) (fun _ => 0) h

theorem chart_value {x y : ℂ} (hd : S44.GoodMarks x y) {z : ℂ} (hz : 0 ≤ z.im) :
    localCoord (parentChart (S07.geometricMarks x y)) z = Mo x (P101.mid x y) z := by
  have h := P101.unitChart_eq (d := S07.geometricMarks x y) hd.1 hd.2.1 hd.2.2 hz
  unfold S05.unitParentChart at h
  rwa [ite_eq_right (P101.cayley_ne_one _), P101.uncayley_cayley hz] at h

theorem mo_conf {x y : ℂ} (hd : S44.GoodMarks x y) : MoT.Conf (Mo x (P101.mid x y)) hWin dWin :=
  P101.conf_mo hd.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2)

theorem chord_eq (c : ℝ) {x y : ℂ} (hd : S44.GoodMarks x y) (J : Fld dWin) :
    S44.chordField c x y J = pullAdd hWin (Mo x (P101.mid x y)) (fun _ => -c) J :=
  IGBlueprint.Lib.PullAddCongr.pullAdd_congr (V := hWin) (fun z hz => chart_value hd (le_of_lt (show 0 < z.im from hz))) _ _

theorem dil_conf {ρ : ℝ} (hρ : 0 < ρ) : MoT.Conf (fun z : ℂ => (ρ : ℂ) * z) hWin hWin := by
  refine ⟨(differentiable_const _ |>.mul differentiable_id).differentiableOn, fun z _ w _ h =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') h, fun z hz => ?_⟩
  show 0 < ((ρ : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos hρ hz

/-- **The chord fields of corresponding inputs differ by a dilation.** -/
theorem chord_dil {A : DiskAut} {x y x' y' : ℂ} (hd : S44.GoodMarks x y) (hd' : S44.GoodMarks x' y') {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ z : ℂ, 0 ≤ z.im → autMap A (Mo x' (P101.mid x' y') z) = Mo x (P101.mid x y) (ρ * z)) (c : ℝ) (J : Fld dWin) :
    S44.chordField c x' y' (pullAdd dWin (autMap A) (fun _ => 0) J) = dil ρ (S44.chordField c x y J) := by
  have cA := P88.conf_aut A
  have m1 := mo_conf hd
  have m2 := mo_conf hd'
  have dl := dil_conf hρ
  rw [chord_eq c hd, chord_eq c hd', dil,
    IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp cA.diff cA.inj cA.maps continuousOn_const m2.diff m2.inj m2.maps continuousOn_const,
    IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp m1.diff m1.inj m1.maps continuousOn_const dl.diff dl.inj dl.maps continuousOn_const]
  simp only [zero_add, add_zero]
  exact IGBlueprint.Lib.PullAddCongr.pullAdd_congr (V := hWin) (fun z hz => h z (le_of_lt (show 0 < z.im from hz))) _ _

end CriticalFK.P231
