import CriticalFK.P463Push
import CriticalFK.P463Trunk
import CriticalFK.P212Invariance
import CriticalFK.P211Shift
import CriticalFK.S43Statements

/-! P463, the loop half of `S44.Q13_chart` and the theorem: the map `𝔻 → ℍ → 𝔻` through the two charts is an automorphism of the disk; the image of the
two-valued set of the field in the chart, labels moved by the constant, is a two-valued set of the field itself, hence THE two-valued set (uniqueness, `S43.U6_1a`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped ENNReal NNReal Classical ComplexConjugate
namespace CriticalFK.P463
open S44 (GoodMarks chordField loopLayer toHalf)
open S10 (heightGap twoValued)
open S04 (DiskAut autMap)
open P110 (Mo)

theorem normSq_mid (x y : ℂ) : (P101.mid x y).re * (P101.mid x y).re + (P101.mid x y).im * (P101.mid x y).im = 1 := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, P101.mid_norm, one_pow]

theorem den1 {m : ℂ} (hm : 0 < m.im) : 2 * Complex.I + m ≠ 0 := fun h => by
  have := congrArg Complex.im h; simp at this; linarith
theorem den2 {m : ℂ} (hm : 0 < m.im) : conj m - 2 * Complex.I ≠ 0 := fun h => by
  have := congrArg Complex.im h; simp at this; linarith

/-- The parameters of the automorphism `ℂ ⊇ 𝔻 → ℍ → 𝔻` of the marks. -/
def par (x y : ℂ) : ℂ × ℂ :=
  let m := P101.mid x y
  ((2 * Complex.I + conj m) / (conj m - 2 * Complex.I), x * m * (2 * Complex.I * m - 1) / (2 * Complex.I + m))

def chartAut {x y : ℂ} (h : GoodMarks x y) : DiskAut := ⟨par x y, by
  have hm : 0 < (P101.mid x y).im := P101.mid_im h.1 h.2.1 h.2.2
  have h1 := normSq_mid x y
  constructor
  · show ‖(2 * Complex.I + conj (P101.mid x y)) / (conj (P101.mid x y) - 2 * Complex.I)‖ < 1
    rw [norm_div, div_lt_one (norm_pos_iff.2 (den2 hm)), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    nlinarith
  · show ‖x * P101.mid x y * (2 * Complex.I * P101.mid x y - 1) / (2 * Complex.I + P101.mid x y)‖ = 1
    have hx : ‖x‖ = 1 := h.1
    rw [norm_div, norm_mul, norm_mul, hx, P101.mid_norm, one_mul, one_mul, div_eq_one_iff_eq (norm_ne_zero_iff.2 (den1 hm)),
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    nlinarith⟩

theorem chartAut_eq {x y : ℂ} (h : GoodMarks x y) {w : ℂ} (hw : ‖w‖ < 1) :
    autMap (chartAut h) w = Mo x (P101.mid x y) (toHalf w) := by
  set m := P101.mid x y with hmd
  have hm : 0 < m.im := P101.mid_im h.1 h.2.1 h.2.2
  have hmm : m * conj m = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, P101.mid_norm]; simp
  have d1 := den1 hm
  have d2 := den2 hm
  have d3 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (P88.ne_one_of hw).symm
  have d4 := P88.one_sub_ne (chartAut h).2.1 hw.le
  have ea : (chartAut h).1.1 = (2 * Complex.I + conj m) / (conj m - 2 * Complex.I) := rfl
  have eu : (chartAut h).1.2 = x * m * (2 * Complex.I * m - 1) / (2 * Complex.I + m) := rfl
  have es : conj (chartAut h).1.1 = (m - 2 * Complex.I) / (2 * Complex.I + m) := by
    rw [ea, map_div₀]; simp only [map_add, map_sub, map_mul, Complex.conj_conj, Complex.conj_I, map_ofNat]
    congr 1 <;> ring
  rw [P88.autMap_def]
  rw [es] at d4 ⊢
  rw [ea, eu]
  set D := 2 * Complex.I + m - (m - 2 * Complex.I) * w with hD
  have e1 : 1 - (m - 2 * Complex.I) / (2 * Complex.I + m) * w = D / (2 * Complex.I + m) := by rw [hD]; field_simp
  have d5 : D ≠ 0 := fun h0 => d4 (by rw [e1, h0, zero_div])
  have e2 : toHalf w + m = D / (1 - w) := by unfold S44.toHalf; rw [hD]; field_simp; ring
  have e3 : m * toHalf w + 1 = (2 * Complex.I * m * (1 + w) + (1 - w)) / (1 - w) := by unfold S44.toHalf; field_simp
  have e4 : x * m * (2 * Complex.I * m - 1) / (2 * Complex.I + m) * (w - (2 * Complex.I + conj m) / (conj m - 2 * Complex.I)) =
      x * m * (2 * Complex.I * m * (1 + w) + (1 - w)) / (2 * Complex.I + m) := by
    have : (2 * Complex.I * m - 1) * (w - (2 * Complex.I + conj m) / (conj m - 2 * Complex.I)) = 2 * Complex.I * m * (1 + w) + (1 - w) := by
      rw [show w - (2 * Complex.I + conj m) / (conj m - 2 * Complex.I) =
        ((conj m - 2 * Complex.I) * w - (2 * Complex.I + conj m)) / (conj m - 2 * Complex.I) by field_simp,
        mul_div_assoc', div_eq_iff d2]
      linear_combination (-4 * Complex.I) * hmm
    rw [div_mul_eq_mul_div, mul_assoc (x * m), this]
  unfold P110.Mo
  rw [e1, e2, e3, e4, div_div_div_cancel_right₀ d1, mul_div_assoc', div_div_div_cancel_right₀ d3]

/-! ## The fields -/

theorem pull_eq {V U : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f (V : Set ℂ) (U : Set ℂ)) (h : Fld U) :
    P212.pull hf h = pullAdd V f (fun _ => 0) h := by
  have hd := hf.1
  have hi := hf.2.injOn
  have he : N4_1.imgWin V f hd hi = U := TopologicalSpace.Opens.ext hf.2.image_eq
  subst he
  have hself {W : Window} (h : Fld W) : restrictField W h = h := by
    rw [N25_2.restrictField_eq le_rfl, N79_2.restrictDist_self]
  rw [N4_1.pullAdd_eq_pull hd hi le_rfl le_rfl
      (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz)
      locallyIntegrableOn_zero, N79_2.restrictDist_self, hself]
  simp only [N25_2.regular_zero, add_zero]
  rfl

theorem toHalf_eq (w : ℂ) : toHalf w = ((2 : ℝ) : ℂ) * S04.uncayley w := by
  unfold S44.toHalf S04.uncayley; push_cast; ring

theorem toHalf_conf : MoT.Conf toHalf dWin hWin := by
  have c1 := P88.conf_uncayley
  have c2 := dil_conf (show (0 : ℝ) < 2 by norm_num)
  rw [show toHalf = (fun z => ((2 : ℝ) : ℂ) * z) ∘ S04.uncayley from funext toHalf_eq]
  exact ⟨c2.diff.comp c1.diff c1.maps, c2.inj.comp c1.inj c1.maps, c2.maps.comp c1.maps⟩

/-- The field of the loops is the field `J` minus the constant, moved by the automorphism. -/
theorem loop_field {x y : ℂ} (h : GoodMarks x y) (C : ℝ) (J : Fld dWin) :
    pullAdd dWin toHalf (fun _ => 0) (chordField C x y J) = P212.pull (P212.conf (jordan_aut (chartAut h))) (shift J (-C)) := by
  have m1 := mo_conf h
  have m2 := toHalf_conf
  have hA := P212.conf (jordan_aut (chartAut h))
  rw [pull_eq, chord_eq C h,
    N4_6FieldCompose.pullAdd_comp m1.diff m1.inj m1.maps continuousOn_const m2.diff m2.inj m2.maps continuousOn_const,
    N21_2.pullAdd_shift_window hA.1 hA.2.injOn hA.2.mapsTo continuousOn_const, ← P213.pullAdd_const hA]
  simp only [add_zero]
  exact PullAddCongr.pullAdd_congr (V := dWin) (fun z hz => (chartAut_eq h (P88.mem_disk.1 hz)).symm) _ _

end CriticalFK.P463
