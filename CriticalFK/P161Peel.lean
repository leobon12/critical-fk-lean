import CriticalFK.P161Weights
import CriticalFK.P161Lists
import CriticalFK.S08DefsPeeling

/-! One peeling step: gasket weights as run sums, side weights and their mass. -/
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators Classical
namespace CriticalFK.P161
open F10 F14 S08

lemma half_ofReal : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-- Sum of the run weights over all run vectors of a face of degree `k`. -/
def runMass (k : ℕ) : ℝ≥0∞ :=
  lenSum k (fun r => ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + r.sum) * S03.f r.sum))

lemma run_term (hr : S03.E3_3) (m l : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ m * S03.f l) = (1 / 2 : ℝ≥0∞) ^ m * nu l := by
  have := f_pos hr l
  rw [ENNReal.ofReal_mul (by positivity), half_ofReal, ENNReal.ofReal_pow (by norm_num), nu]

lemma runMass_eq (hr : S03.E3_3) (k : ℕ) :
    runMass (k + 1) = ∑' l, (nbKernel k l : ℝ≥0∞) * nu l := by
  rw [runMass, lenSum_sum (k + 1) (fun s => ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1 + s) * S03.f s))]
  refine tsum_congr fun l => ?_
  rw [run_term hr, coe_nbKernel, show k + 1 + l - 1 = k + l by omega,
    show k + 1 + l = k + l + 1 by omega, mul_assoc]

lemma runMass_le (hr : S03.E3_3) (k : ℕ) : runMass (k + 1) ≤ 2 := by
  rw [runMass_eq hr, ← nu_sum hr]
  refine ENNReal.tsum_le_tsum fun l => ?_
  have h : (nbKernel k l : ℝ≥0∞) ≤ 1 := by
    rw [← tsum_nbKernel l]; exact ENNReal.le_tsum (f := fun k => (nbKernel k l : ℝ≥0∞)) k
  calc _ ≤ 1 * nu l := by gcongr
    _ = _ := one_mul _

/-- The gasket weight of positive degree is twice the run sum. -/
lemma gTilde_eq (hr : S03.E3_3) (k : ℕ) :
    ENNReal.ofReal (S03.gTilde (k + 1)) = 2 * runMass (k + 1) := by
  have h : ENNReal.ofReal S03.cStar ^ (k + 1) * S03.gasketWeight (k + 1) S03.X =
      2 * runMass (k + 1) := by
    rw [runMass_eq hr, S03.gasketWeight, ite_eq_right (by omega), mul_left_comm,
      ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun l => ?_
    have hc := P75.cStar_pos
    have hX := P75.X_pos
    have e : ENNReal.ofReal S03.cStar ^ (k + 1) * ENNReal.ofReal S03.X ^ (k + 1 + l) =
        (1 / 2 : ℝ≥0∞) ^ (k + l + 1) * ENNReal.ofReal (S03.cStar ^ (-(l : ℤ))) := by
      rw [half_ofReal, ← ENNReal.ofReal_pow hc.le, ← ENNReal.ofReal_pow hX.le,
        ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← P75.cStar_mul_X, zpow_neg, zpow_natCast, mul_pow]
      field_simp
      ring
    rw [nu_eq hr, P75.normalizedPartition_eq, coe_nbKernel, show k + 1 + l - 1 = k + l by omega]
    calc _ = (Nat.choose (k + l) l : ℝ≥0∞) *
          (ENNReal.ofReal S03.cStar ^ (k + 1) * ENNReal.ofReal S03.X ^ (k + 1 + l)) *
          S03.diskPartition l S03.X := by ring
      _ = _ := by rw [e]; ring
  have hc := P75.cStar_pos
  have hfin : ENNReal.ofReal S03.cStar ^ (k + 1) * S03.gasketWeight (k + 1) S03.X ≠ ⊤ := by
    rw [h]
    exact ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top (by norm_num) (runMass_le hr k))
  have hg : S03.gasketWeight (k + 1) S03.X ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hc).ne')] at hfin
    exact hfin rfl
  rw [S03.gTilde, S03.g, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hg,
    ENNReal.ofReal_pow hc.le, h]

lemma cStar_inv_sq : S03.cStar⁻¹ ^ 2 = 1 / 8 := by rw [inv_pow, P75.cStar_sq]; norm_num

lemma eighth_ofReal : ENNReal.ofReal (1 / 8) = (1 / 8 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

lemma side_bridge (j : ℕ) : sideWeight S03.cStar S03.f S03.gTilde (-(j : ℤ) - 2) =
    S03.cStar⁻¹ ^ 2 * S03.f j := by
  rw [sideWeight, ite_eq_left (by omega)]; congr 2; omega

lemma side_face (k : ℕ) : sideWeight S03.cStar S03.f S03.gTilde ((k : ℤ) - 1) =
    S03.cStar⁻¹ ^ 2 * S03.gTilde (k + 1) / 2 := by
  rw [sideWeight, ite_eq_right (by omega)]; congr 3; omega

lemma side_bridge_E (j : ℕ) :
    ENNReal.ofReal (sideWeight S03.cStar S03.f S03.gTilde (-(j : ℤ) - 2)) = 1 / 8 * nu j := by
  rw [side_bridge, cStar_inv_sq, ENNReal.ofReal_mul (by norm_num), eighth_ofReal, nu]

lemma side_face_E (hr : S03.E3_3) (k : ℕ) :
    ENNReal.ofReal (sideWeight S03.cStar S03.f S03.gTilde ((k : ℤ) - 1)) =
      1 / 8 * runMass (k + 1) := by
  have e : S03.cStar⁻¹ ^ 2 * S03.gTilde (k + 1) / 2 = 1 / 8 * (1 / 2 * S03.gTilde (k + 1)) := by
    rw [cStar_inv_sq]; ring
  rw [side_face, e, ENNReal.ofReal_mul (by norm_num), eighth_ofReal,
    ENNReal.ofReal_mul (by norm_num), gTilde_eq hr, ← half_ofReal, ← mul_assoc (1 / 2), one_div 2,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

lemma tsum_int (h : ℤ → ℝ≥0∞) :
    ∑' z, h z = (∑' j : ℕ, h (-(j : ℤ) - 2)) + ∑' k : ℕ, h ((k : ℤ) - 1) := by
  rw [← stepIndexEquiv.tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable]
  rfl

lemma side_sum (hr : S03.E3_3) :
    (∑' d : ℤ, ENNReal.ofReal (sideWeight S03.cStar S03.f S03.gTilde d)) = 1 / 2 := by
  rw [tsum_int]
  simp_rw [side_bridge_E, side_face_E hr, runMass_eq hr]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right, tsum_nbKernel, one_mul]
  rw [nu_sum hr, ← mul_add]
  simpa using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
    (show (1 / 8 : ℝ≥0) * (2 + 2) = 1 / 2 by norm_num)

lemma tsum_side (h : Side → ℝ≥0∞) : ∑' s, h s = h .left + h .right := by
  let _ : Fintype Side := ⟨{.left, .right}, by intro s; cases s <;> simp⟩
  rw [tsum_fintype]
  exact Finset.sum_pair (by decide)

lemma move_sum (hr : S03.E3_3) :
    (∑' a : RawMove, ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde a)) = 1 := by
  have h := ENNReal.tsum_prod (f := fun (_ : Side) (d : ℤ) =>
    ENNReal.ofReal (sideWeight S03.cStar S03.f S03.gTilde d))
  refine h.trans ?_
  rw [tsum_side, side_sum hr]
  exact ENNReal.add_halves 1

end CriticalFK.P161
