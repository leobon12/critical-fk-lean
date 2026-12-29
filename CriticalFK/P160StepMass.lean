import CriticalFK.S08DefsPeeling
import CriticalFK.P74Kernel
import CriticalFK.P160Runs

/-! The one-step peeling kernel is a subprobability measure, from E3.3. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P160
open S08 F14

local notation "Z" => fun p => S03.diskPartition p S03.X
local notation "x₀" => ENNReal.ofReal S03.X

theorem half_eq : (1 / 2 : ℝ) = S03.cStar * S03.X := by
  have h : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h2 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  change _ = Real.sqrt 8 * (1 / (4 * Real.sqrt 2))
  rw [h2]; field_simp; norm_num

theorem ofReal_ratio (hr : S03.E3_3) (a d p : ℕ) :
    ENNReal.ofReal (S03.F a S03.X * S03.F d S03.X / S03.F p S03.X) =
      S03.diskPartition a S03.X * S03.diskPartition d S03.X / S03.diskPartition p S03.X := by
  obtain ⟨-, ha', -⟩ := P75.critical_finite_positive_of_recursion hr a
  obtain ⟨-, hd', -⟩ := P75.critical_finite_positive_of_recursion hr d
  obtain ⟨hp, hp', -⟩ := P75.critical_finite_positive_of_recursion hr p
  unfold S03.F
  rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hp.ne' hp'),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha',
    ENNReal.ofReal_toReal hd', ENNReal.ofReal_toReal hp']

theorem f_ratio (hr : S03.E3_3) (a d p : ℕ) (h : a + d + 2 = p) (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * t * S03.f a * S03.f d / S03.f p) =
      ENNReal.ofReal t * (Z a * Z d) / Z p := by
  have e := P74.scale_eq a d p h (S03.F a S03.X) (S03.F d S03.X) (S03.F p S03.X)
  have e2 : S03.cStar⁻¹ ^ 2 = S03.cStar ^ (-2 : ℤ) := by
    rw [zpow_neg, inv_pow]; norm_cast
  have e3 : S03.cStar⁻¹ ^ 2 * t * S03.f a * S03.f d / S03.f p =
      t * (S03.F a S03.X * S03.F d S03.X / S03.F p S03.X) := by
    rw [← e, e2]; unfold S03.f; ring
  rw [e3, ENNReal.ofReal_mul ht, ofReal_ratio hr]
  exact (mul_div_assoc _ _ _).symm

theorem set_perimeter (b : SideLengths) (s : Side) (v : ℕ) :
    (b.set s v).perimeter = v + b.get s.other + 2 := by
  cases s <;> simp [SideLengths.set, SideLengths.perimeter, SideLengths.get, Side.other]; omega

theorem get_perimeter (b : SideLengths) (s : Side) :
    b.perimeter = b.get s + b.get s.other + 2 := by
  cases s <;> simp [SideLengths.perimeter, SideLengths.get, Side.other]; omega

theorem bridge_mass (hr : S03.E3_3) (b : SideLengths) (s : Side) (j : ℕ) :
    peelStepMass b (.bridge s j) =
      (if j + 2 ≤ b.get s then Z j * Z (b.perimeter - 2 - j) else 0) / Z b.perimeter := by
  have hp := get_perimeter b s
  by_cases h : j + 2 ≤ b.get s
  · have hq : (b.set s (b.get s - j - 2)).perimeter = b.perimeter - 2 - j := by
      rw [set_perimeter]; omega
    simp only [peelStepMass, lengthStep, h, ite_true, markedWeight, hq]
    have := f_ratio hr j (b.perimeter - 2 - j) b.perimeter (by omega) 1 zero_le_one
    simpa only [mul_one, ENNReal.ofReal_one, one_mul] using this
  · simp [peelStepMass, lengthStep, h]

theorem face_mass (hr : S03.E3_3) (b : SideLengths) (s : Side) (r : List ℕ) :
    peelStepMass b (.face s r) ≤
      (if 0 < r.length then x₀ ^ (r.length + r.sum) *
        (Z r.sum * Z (b.perimeter + r.length - 2)) else 0) / Z b.perimeter := by
  have hp := get_perimeter b s
  by_cases h : 0 < r.length ∧ 2 ≤ b.get s + r.length
  · have hq : (b.set s (b.get s + r.length - 2)).perimeter = b.perimeter + r.length - 2 := by
      rw [set_perimeter]; omega
    simp only [peelStepMass, lengthStep, h, and_self, ite_true, markedWeight, hq]
    refine le_of_eq ?_
    set k := r.length
    set l := r.sum
    set q := b.perimeter + k - 2
    set p := b.perimeter
    have hq' : q + 2 = p + k := by omega
    have hc := P75.cStar_pos
    have hX : 0 < S03.X := P75.X_pos
    -- pass to the exponents of the ordinary recursion
    have e : S03.cStar⁻¹ ^ 2 * (1 / 2 : ℝ) ^ (k + l) * S03.f l * S03.f q / S03.f p =
        S03.X ^ (k + l) * (S03.F l S03.X * S03.F q S03.X / S03.F p S03.X) := by
      have hcp : S03.cStar ^ (-(p:ℤ)) =
          S03.cStar ^ (-2 : ℤ) * S03.cStar ^ (k + l) * S03.cStar ^ (-(l:ℤ)) *
            S03.cStar ^ (-(q:ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ hc.ne', ← zpow_add₀ hc.ne', ← zpow_add₀ hc.ne']
        congr 1; push_cast; omega
      have e2 : S03.cStar⁻¹ ^ 2 = S03.cStar ^ (-2 : ℤ) := by
        rw [zpow_neg, inv_pow]; norm_cast
      unfold S03.f
      rw [hcp, half_eq, mul_pow, e2]
      set c1 := S03.cStar ^ (-2 : ℤ)
      set c2 := S03.cStar ^ (k + l)
      set c3 := S03.cStar ^ (-(l:ℤ))
      set c4 := S03.cStar ^ (-(q:ℤ))
      have hne : c1 * c2 * c3 * c4 ≠ 0 := by positivity
      rw [show c1 * (c2 * S03.X ^ (k + l)) * (c3 * S03.F l S03.X) * (c4 * S03.F q S03.X) =
        (c1 * c2 * c3 * c4) * (S03.X ^ (k + l) * (S03.F l S03.X * S03.F q S03.X)) by ring,
        mul_div_mul_left _ _ hne, mul_div_assoc]
    rw [e, ENNReal.ofReal_mul (by positivity), ofReal_ratio hr, ENNReal.ofReal_pow hX.le]
    exact (mul_div_assoc _ _ _).symm
  · simp only [peelStepMass, lengthStep, h, ite_false]
    exact zero_le

def stepEquiv : (Side × ℕ) ⊕ (Side × List ℕ) ≃ Step where
  toFun q := match q with | .inl q => .bridge q.1 q.2 | .inr q => .face q.1 q.2
  invFun a := match a with | .bridge s j => .inl (s, j) | .face s r => .inr (s, r)
  left_inv q := by rcases q with q | q <;> rfl
  right_inv a := by cases a <;> rfl

def sideEquiv : Bool ≃ Side where
  toFun b := if b then .left else .right
  invFun s := match s with | .left => true | .right => false
  left_inv b := by cases b <;> rfl
  right_inv s := by cases s <;> rfl

theorem tsum_side (φ : Side → ℝ≥0∞) : ∑' s, φ s = φ .left + φ .right := by
  rw [← sideEquiv.tsum_eq, tsum_fintype, Fintype.sum_bool]; rfl

theorem tsum_step (φ : Step → ℝ≥0∞) :
    ∑' a, φ a = (∑' j, φ (.bridge .left j) + ∑' j, φ (.bridge .right j)) +
      (∑' r, φ (.face .left r) + ∑' r, φ (.face .right r)) := by
  rw [← stepEquiv.tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.tsum_prod',
    ENNReal.tsum_prod', tsum_side, tsum_side]
  rfl

theorem bridge_total (g : ℕ → ℝ≥0∞) (L R : ℕ) (hg : ∀ i ≤ L + R, g (L + R - i) = g i) :
    (∑' j, if j + 2 ≤ L then g j else 0) + (∑' j, if j + 2 ≤ R then g j else 0) ≤
      ∑ i ∈ Finset.range (L + R + 1), g i := by
  have h1 : ∀ M, (∑' j, if j + 2 ≤ M then g j else 0) = ∑ j ∈ Finset.range (M - 1), g j := by
    intro M
    rw [tsum_eq_sum (s := Finset.range (M - 1))]
    · refine Finset.sum_congr rfl fun j hj => ite_eq_left ?_
      have := Finset.mem_range.1 hj; omega
    · intro j hj
      refine ite_eq_right fun h => hj (Finset.mem_range.2 (by omega))
  rw [h1, h1, show L + R + 1 = L + (R + 1) by omega, Finset.sum_range_add]
  refine add_le_add (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le _ _))) ?_
  rw [← Finset.sum_range_reflect (fun i => g (L + i))]
  refine (Finset.sum_le_sum_of_subset (Finset.range_mono (show R - 1 ≤ R + 1 by omega))).trans
    (Finset.sum_le_sum fun i hi => le_of_eq ?_)
  have := Finset.mem_range.1 hi
  rw [← hg i (by omega)]
  congr 1; omega

theorem peelStep_le_one (hr : S03.E3_3) (b : SideLengths) : peelStepLaw b univ ≤ 1 := by
  set p := b.perimeter
  have hp : p = b.left + b.right + 2 := rfl
  obtain ⟨hz, hz', -⟩ := P75.critical_finite_positive_of_recursion hr p
  have hu : peelStepLaw b univ = ∑' a, peelStepMass b a := by
    rw [peelStepLaw, Measure.sum_apply _ .univ]
    simp
  let g : ℕ → ℝ≥0∞ := fun j => Z j * Z (p - 2 - j)
  let A : ℝ≥0∞ := ∑' r : List ℕ, if 0 < r.length then x₀ ^ (r.length + r.sum) *
        (Z r.sum * Z (p + r.length - 2)) else 0
  have hb : ∀ s, ∑' j, peelStepMass b (.bridge s j) =
      (∑' j, if j + 2 ≤ b.get s then g j else 0) / Z p := by
    intro s
    simp only [bridge_mass hr, div_eq_mul_inv, ENNReal.tsum_mul_right]; rfl
  have hf : ∀ s, ∑' r, peelStepMass b (.face s r) ≤ A / Z p := by
    intro s
    refine (ENNReal.tsum_le_tsum fun r => face_mass hr b s r).trans (le_of_eq ?_)
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]; rfl
  have hA : A + A = ∑' j : ℕ, S03.gasketWeight (j+1) S03.X * Z (p+j-1) := by
    have h := tsum_all_runs fun k l => x₀ ^ (k + l) * (Z l * Z (p + k - 2))
    rw [show A = _ from h, ← two_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [S03.gasketWeight, ite_eq_right (Nat.succ_ne_zero k), mul_assoc,
      ← ENNReal.tsum_mul_right]
    congr 1
    refine tsum_congr fun l => ?_
    rw [show p + (k + 1) - 2 = p + k - 1 by omega, show k + 1 + l - 1 = k + l by omega]
    ring
  have hB : (∑' j, if j + 2 ≤ b.left then g j else 0) +
      (∑' j, if j + 2 ≤ b.right then g j else 0) ≤ ∑ i ∈ Finset.range (p-1), g i := by
    refine (bridge_total g b.left b.right fun i hi => ?_).trans (le_of_eq ?_)
    · simp only [g, hp]
      rw [show b.left + b.right + 2 - 2 - (b.left + b.right - i) = i by omega,
        show b.left + b.right + 2 - 2 - i = b.left + b.right - i by omega, mul_comm]
    · rw [show b.left + b.right + 1 = p - 1 by omega]
  rw [hu, tsum_step, hb, hb]
  refine (add_le_add le_rfl (add_le_add (hf .left) (hf .right))).trans ?_
  rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same, ENNReal.div_add_div_same]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul, hA, show Z p = _ from hr.1 p (by omega) S03.X P75.X_pos.le]
  exact add_le_add hB le_rfl

end CriticalFK.P160
