import CriticalFK.P607Charts
import CriticalFK.P88Act

/-! P607: the same interior-point chart in half-plane coordinates. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P607
open S04 S49

theorem rootH_scale {a : ℝ} (ha : 0 < a) (w u : ℂ) :
    rootH ((a : ℂ) * w) u = (a : ℂ) * rootH w u := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold rootH
  simp only [map_mul, Complex.star_def, Complex.conj_ofReal]
  rw [show (a : ℂ) * starRingEnd ℂ w - (a : ℂ) * w * u =
    (a : ℂ) * (starRingEnd ℂ w - w * u) by ring]
  rw [show (a : ℂ) * w * ((a : ℂ) * starRingEnd ℂ w) * (1-u) =
    (a : ℂ) * ((a : ℂ) * (w * starRingEnd ℂ w * (1-u))) by ring,
    mul_div_mul_left _ _ ha', mul_div_assoc]

theorem rootMap_cayley {w : ℂ} (hw : w ∈ H) {u : ℂ} (hu : ‖u‖ < 1) :
    uncayley (S49.rootMap (S04.cayley w) u) = rootH w u := by
  have hz := P88.cayley_lt hw
  have hw0 := P603.w_ne hw
  have hb0 : star w ≠ 0 := star_ne_zero.2 hw0
  have hp : w + Complex.I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at hi
    change 0 < w.im at hw
    linarith
  have hm : star w - Complex.I ≠ 0 := by
    have h := star_ne_zero.2 hp
    simpa only [star_add, Complex.star_def, Complex.conj_I, sub_eq_add_neg] using h
  have hden := P603.den_ne hw hu
  have hr : ‖S49.rootMap (S04.cayley w) u‖ < 1 := by
    rw [← fromPoint_map hz]
    exact P88.autMap_lt _ hu
  have h1 : 1 - S49.rootMap (S04.cayley w) u ≠ 0 :=
    sub_ne_zero.2 (fun h => by simpa [← h] using hr)
  let z := S04.cayley w
  let a := -(1 + z) / (1 + star z)
  have ha : ‖a‖ = 1 := by
    dsimp only [a]
    rw [norm_div, norm_neg, show 1 + star z = star (1 + z) by simp, norm_star]
    exact div_self (norm_ne_zero_iff.2 (plus_ne hz))
  have hd : 1 + star z * a * u ≠ 0 := by
    intro he
    have hn : ‖star z * a * u‖ = 1 := by rw [eq_neg_of_add_eq_zero_right he]; simp
    rw [norm_mul, norm_mul, norm_star, ha, mul_one] at hn
    have hh : ‖z‖ * ‖u‖ < 1 := calc
      _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hu.le (norm_nonneg _)
      _ < 1 := by simpa [z] using hz
    exact (ne_of_lt hh) hn
  rw [P603.rootH_eq]
  apply (eq_div_iff hden).2
  change (Complex.I * (1 + (z+a*u)/(1+star z*a*u)) /
    (1 - (z+a*u)/(1+star z*a*u))) * P603.den w u = _
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff h1).2
  have hza : 1 + star z ≠ 0 := plus_ne (by simpa [z] using hz)
  have eqn : ∀ Z A : ℂ, 1 + star Z * A * u ≠ 0 →
      Complex.I * (1 + (Z + A*u)/(1+star Z*A*u)) * P603.den w u -
        w*star w*(1-u)*(1-(Z+A*u)/(1+star Z*A*u)) =
      (Complex.I * (1+star Z*A*u+Z+A*u) * P603.den w u -
        w*star w*(1-u)*(1+star Z*A*u-Z-A*u))/(1+star Z*A*u) := by
    intro Z A hh
    rw [show 1 + (Z+A*u)/(1+star Z*A*u) =
        ((1+star Z*A*u)+(Z+A*u))/(1+star Z*A*u) by
          conv_rhs => rw [add_div]
          rw [div_self hh],
      show 1 - (Z+A*u)/(1+star Z*A*u) =
        ((1+star Z*A*u)-(Z+A*u))/(1+star Z*A*u) by
          conv_rhs => rw [sub_div]
          rw [div_self hh]]
    simp only [div_eq_mul_inv]
    ring
  apply sub_eq_zero.1
  change Complex.I * (1 + (z+a*u)/(1+star z*a*u)) * P603.den w u -
    w*star w*(1-u)*(1-(z+a*u)/(1+star z*a*u)) = 0
  rw [eqn z a hd]
  apply div_eq_zero_iff.2 (Or.inl ?_)
  dsimp only [a]
  field_simp [hza]
  dsimp only [z, S04.cayley, P603.den]
  simp only [star_div₀, star_sub, star_add, Complex.star_def, Complex.conj_I]
  have hm' : -Complex.I + starRingEnd ℂ w ≠ 0 := by
    simpa only [Complex.star_def, sub_eq_add_neg, add_comm] using hm
  field_simp [hp, hm, hm']
  <;> ring_nf
  <;> simp_all [Complex.I_sq]
  <;> field_simp [hm']
  <;> ring_nf
  <;> simp [Complex.I_sq]

theorem centered_half (γ : ℝ) (h : HField) {w : ℂ} (hw : w ∈ H) :
    centered γ (chg γ dWin uncayley h) (S04.cayley w) (-1) =
      chg γ pWin (rootH w) h := by
  rw [centered_rootMap γ _ (P88.cayley_lt hw),
    chg_comp γ P88.conf_uncayley (conf_rootMap (P88.cayley_lt hw))]
  exact S03S2.chg_congr' γ
    (fun u hu => rootMap_cayley hw (P603.mem_p.1 hu).2) h

end CriticalFK.P607
#print axioms CriticalFK.P607.centered_half
