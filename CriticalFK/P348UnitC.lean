import CriticalFK.P348Unit

/-! P348: the bound for a large jump, a large profile or a high start, with the first scale integrated out. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348
open MoT.S03S2 S10 S15

theorem ptC {N : ℕ} {cc : ℝ≥0∞} {y x p t R u : ℝ} (hp : 0 ≤ p) (hR : 0 ≤ R) (ht : 0 ≤ t) (h : R * u ≤ R * x) :
    ENNReal.ofReal (Real.exp (y - 2 * x)) * (ENNReal.ofReal (Real.exp (t * p)) + (N : ℕ) * cc) ≤
      ENNReal.ofReal (Real.exp (y - R * u)) * ((N + 1 : ℕ) * (1 + cc)) * ENNReal.ofReal (Real.exp ((2 + R + t) * (|x| + p))) := by
  have hx := abs_nonneg x; have hx1 := neg_abs_le x; have hx2 := le_abs_self x
  have e1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (t * p)) := ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  have g0 : ENNReal.ofReal (Real.exp (t * p)) + (N : ℕ) * cc ≤ (N + 1 : ℕ) * (1 + cc) * ENNReal.ofReal (Real.exp (t * p)) := by
    set G := ENNReal.ofReal (Real.exp (t * p))
    calc G + (N : ℕ) * cc ≤ G + (N : ℕ) * cc * G := add_le_add le_rfl (le_mul_of_one_le_right' e1)
      _ ≤ G + (N : ℕ) * cc * G + ((N : ℕ) + cc) * G := le_self_add
      _ = (N + 1 : ℕ) * (1 + cc) * G := by push_cast; ring
  have g : Real.exp (y - 2 * x) * Real.exp (t * p) ≤ Real.exp (y - R * u) * Real.exp ((2 + R + t) * (|x| + p)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have g1 : R * x ≤ R * |x| := mul_le_mul_of_nonneg_left hx2 hR
    have g2 : 0 ≤ t * |x| := by positivity
    have g3 : 0 ≤ R * p := by positivity
    have e : (2 + R + t) * (|x| + p) = 2 * |x| + 2 * p + R * |x| + R * p + t * |x| + t * p := by ring
    rw [e]; linarith
  calc _ ≤ ENNReal.ofReal (Real.exp (y - 2 * x)) * ((N + 1 : ℕ) * (1 + cc) * ENNReal.ofReal (Real.exp (t * p))) := mul_le_mul_right g0 _
    _ = (N + 1 : ℕ) * (1 + cc) * ENNReal.ofReal (Real.exp (y - 2 * x) * Real.exp (t * p)) := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
    _ ≤ (N + 1 : ℕ) * (1 + cc) * ENNReal.ofReal (Real.exp (y - R * u) * Real.exp ((2 + R + t) * (|x| + p))) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal g) _
    _ = _ := by rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; ring

namespace Cl
variable {e : Env} (c : Cl e) {V : Type*} [MeasurableSpace V] {C : Ch e V} {M' : ℝ → ℝ} {mm : ℝ} {δ : ℝ≥0∞}

/-- The size of the profile term. -/
def cc (M' : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (M' (t + 2) ^ 2) + ENNReal.ofReal (M' t ^ 2)

theorem int_C {S0 : Set e.Q} (mS0 : MeasurableSet S0) (N : ℕ) {y t R u : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R) (hS : ∀ q ∈ S0, R * u ≤ R * q.1.x) :
    ∫⁻ q in S0, ENNReal.ofReal (Real.exp (y - 2 * q.1.x)) * (ENNReal.ofReal (Real.exp (t * q.1.p)) + (N : ℕ) * cc M' t) ∂c.ini ≤
      ENNReal.ofReal (Real.exp (y - R * u)) * ((N + 1 : ℕ) * (1 + cc M' t)) * c.M₀ (3 * (2 + R + t)) ^ 2 := by
  have hin : ∀ᵐ q ∂c.ini, Ch.HInv 0 q := c.ini_ae c.ini_harm
  have h2 : ∀ᵐ q ∂c.ini.restrict S0, ENNReal.ofReal (Real.exp (y - 2 * q.1.x)) * (ENNReal.ofReal (Real.exp (t * q.1.p)) + (N : ℕ) * cc M' t) ≤
      ENNReal.ofReal (Real.exp (y - R * u)) * ((N + 1 : ℕ) * (1 + cc M' t)) * ENNReal.ofReal (Real.exp ((2 + R + t) * (|q.1.x| + q.1.p))) := by
    filter_upwards [ae_restrict_mem mS0, ae_restrict_of_ae hin] with q h1 hq
    exact ptC hq.1 hR ht (hS q h1)
  refine (lintegral_mono_ae h2).trans ?_
  have hfin : ENNReal.ofReal (Real.exp (y - R * u)) * ((N + 1 : ℕ) * (1 + cc M' t)) ≠ ⊤ := by unfold cc; finiteness
  rw [lintegral_const_mul' _ _ hfin]
  exact mul_le_mul_right ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (c.ini_mom (by positivity))) _

/-- **A large jump, a large profile or a high start**, for a cell. -/
theorem prob_C (O : C.Ok M' mm δ) (k : ℕ) {b' β C₂ A R u : ℝ} (hC₂ : 0 ≤ C₂) (hA : 0 ≤ A) (hR : 0 ≤ R) :
    omLaw c.Rb {s | R * u ≤ R * (c.q0 s.1).1.x ∧ (c.q C s k).1.x ≤ b' + C₂ * (c.q C s (k + 1)).1.p ∧ β ≤ C₂ * (c.q C s (k + 1)).1.p} ≤
      ENNReal.ofReal (Real.exp (-(2 * e.T * k) + 2 * b' - A * β - R * u)) * ((k + 1 + 1 : ℕ) * (1 + cc M' ((2 + A) * C₂))) *
        c.M₀ (3 * (2 + R + (2 + A) * C₂)) ^ 2 := by
  have hpi := c.prob_ini
  let S0 : Set e.Q := {q | R * u ≤ R * q.1.x}
  have mS0 : MeasurableSet S0 := ((St.measurable_x.comp measurable_fst).const_mul R) measurableSet_Ici
  let B : Set (e.Q × e.Sp) := {p | (C.orb p.1 (e.zz p.2) k).1.x ≤ b' + C₂ * (C.orb p.1 (e.zz p.2) (k + 1)).1.p ∧
      β ≤ C₂ * (C.orb p.1 (e.zz p.2) (k + 1)).1.p}
  have h1 : omLaw c.Rb {s | R * u ≤ R * (c.q0 s.1).1.x ∧ (c.q C s k).1.x ≤ b' + C₂ * (c.q C s (k + 1)).1.p ∧ β ≤ C₂ * (c.q C s (k + 1)).1.p} ≤
      omLaw c.Rb {s | (c.q0 s.1, c.X s) ∈ {p | p.1 ∈ S0 ∧ p ∈ B}} := measure_mono fun s ⟨a1, a2, a3⟩ => ⟨a1, a2, a3⟩
  have h2 := h1.trans ((c.push _).trans ((restr mS0 B).le.trans (Ch.cell_C (ρ := c.ini.restrict S0) O k hC₂ hA)))
  have h3 := c.int_C (M' := M') mS0 (k + 1) (y := -(2 * e.T * k) + 2 * b' - A * β) (t := (2 + A) * C₂) (R := R) (u := u) (by positivity) hR
    fun q hq => hq
  refine h2.trans (le_trans (le_of_eq ?_) h3)
  refine lintegral_congr fun q => ?_
  rw [show -(2 * e.T * k) + 2 * b' - A * β - 2 * q.1.x = -(2 * (e.T : ℝ) * k) + 2 * b' - 2 * q.1.x - A * β by ring]
  rfl

end Cl
end CriticalFK.P348
