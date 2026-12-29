import CriticalFK.P348Along
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! P348: the two bounds of a cell, with the first scale integrated out. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348
open MoT.S03S2 S10 S15

/-- The states form a standard Borel space. -/
def St.eqv : St ≃ ℝ × ℝ × ℕ × ℕ × Prop where
  toFun := St.tup
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Nonempty St := ⟨⟨0, 0, 0, 0, False⟩⟩

instance : StandardBorelSpace St := by
  obtain ⟨τ, hB, hP⟩ := (inferInstance : StandardBorelSpace (ℝ × ℝ × ℕ × ℕ × Prop)).polish
  have e : (inferInstance : MeasurableSpace (ℝ × ℝ × ℕ × ℕ × Prop)) = @borel _ τ := hB.measurable_eq
  have hb : (inferInstance : MeasurableSpace St) = @borel _ (τ.induced St.eqv) := by
    change MeasurableSpace.comap St.eqv _ = _
    rw [e]
    exact (@borel_comap _ _ St.eqv τ).symm
  exact ⟨⟨τ.induced St.eqv, @BorelSpace.mk _ (τ.induced St.eqv) _ hb, @Equiv.polishSpace_induced _ _ τ hP St.eqv⟩⟩

namespace Cl
variable {e : Env} (c : Cl e) {V : Type*} [MeasurableSpace V] {C : Ch e V} {M' : ℝ → ℝ} {mm : ℝ} {δ : ℝ≥0∞}

theorem ini_ae {p : e.Q → Prop} (h : ∀ᵐ k ∂(S01.diskLaw 0 c.Rb).prod (S01.diskLaw 0 c.Rb), p (c.q0 k)) : ∀ᵐ q ∂c.ini, p q := by
  have hP := P53.disk_probability 0 c.hRb
  have h1 : StandardBorelSpace (Fld e.D) := LQGMetric.standardBorelSpace_distOn e.D
  have h2 : StandardBorelSpace (Fld (Dk c.Rb)) := LQGMetric.standardBorelSpace_distOn (Dk c.Rb)
  exact MoT.S03F2.ae_law c.measurable_q0 h

/-- **Exponential moments of the initial state.** -/
theorem ini_mom {t : ℝ} (ht : 0 ≤ t) : ∫⁻ q, ENNReal.ofReal (Real.exp (t * (|q.1.x| + q.1.p))) ∂c.ini ≤ c.M₀ (3 * t) ^ 2 := by
  have hP := P53.disk_probability 0 c.hRb
  have mf : Measurable fun q : e.Q => ENNReal.ofReal (Real.exp (t * (|q.1.x| + q.1.p))) :=
    (((((St.measurable_x.comp measurable_fst).abs).add (St.measurable_p.comp measurable_fst)).const_mul t).exp).ennreal_ofReal
  have mg : Measurable fun h : Fld (Dk c.Rb) => ENNReal.ofReal (Real.exp (3 * t * c.Y (c.w h))) :=
    ((c.patch.mY.comp c.patch.mw).const_mul (3 * t)).exp.ennreal_ofReal
  rw [ini, lintegral_map mf c.measurable_q0]
  have h1 : ∀ᵐ p ∂(S01.diskLaw 0 c.Rb).prod (S01.diskLaw 0 c.Rb), ENNReal.ofReal (Real.exp (t * (|(c.q0 p).1.x| + (c.q0 p).1.p))) ≤
      ENNReal.ofReal (Real.exp (3 * t * c.Y (c.w p.1))) * ENNReal.ofReal (Real.exp (3 * t * c.Y (c.w p.2))) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae c.patch.harm] with p ⟨g, hg, hr, hY⟩
    have hn0 : ‖(0 : ℂ)‖ ≤ e.κ := by rw [norm_zero]; linarith [e.hκ]
    have y1 := c.patch.Y0 (c.w p.1); have y2 := c.patch.Y0 (c.w p.2)
    have h2 : |(c.q0 p).1.x| ≤ c.Y (c.w p.1) := by
      change |-c.a₀ (c.w p.1)| ≤ _
      unfold a₀
      rw [abs_neg, hr, circle_reg hg e.unit_mem]; exact hY 0 hn0
    have h3 : (c.q0 p).1.p = 2 * c.Y (c.w p.1) + 2 * c.Y (c.w p.2) := rfl
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [h3]
    calc t * (|(c.q0 p).1.x| + (2 * c.Y (c.w p.1) + 2 * c.Y (c.w p.2))) ≤ t * (3 * c.Y (c.w p.1) + 3 * c.Y (c.w p.2)) :=
          mul_le_mul_of_nonneg_left (by linarith) ht
      _ = _ := by ring
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_prod_mul mg.aemeasurable mg.aemeasurable, sq]
  exact mul_le_mul' (c.patch.mom _ (by positivity)) (c.patch.mom _ (by positivity))

theorem push (A : Set (e.Q × e.Sp)) : omLaw c.Rb {s | (c.q0 s.1, c.X s) ∈ A} ≤ c.ini.prod e.spLaw A := by
  rw [← c.law_q0X]
  exact Measure.le_map_apply ((c.measurable_q0.comp measurable_fst).prodMk c.measurable_X).aemeasurable A

theorem restr {ρ : Measure e.Q} [SFinite ρ] {S : Set e.Q} (hS : MeasurableSet S) (A : Set (e.Q × e.Sp)) :
    ρ.prod e.spLaw {p | p.1 ∈ S ∧ p ∈ A} = (ρ.restrict S).prod e.spLaw A := by
  have h := Measure.prod_restrict (μ := ρ) (ν := e.spLaw) S univ
  rw [Measure.restrict_univ] at h
  rw [h, Measure.restrict_apply' (hS.prod MeasurableSet.univ)]
  congr 1
  ext p; simp [and_comm]

/-- **Many levels not met well**, for a cell. -/
theorem prob_B (O : C.Ok M' mm δ) (hu : 0 ≤ C.P.u0) (k : ℕ) (Λ ζ : ℝ) :
    omLaw c.Rb {s | (c.q0 s.1).1.x < C.P.u0 ∧ C.P.n ≤ (c.q C s k).1.l ∧ (c.q C s k).1.x ≤ Λ ∧
      ζ ≤ (((Finset.range C.P.n).filter fun l => ¬ C.P.Hit (c.q0 s.1).1 (fun j => Ch.ξ (c.zn s j)) (C.Ys (c.zn s))
        (fun j => C.φ j (c.q C s j) (c.zn s j)) k l).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-(2 * e.T * k) + 2 * Λ - (C.P.κ * C.P.w * (ζ - 1) - C.P.n)) * (4 + C.P.E + C.P.c + C.P.u0)) *
        c.M₀ (3 * (3 + C.P.θ)) ^ 2 := by
  have hOk := O.good.ok
  have hpi := c.prob_ini
  have hE := hOk.E1; have hc := hOk.c; have hθ := hOk.θ; have hK := hOk.K
  let S : Set e.Q := {q | q.1.x < C.P.u0 ∧ C.P.Inv q.1 ∧ q.1.l = 0 ∧ q.1.a = 0 ∧ ¬ q.1.fr}
  let S0 : Set e.Q := {q | q.1.x < C.P.u0}
  have mS0 : MeasurableSet S0 := (St.measurable_x.comp measurable_fst) measurableSet_Iio
  have hin : ∀ᵐ q ∂c.ini, Ch.HInv 0 q ∧ q.1.l = 0 ∧ q.1.a = 0 ∧ ¬ q.1.fr := c.ini_ae (c.ini_harm.mono fun p hp => ⟨hp, rfl, rfl, id⟩)
  have hinv : ∀ᵐ q ∂c.ini.restrict S0, C.Inv 0 q := by
    filter_upwards [ae_restrict_mem mS0, ae_restrict_of_ae hin] with q h1 ⟨h2, h3, h4, h5⟩
    refine ⟨⟨?_, h2.1, fun h => (h5 h).elim⟩, fun h => (h5 h).elim, h2⟩
    have h1' : q.1.x < C.P.u0 := h1
    unfold Par.d Par.u; rw [h3]; push_cast; linarith
  let A : Set (e.Q × e.Sp) := {p | C.P.Inv p.1.1 ∧ p.1.1.l = 0 ∧ p.1.1.a = 0 ∧ C.P.n ≤ (C.orb p.1 (e.zz p.2) k).1.l ∧
      (C.orb p.1 (e.zz p.2) k).1.x ≤ Λ ∧
      ζ ≤ (((Finset.range C.P.n).filter fun l => ¬ C.P.Hit p.1.1 (fun j => Ch.ξ (e.zz p.2 j)) (C.Ys (e.zz p.2))
        (fun j => C.φ j (C.orb p.1 (e.zz p.2) j) (e.zz p.2 j)) k l).card : ℝ)}
  have h1 : omLaw c.Rb {s | (c.q0 s.1).1.x < C.P.u0 ∧ C.P.n ≤ (c.q C s k).1.l ∧ (c.q C s k).1.x ≤ Λ ∧
      ζ ≤ (((Finset.range C.P.n).filter fun l => ¬ C.P.Hit (c.q0 s.1).1 (fun j => Ch.ξ (c.zn s j)) (C.Ys (c.zn s))
        (fun j => C.φ j (c.q C s j) (c.zn s j)) k l).card : ℝ)} ≤ omLaw c.Rb {s | (c.q0 s.1, c.X s) ∈ {p | p.1 ∈ S0 ∧ p ∈ A}} := by
    refine measure_mono fun s ⟨a1, a2, a3, a4⟩ => ⟨a1, ⟨?_, ?_, ?_⟩, rfl, rfl, a2, a3, a4⟩
    · unfold Par.d Par.u; change 0 < C.P.u0 + C.P.w * ((0 : ℕ) : ℝ) - (c.q0 s.1).1.x; push_cast; linarith
    · change (0 : ℝ) ≤ 2 * c.Y (c.w s.1.1) + 2 * c.Y (c.w s.1.2)
      have y1 := c.patch.Y0 (c.w s.1.1); have y2 := c.patch.Y0 (c.w s.1.2); positivity
    · exact fun h => h.elim
  refine h1.trans ((c.push _).trans ((restr mS0 A).le.trans ((Ch.cell_B O hinv k Λ ζ).trans ?_)))
  set K₁ : ℝ := Real.exp (-(2 * e.T * k) + 2 * Λ - (C.P.κ * C.P.w * (ζ - 1) - C.P.n)) * (4 + C.P.E + C.P.c + C.P.u0) with hK₁
  have hK0 : 0 ≤ K₁ := mul_nonneg (Real.exp_pos _).le (by linarith)
  have h2 : ∀ᵐ q ∂c.ini.restrict S0, ENNReal.ofReal (Real.exp (-(2 * e.T * k) + 2 * Λ - 2 * q.1.x - (C.P.κ * C.P.w * (ζ - 1) - C.P.n))) *
      ENNReal.ofReal (C.P.V q.1) ≤ ENNReal.ofReal K₁ * ENNReal.ofReal (Real.exp ((3 + C.P.θ) * (|q.1.x| + q.1.p))) := by
    filter_upwards [hinv, ae_restrict_of_ae hin] with q hq ⟨_, h3, _, _⟩
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hK0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp := hq.1.2.1
    have hx := abs_nonneg q.1.x; have hx1 := neg_abs_le q.1.x
    have hd : C.P.d q.1 ≤ C.P.u0 + |q.1.x| := by unfold Par.d Par.u; rw [h3]; push_cast; linarith
    have g1 : 1 ≤ Real.exp ((1 + C.P.θ) * (|q.1.x| + q.1.p)) := Real.one_le_exp (by positivity)
    have g2 : |q.1.x| ≤ Real.exp ((1 + C.P.θ) * (|q.1.x| + q.1.p)) := by
      refine (Real.add_one_le_exp (|q.1.x|)).trans' (by linarith) |>.trans (Real.exp_le_exp.2 ?_)
      nlinarith
    have g3 : Real.exp (C.P.θ * q.1.p) ≤ Real.exp ((1 + C.P.θ) * (|q.1.x| + q.1.p)) := Real.exp_le_exp.2 (by nlinarith)
    have hV : C.P.V q.1 ≤ (4 + C.P.E + C.P.c + C.P.u0) * Real.exp ((1 + C.P.θ) * (|q.1.x| + q.1.p)) := by
      refine (Par.V_le hOk hq.1).trans ?_
      set G := Real.exp ((1 + C.P.θ) * (|q.1.x| + q.1.p))
      have h4 : C.P.K * Real.exp (C.P.θ * q.1.p) ≤ G := by
        calc _ ≤ 1 * G := mul_le_mul hK.2 g3 (Real.exp_pos _).le zero_le_one
          _ = G := one_mul G
      have h5 : (1 + C.P.E + C.P.c + C.P.u0 + 1 / 4) ≤ (1 + C.P.E + C.P.c + C.P.u0 + 1 / 4) * G := le_mul_of_one_le_right (by linarith) g1
      nlinarith
    calc _ ≤ Real.exp (-(2 * e.T * k) + 2 * Λ - 2 * q.1.x - (C.P.κ * C.P.w * (ζ - 1) - C.P.n)) *
          ((4 + C.P.E + C.P.c + C.P.u0) * Real.exp ((1 + C.P.θ) * (|q.1.x| + q.1.p))) := mul_le_mul_of_nonneg_left hV (Real.exp_pos _).le
      _ ≤ Real.exp (-(2 * e.T * k) + 2 * Λ - (C.P.κ * C.P.w * (ζ - 1) - C.P.n) + 2 * (|q.1.x| + q.1.p)) *
          ((4 + C.P.E + C.P.c + C.P.u0) * Real.exp ((1 + C.P.θ) * (|q.1.x| + q.1.p))) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (mul_nonneg (by linarith) (Real.exp_pos _).le)
      _ = K₁ * Real.exp ((3 + C.P.θ) * (|q.1.x| + q.1.p)) := by
          rw [show (3 + C.P.θ) * (|q.1.x| + q.1.p) = 2 * (|q.1.x| + q.1.p) + (1 + C.P.θ) * (|q.1.x| + q.1.p) by ring, Real.exp_add, Real.exp_add, hK₁]
          ring
  refine (lintegral_mono_ae h2).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (c.ini_mom (by linarith))) _

end Cl
end CriticalFK.P348
