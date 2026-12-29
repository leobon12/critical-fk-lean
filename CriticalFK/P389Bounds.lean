import CriticalFK.P389Outline

noncomputable section
open Filter Real
open scoped Topology
namespace CriticalFK.P389
open S19

/-- The floor and the exceptional value at perimeter one preserve a linear bound. -/
lemma budget_linear : ∃ C : ℝ, 0 < C ∧
    ∀ p : ℕ, 0 < p → (F14.segmentBudget p : ℝ) ≤ C * p := by
  let C : ℝ := 1 + (Real.pi ^ 2 / 2) / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 1 ≤ C := by
    have : 0 ≤ (Real.pi ^ 2 / 2) / Real.log 2 := by positivity
    dsimp [C]
    linarith
  refine ⟨C, by linarith, ?_⟩
  intro p hp
  by_cases hp1 : p = 1
  · subst p
    simpa [F14.segmentBudget, F14.timeUnit] using hC
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hl : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have ht : 0 ≤ F14.timeUnit p :=
    div_nonneg (by positivity) (hlog.trans_le hl).le
  have ht' : F14.timeUnit p ≤ ((Real.pi ^ 2 / 2) / Real.log 2) * p := by
    unfold F14.timeUnit
    calc
      _ ≤ (Real.pi ^ 2 / 2) * p / Real.log 2 :=
        div_le_div_of_nonneg_left (by positivity) hlog hl
      _ = _ := by ring
  rw [F14.segmentBudget, Nat.cast_max, Nat.cast_one]
  apply max_le
  · nlinarith
  · exact (Nat.floor_le ht).trans (ht'.trans (by dsimp [C]; nlinarith))

/-- The admissible tuple supplies more slack than these comparisons need. -/
lemma exponent_margins {e : Exponents} {ξ : ℝ} (he : e.Admissible ξ) :
    0 ≤ e.rho ∧ 0 < e.delta ∧ 0 ≤ e.b - 1 ∧ e.b - 1 ≤ e.delta ∧
    0 < e.sigma - e.rho - e.delta := by
  rcases he with ⟨ht, htr, hrs, hss, _, hd, hdu, ha, hab, hb⟩
  have hgap := lt_of_lt_of_le hdu (min_le_right _ _)
  have hbδ := lt_of_lt_of_le hb (min_le_left _ _)
  constructor
  · linarith
  exact ⟨hd, by linarith, by linarith, by linarith⟩

/-- A uniform lower bound on the proposed cost at every tested level. -/
lemma proposed_lower {e : Exponents} {c P scale : ℝ} {k N : ℕ}
    (hc : 0 < c) (hP : 1 < P) (hr : 0 ≤ e.rho) (hd : 0 ≤ e.delta)
    (hs : c * P ^ e.sigma ≤ scale)
    (hN : (k + N : ℝ) ≤ (1 - e.delta / 2) * Real.log P) :
    c * Real.exp ((e.sigma - e.rho) * Real.log P) ≤ proposedBound e scale k N := by
  have hlog : 0 ≤ Real.log P := (Real.log_pos hP).le
  have hsum : (k + N : ℝ) ≤ Real.log P := by nlinarith
  have hex : Real.exp (-e.rho * Real.log P) ≤ Real.exp (-e.rho * (k + N)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hscale : 0 ≤ scale := (by positivity : 0 ≤ c * P ^ e.sigma).trans hs
  calc
    _ = (c * P ^ e.sigma) * Real.exp (-e.rho * Real.log P) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < P), mul_assoc, ← Real.exp_add]
      congr 2; ring
    _ ≤ scale * Real.exp (-e.rho * (k + N)) :=
      mul_le_mul hs hex (by positivity) hscale
    _ = _ := rfl

/-- Both numerators have the same exponential majorant. -/
lemma numerator_bounds {e : Exponents} {C P : ℝ} {p k N : ℕ}
    (hC : 0 < C) (hP : 1 < P) (hd : 0 ≤ e.delta)
    (_hb : 0 ≤ e.b - 1) (hbδ : e.b - 1 ≤ e.delta)
    (hbudget : (F14.segmentBudget p : ℝ) ≤ C * p)
    (hp : InPerimeterBand P k p)
    (hN : (k + N : ℝ) ≤ (1 - e.delta / 2) * Real.log P) :
    Real.exp ((e.b - 1) * N) ≤ (1 + C) * Real.exp (e.delta * Real.log P) ∧
    ((1 - e.delta) * Real.log P ≤ (k + N : ℝ) →
      1 + timeWidth (F14.segmentBudget p) N ≤
        (1 + C) * Real.exp (e.delta * Real.log P)) := by
  have hlog : 0 ≤ Real.log P := (Real.log_pos hP).le
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsum : (k + N : ℝ) ≤ Real.log P := by nlinarith
  have he1 : 1 ≤ Real.exp (e.delta * Real.log P) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hd hlog)
  constructor
  · calc
      _ ≤ Real.exp (e.delta * Real.log P) := Real.exp_le_exp.mpr (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hbδ) hlog])
      _ ≤ _ := by nlinarith [Real.exp_pos (e.delta * Real.log P)]
  · intro ht
    have hw : timeWidth (F14.segmentBudget p) N ≤
        C * Real.exp (e.delta * Real.log P) := by
      unfold timeWidth
      calc
        _ ≤ (C * (P * Real.exp (-(k : ℝ)))) * Real.exp (-(N : ℝ)) := by
          gcongr
          exact hbudget.trans (mul_le_mul_of_nonneg_left hp.2.2 hC.le)
        _ = C * Real.exp (Real.log P - (k + N)) := by
          rw [← Real.exp_log (by linarith : 0 < P)]
          simp only [Real.log_exp, mul_assoc, ← Real.exp_add]
          congr 2; ring
        _ ≤ _ := by gcongr; linarith
    linarith

/-- Dividing the common numerator bound by the common denominator bound. -/
lemma ratio_bound {A D c x g d X L B : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hc : 0 < c) (hx : 0 ≤ x)
    (hL : 0 ≤ L)
    (hXb : X ≤ A * Real.exp (d * x)) (hLb : L ≤ D * x)
    (hB : c * Real.exp (g * x) ≤ B) :
    X * L / B ≤ (A * D / c) * x * Real.exp (-(g - d) * x) := by
  have hb : 0 < c * Real.exp (g * x) := by positivity
  calc
    _ ≤ (A * Real.exp (d * x)) * (D * x) / (c * Real.exp (g * x)) :=
      div_le_div₀ (by positivity) (mul_le_mul hXb hLb hL (by positivity)) hb hB
    _ = (A * D / c) * x * (Real.exp (d * x) / Real.exp (g * x)) := by ring
    _ = _ := by rw [← Real.exp_sub]; congr 2; ring

/-- A logarithm times any strictly negative power tends to zero. -/
lemma envelope_tendsto (K m : ℝ) (hm : 0 < m) :
    Tendsto (fun P : ℝ => K * Real.log P * Real.exp (-m * Real.log P))
      atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 m hm).comp
    Real.tendsto_log_atTop
  simpa only [Function.comp_def, Real.rpow_one, mul_zero, mul_assoc] using h.const_mul K

end CriticalFK.P389
