import CriticalFK.P128Crit
import CriticalFK.P95Ballot
import CriticalFK.S06StatementsBoundary
import CriticalFK.S06StatementsCostsLocal

/-! P128. U4.10-ratio, pp.49–50. The residual is exactly the normalized Whitney cost times the
normalized charged mass to the power `-α`; no independence is used. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P128
open CriticalFK.S04 CriticalFK.S06

/-- The normalized node cost of U4.6. -/
def costN (γ : ℝ) (n : ℕ) (x : ℝ) (h : PlaneField) : ℝ≥0∞ :=
  nodeCost (modelProxy γ h) n x / ENNReal.ofReal
    (Real.exp (xi0 * (semicircleAverage h ((n : ℝ) + 4) x - LQGMetric.Q γ * ((n : ℝ) + 4))))

lemma ratio_algebra {a : ℝ} (ha : 0 ≤ a) (c m : ℝ≥0∞) {e₁ e₂ e : ℝ} (he : e = -e₁ + a * e₂) :
    c / m ^ a * ENNReal.ofReal (Real.exp e) =
      c / ENNReal.ofReal (Real.exp e₁) * (m / ENNReal.ofReal (Real.exp e₂)) ^ (-a) := by
  have p : ∀ u : ℝ, ENNReal.ofReal (Real.exp u) ≠ 0 := fun u => (ENNReal.ofReal_pos.2 (Real.exp_pos u)).ne'
  have i : ∀ u : ℝ, (ENNReal.ofReal (Real.exp u))⁻¹ = ENNReal.ofReal (Real.exp (-u)) := fun u => by
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos u), Real.exp_neg]
  have h1 : (m / ENNReal.ofReal (Real.exp e₂)) ^ (-a) =
      (m ^ a)⁻¹ * ENNReal.ofReal (Real.exp (a * e₂)) := by
    rw [ENNReal.rpow_neg, div_eq_mul_inv, i, ENNReal.mul_rpow_of_nonneg _ _ ha,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inr (p _)), i]
    congr 3; ring
  rw [h1, div_eq_mul_inv, div_eq_mul_inv, i, he, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

lemma alpha_mul {γ : ℝ} (hγ : 0 < γ) (θ u : ℝ) : alpha γ θ * (γ / 2 * u) = θ * xi0 * u := by
  unfold alpha S06.beta; field_simp

lemma alpha_nonneg {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 ≤ θ) : 0 ≤ alpha γ θ := by
  have hx : 0 < xi0 := gamma0_spec.2.2.1
  unfold alpha S06.beta; positivity

/-- **The residual, factored.** -/
theorem residual_eq {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 ≤ θ) (h : PlaneField) (n : ℕ) (x : ℝ) :
    S06.residual γ θ h n x =
      costN γ n x h * coarseMass γ ((n : ℝ) + 4) x 32 33 h ^ (-alpha γ θ) := by
  have ha := alpha_nonneg hγ hθ
  refine ratio_algebra ha _ _ ?_
  have hQ : Q γ = LQGMetric.Q γ := rfl
  rw [alpha_mul hγ, hQ]
  simp only [X, deficit]
  ring

lemma mul_rpow_le {s : ℝ} (hs : 0 ≤ s) (x y : ℝ≥0∞) :
    (x * y) ^ s ≤ x ^ (2 * s) + y ^ (2 * s) := by
  have h2 : ∀ z : ℝ≥0∞, z ^ (2 * s) = (z * z) ^ s := fun z => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs, ← ENNReal.rpow_add_of_nonneg _ _ hs hs]
    congr 1; ring
  rcases le_total x y with h | h
  · exact (ENNReal.rpow_le_rpow (mul_le_mul' h le_rfl) hs).trans ((h2 y).ge.trans le_add_self)
  · exact (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl h) hs).trans ((h2 x).ge.trans le_self_add)

lemma small_power {r q : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (x : ℝ≥0∞) :
    x ^ (-r) ≤ 1 + x ^ (-q) := by
  rcases le_total x 1 with h | h
  · exact (ENNReal.rpow_le_rpow_of_exponent_ge h (by linarith)).trans le_add_self
  · refine le_trans ?_ le_self_add
    rw [ENNReal.rpow_neg]
    rcases hr.eq_or_lt with rfl | hr
    · simp
    · exact ENNReal.inv_le_one.2 (ENNReal.one_le_rpow h hr)

/-- A bound of the exponent `α` which does not depend on `γ`. -/
lemma alpha_le {γ θ : ℝ} (hγ : gamma0 < γ) (hθ : θ ≤ 1) :
    alpha γ θ ≤ 2 * xi0 / gamma0 := by
  have hx : 0 < xi0 := gamma0_spec.2.2.1
  have hg : 0 < gamma0 := gamma0_spec.1
  have h3 : S06.beta γ ≤ 2 * xi0 / gamma0 := by
    unfold S06.beta; gcongr
  have h4 : 0 ≤ S06.beta γ := by unfold S06.beta; have := hg.trans hγ; positivity
  exact (mul_le_of_le_one_left h4 hθ).trans h3

/-- **U4.10-ratio** (pp.49–50). -/
theorem U4_10_ratio_of (hcost : CriticalFK.S06.U4_6_costs_whitney)
    (hct : CriticalFK.S04.U4_2_coarse_tilt) (hloc : CriticalFK.S04.U4_2_local_chaos) :
    CriticalFK.S06.U4_10_ratio := by
  intro θ hθ p hp
  have hx0 : 0 < xi0 := gamma0_spec.2.2.1
  have hgam : 0 < gamma0 := gamma0_spec.1
  obtain ⟨γw, hγw, Cw, hCw, hw⟩ := hcost 1 one_pos (2 * p) (by positivity)
  obtain ⟨γm, hγm, Cm, hCm, hm⟩ := charged_inverse hloc hct (q := 2 * xi0 / gamma0 * (2 * p)) (by positivity)
  refine ⟨max γw γm, ⟨hγw.1.trans_le (le_max_left _ _), max_lt hγw.2 hγm.2⟩,
    Cw + (1 + Cm.toReal), by positivity, fun γ hγ n x hx => ?_⟩
  have hg0 : gamma0 < γ := hγw.1.trans ((le_max_left _ _).trans_lt hγ.1)
  have hg : 0 < γ := hgam.trans hg0
  have hd : 0 < deficit θ := mul_pos (by linarith [hθ.2]) hx0
  obtain ⟨-, hm1, -, hm2⟩ := hw γ ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩ n x hx 1 (by norm_num)
  have hm3 := hm γ ⟨(le_max_right _ _).trans_lt hγ.1, hγ.2⟩ n x hx
  have hprob : IsProbabilityMeasure (gaussianTilt 1 ((n : ℝ) + 4) x) := by
    have := (P95.U4_2_ballot_of.2.choose_spec.2.choose_spec (n + 4) (by omega) x hx).1
    rwa [show ((n + 4 : ℕ) : ℝ) = (n : ℝ) + 4 by push_cast; ring] at this
  have ha0 := alpha_nonneg hg hθ.1.le
  have ha1 := alpha_le hg0 hθ.2.le
  have e : (fun h => S06.residual γ θ h n x) =
      fun h => costN γ n x h * coarseMass γ ((n : ℝ) + 4) x 32 33 h ^ (-alpha γ θ) :=
    funext fun h => residual_eq hg hθ.1.le h n x
  have hc : AEMeasurable (costN γ n x) (gaussianTilt 1 ((n : ℝ) + 4) x) := hm1
  refine ⟨?_, ?_, ae_of_all _ fun h => ?_⟩
  · rw [e]
    exact hc.mul ((measurable_coarse hloc γ _ x 32 33).pow_const _).aemeasurable
  · rw [e, S06.moment]
    calc ∫⁻ h, (costN γ n x h * coarseMass γ ((n : ℝ) + 4) x 32 33 h ^ (-alpha γ θ)) ^ p
          ∂gaussianTilt 1 ((n : ℝ) + 4) x
        ≤ ∫⁻ h, (costN γ n x h ^ (2 * p) +
            (1 + coarseMass γ ((n : ℝ) + 4) x 32 33 h ^ (-(2 * xi0 / gamma0 * (2 * p)))))
              ∂gaussianTilt 1 ((n : ℝ) + 4) x := by
          refine lintegral_mono fun h => (mul_rpow_le hp.le _ _).trans (add_le_add le_rfl ?_)
          rw [← ENNReal.rpow_mul, show -alpha γ θ * (2 * p) = -(alpha γ θ * (2 * p)) by ring]
          exact small_power (by positivity) (mul_le_mul_of_nonneg_right ha1 (by positivity)) _
      _ ≤ ENNReal.ofReal Cw + (1 + Cm) := by
          rw [lintegral_add_left' (hc.pow_const _), lintegral_add_left measurable_const,
            lintegral_const, measure_univ, mul_one]
          exact add_le_add hm2 (add_le_add le_rfl hm3)
      _ = _ := by
          rw [ENNReal.ofReal_add hCw.le (by positivity),
            ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
            ENNReal.ofReal_toReal hCm.ne]
  · have h1 : modelRatio γ θ h n x = S06.residual γ θ h n x * ENNReal.ofReal
        (Real.exp (-deficit θ * (X h n x + (LQGMetric.Q γ - 2) * ((n : ℝ) + 4)))) := by
      rw [S06.residual, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show ∀ a b : ℝ, a * b + -a * b = 0 by intros; ring]
      simp
    refine ⟨h1, h1.le.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))⟩
    have hQ : LQGMetric.Q γ - 2 = (γ - 2) ^ 2 / (2 * γ) := by unfold LQGMetric.Q; field_simp; ring
    have h2 : 0 ≤ (γ - 2) ^ 2 / (2 * γ) := by positivity
    have : 0 ≤ deficit θ * ((LQGMetric.Q γ - 2) * ((n : ℝ) + 4)) :=
      mul_nonneg hd.le (mul_nonneg (by rw [hQ]; exact h2) (by positivity))
    linarith

end CriticalFK.P128
