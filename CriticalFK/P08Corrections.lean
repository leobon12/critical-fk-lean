import CriticalFK.P08LateralCoupling
import CriticalFK.P08Product

noncomputable section
open MeasureTheory Set IGBlueprint MoT MoT.Anc
open scoped ENNReal

namespace CriticalFK.P08

/-- A pointwise harmonic envelope; outer probabilities avoid a choice of representative. -/
def harmonicEnvelope (R : PlaneField → PlaneField) (h : PlaneField) : ℝ≥0∞ :=
  ⨆ (g : ℂ → ℝ) (_ : InteractingSLE.GFF.IsHarmRep (ballW 0 1)
    (InteractingSLE.GFF.restrictDist (ballW 0 1) (R h)) g),
    ⨆ (z : ℂ) (_ : z ∈ Metric.closedBall 0 (1 / 2 : ℝ)),
      ENNReal.ofReal (Real.exp (2 * |g z|))

theorem le_harmonicEnvelope {R : PlaneField → PlaneField} {h : PlaneField}
    {g : ℂ → ℝ} (hg : InteractingSLE.GFF.IsHarmRep (ballW 0 1)
      (InteractingSLE.GFF.restrictDist (ballW 0 1) (R h)) g)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 (1 / 2 : ℝ)) :
    ENNReal.ofReal (Real.exp (2 * |g z|)) ≤ harmonicEnvelope R h :=
  le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le z (le_iSup_of_le hz le_rfl)))

theorem harmonicEnvelope_tail {R : PlaneField → PlaneField} {C b : ℝ} (hb : 0 < b)
    (h : ∀ u : ℝ, 0 ≤ u →
      pinnedLaw {h | ∃ g : ℂ → ℝ,
        InteractingSLE.GFF.IsHarmRep (ballW 0 1)
          (InteractingSLE.GFF.restrictDist (ballW 0 1) (R h)) g ∧
        ∃ z ∈ Metric.closedBall 0 (1 / 2 : ℝ), u < |g z|} ≤
          ENNReal.ofReal (C * Real.exp (-b * u ^ 2))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 1 ≤ t →
      pinnedLaw {ω | ENNReal.ofReal t < harmonicEnvelope R ω} ≤
        ENNReal.ofReal (D * t ^ (-1 : ℝ)) := by
  refine ⟨max C 0 * Real.exp (1 / b), by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  have hsub : {ω | ENNReal.ofReal t < harmonicEnvelope R ω} ⊆
      {ω | ∃ g : ℂ → ℝ,
        InteractingSLE.GFF.IsHarmRep (ballW 0 1)
          (InteractingSLE.GFF.restrictDist (ballW 0 1) (R ω)) g ∧
        ∃ z ∈ Metric.closedBall 0 (1 / 2 : ℝ), Real.log t / 2 < |g z|} := by
    intro ω hω
    by_contra hn
    have hbound : harmonicEnvelope R ω ≤ ENNReal.ofReal t := by
      refine iSup_le fun g => iSup_le fun hg => iSup_le fun z => iSup_le fun hz => ?_
      have hg' : |g z| ≤ Real.log t / 2 :=
        not_lt.1 (fun hlt => hn ⟨g, hg, z, hz, hlt⟩)
      calc ENNReal.ofReal (Real.exp (2 * |g z|)) ≤ ENNReal.ofReal (Real.exp (Real.log t)) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
        _ = ENNReal.ofReal t := by rw [Real.exp_log ht0]
    exact not_lt_of_ge hbound hω
  refine (measure_mono hsub).trans ((h (Real.log t / 2) (by positivity)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have he : -b * (Real.log t / 2) ^ 2 ≤ 1 / b - Real.log t := by
    have hs := sq_nonneg (b * Real.log t - 2)
    apply (mul_le_mul_iff_right₀ hb).1
    field_simp
    nlinarith
  calc C * Real.exp (-b * (Real.log t / 2) ^ 2) ≤
      max C 0 * Real.exp (1 / b - Real.log t) :=
        mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 he)
          (Real.exp_pos _).le (le_max_right _ _)
    _ = (max C 0 * Real.exp (1 / b)) * t ^ (-1 : ℝ) := by
      rw [Real.exp_sub, Real.exp_log ht0, Real.rpow_neg_one]
      ring

def radialEnvelope (X : C(ℝ, ℝ)) : ℝ≥0∞ :=
  S04L6.wS 2 (-3) X + S04L6.wS (-2) (-3) X

theorem radialEnvelope_measurable : Measurable radialEnvelope :=
  (S04L6.measurable_wS _ _).add (S04L6.measurable_wS _ _)

theorem le_radialEnvelope (X : C(ℝ, ℝ)) {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) (-2)) :
    ENNReal.ofReal (Real.exp (2 * |X t|)) ≤ radialEnvelope X := by
  have ht' : t ∈ Icc (-3 : ℝ) (-3 + 1) := by convert ht using 1 <;> norm_num
  rcases le_total 0 (X t) with h | h
  · rw [abs_of_nonneg h]
    exact (S04L6.le_wS 2 X ht').trans le_self_add
  · rw [abs_of_nonpos h, show 2 * -X t = -2 * X t by ring]
    exact (S04L6.le_wS (-2) X ht').trans le_add_self

theorem radialEnvelope_finite : (∫⁻ X, radialEnvelope X ∂S03F3.radLaw 1) ≠ ⊤ := by
  obtain ⟨C, hC, h⟩ := S04L6.lintegral_wS (v := 1) zero_le_one 2
  obtain ⟨D, hD, hd⟩ := S04L6.lintegral_wS (v := 1) zero_le_one (-2)
  have h1 : (∫⁻ X, S04L6.wS 2 (-3) X ∂S03F3.radLaw 1) < ⊤ := by
    have h1 := (h 2).1
    norm_num only [Nat.cast_ofNat, show (-(2 + 1) : ℝ) = -3 by norm_num] at h1
    exact h1.trans_lt ENNReal.ofReal_lt_top
  have h2 : (∫⁻ X, S04L6.wS (-2) (-3) X ∂S03F3.radLaw 1) < ⊤ := by
    have h2 := (hd 2).1
    norm_num only [Nat.cast_ofNat, show (-(2 + 1) : ℝ) = -3 by norm_num] at h2
    exact h2.trans_lt ENNReal.ofReal_lt_top
  dsimp only [radialEnvelope]
  rw [lintegral_add_left (S04L6.measurable_wS _ _)]
  exact (ENNReal.add_lt_top.2 ⟨h1, h2⟩).ne

end CriticalFK.P08
