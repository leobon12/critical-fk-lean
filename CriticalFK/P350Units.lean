import CriticalFK.S16StatementsBoundary
import CriticalFK.P02LocalMetric

/-! P350: the units of Section 9 (pp. 155–156) and the infimal form of the upper comparison (D9.1). -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P350

theorem weight_inv (ξ : ℝ) (i : ℤ) :
    Real.exp (ξ * ((i : ℝ) * Real.log 2)) = (S18.weight ξ i)⁻¹ := by
  rw [S18.weight, ← Real.rpow_neg zero_le_two, Real.rpow_def_of_pos zero_lt_two]
  congr 1; ring

/-- The chosen all-height metric is homogeneous for every critical metric `D`. -/
theorem localMetric_shift (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    (U : Window) (h : Fld U) (b : ℝ) (x y : U) :
    S02.localMetric ξ D U (shift h b) (x, y) =
      ENNReal.ofReal (Real.exp ((ξ : ℝ) * b)) * S02.localMetric ξ D U h (x, y) :=
  (P02.L2_10_of.2 ξ D hD).1.homogeneous U h b x y

theorem U9_units_of : CriticalFK.S16.U9_units := by
  refine ⟨fun j => rfl, fun ξ i _ => ⟨Real.rpow_pos_of_pos zero_lt_two _, weight_inv ξ i⟩,
    localMetric_shift, fun T a b k hT hlim hab => ?_⟩
  have h0 : Tendsto (fun n => (k : ℝ) / T n) atTop (𝓝 0) := hlim.const_div_atTop _
  refine squeeze_zero_norm (fun n => ?_) h0
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hT n)]
  exact div_le_div_of_nonneg_right (hab n) (hT n).le

theorem UpperInfimalEquivalence_of : CriticalFK.S16.UpperInfimalEquivalence := by
  intro Ω O W E d C ω
  constructor
  · intro h p _ L hL ε hε
    -- a path whose length is within ε/(2(C+1)) of the infimum
    set δ : ℝ≥0 := ε / (C + 1) with hδ
    have hC : 0 < C + 1 := by positivity
    have hδ0 : 0 < δ := div_pos hε hC
    have hlt : L < L + δ := ENNReal.lt_add_right hL.ne (by exact_mod_cast hδ0.ne')
    simp only [L, iInf_lt_iff] at hlt
    obtain ⟨γ, h1, h2, h3, h4⟩ := hlt
    have hCδ : C * δ ≤ ε / 1 * 1 := by
      rw [hδ, div_one, mul_one, mul_div_assoc', div_le_iff₀ hC, mul_comm]
      exact mul_le_mul_of_nonneg_left (by simp) hε.le
    -- the remaining part of the error
    have hrest : C * δ + δ = ε := by
      rw [← add_one_mul, hδ, mul_div_cancel₀ _ hC.ne']
    filter_upwards [h γ h1 h2 p h3 δ hδ0] with n hn
    obtain ⟨w, h5, h6, h7⟩ := hn
    refine ⟨w, h5, h6, h7.trans ?_⟩
    calc (C : ℝ≥0∞) * P02.curveLength d γ + δ ≤ C * (L + δ) + δ := by gcongr
      _ = C * L + ((C * δ + δ : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
      _ = _ := by rw [hrest]
  · intro h γ h1 h2 p h3 ε hε
    have hle : (⨅ (γ : C(unitInterval, O)) (_ : ∃ s t, γ s ≠ γ t)
        (_ : P02.curveLength d γ < ∞) (_ : S17.StrictlyFollows p γ), P02.curveLength d γ) ≤
        P02.curveLength d γ :=
      iInf_le_of_le γ (iInf_le_of_le h1 (iInf_le_of_le h2 (iInf_le _ h3)))
    filter_upwards [h p h3.1 (hle.trans_lt h2) ε hε] with n hn
    obtain ⟨w, h5, h6, h7⟩ := hn
    exact ⟨w, h5, h6, h7.trans (by gcongr)⟩

end CriticalFK.P350
#print axioms CriticalFK.P350.U9_units_of
#print axioms CriticalFK.P350.UpperInfimalEquivalence_of
