import CriticalFK.S31StatementsCircles
import CriticalFK.S31StatementsBrownian
import IGBlueprint.Lib.N76_1ScalarReadings

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57
open S31

lemma weight_bounds {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) :
    0 ≤ weight δ R ∧ weight δ R ≤ 2 * R := by
  by_cases h0 : δ = 0
  · simp [S31.weight, h0, hR]
  have hd : 0 < δ := lt_of_le_of_ne hδ (Ne.symm h0)
  rw [S31.weight, if_neg h0]
  constructor
  · apply div_nonneg _ hδ
    have he : Real.exp (-2 * δ * R) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  · apply (div_le_iff₀ hd).mpr
    have he := Real.add_one_le_exp (-2 * δ * R)
    nlinarith

lemma weight_saturation {δ R : ℝ} (hδ : 0 < δ) : weight δ R ≤ 1 / δ := by
  rw [S31.weight, if_neg (ne_of_gt hδ)]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-2 * δ * R)]) hδ.le

lemma continuous_weight (δ : ℝ) : Continuous (weight δ) := by
  unfold S31.weight
  split_ifs <;> fun_prop

lemma measurable_circle {U : Window} (x : ℂ) (s : ℝ) :
    Measurable (fun h : Fld U => circle h x s) :=
  (Lib.N76_1Readings.measurable_quantumCircle U).comp
    (show Measurable (fun h : Fld U => (h, x, Real.exp (-s))) from
      measurable_id.prodMk (measurable_const.prodMk measurable_const))

lemma endpoint_exp_bound {b T δ R : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hR : 0 ≤ R) :
    Real.exp ((2 - δ) * (b + 2 * T - R) - (2 - δ) ^ 2 * T / 2) ≤
      Real.exp (2 * b + 2 * T - R) := by
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ δ * b := mul_nonneg hδ.1 hb
  have h2 : 0 ≤ δ ^ 2 * T := mul_nonneg (sq_nonneg δ) hT
  have h3 : 0 ≤ (1 - δ) * R := mul_nonneg (sub_nonneg.mpr hδ.2) hR
  nlinarith

lemma endpoint_weight_bound {b T δ R : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hR : 0 ≤ R) :
    Real.exp ((2 - δ) * (b + 2 * T - R) - (2 - δ) ^ 2 * T / 2) * weight δ R ≤
      4 * Real.exp (2 * b) * Real.exp (2 * T - R / 2) := by
  have hw := weight_bounds hδ.1 hR
  have hRexp : 2 * R ≤ 4 * Real.exp (R / 2) := by
    linarith [Real.add_one_le_exp (R / 2)]
  calc
    _ ≤ Real.exp (2 * b + 2 * T - R) * (4 * Real.exp (R / 2)) :=
      mul_le_mul (endpoint_exp_bound hb hT hδ hR) (hw.2.trans hRexp)
        hw.1 (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2 <;> ring

lemma goodDensity_bounds {U : Window} {b n T δ : ℝ} (hb : 0 ≤ b)
    (hT : 0 ≤ T) (hnT : n ≤ T) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (h : Fld U) (x : ℂ) :
    0 ≤ goodDensity b n δ T h x ∧
      goodDensity b n δ T h x ≤
        4 * Real.exp (2 * b) * Real.exp (2 * T - barrier T / 2) := by
  unfold goodDensity
  split_ifs with hg
  · have hbar : 0 ≤ barrier T := Real.rpow_nonneg hT _
    have hR : barrier T ≤ deficit b h x T := hg T ⟨hnT, le_rfl⟩
    refine ⟨mul_nonneg (Real.exp_pos _).le (weight_bounds hδ.1 (hbar.trans hR)).1, ?_⟩
    have he := endpoint_weight_bound hb hT hδ (hbar.trans hR)
    have hid : b + 2 * T - deficit b h x T = circle h x T := by unfold deficit; ring
    rw [hid] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  · exact ⟨le_rfl, by positivity⟩

lemma goodSHDensity_bounds {U : Window} {b n T : ℝ} (hb : 0 ≤ b)
    (hT : 0 ≤ T) (hnT : n ≤ T) (h : Fld U) (x : ℂ) :
    0 ≤ goodSHDensity b n T h x ∧
      goodSHDensity b n T h x ≤
        4 * Real.exp (2 * b) * Real.sqrt T * Real.exp (2 * T - barrier T / 2) := by
  unfold goodSHDensity
  split_ifs with hg
  · have hbar : 0 ≤ barrier T := Real.rpow_nonneg hT _
    have hR : barrier T ≤ deficit b h x T := hg T ⟨hnT, le_rfl⟩
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le, ?_⟩
    have he : exponential 2 T h x ≤ Real.exp (2 * b) *
        Real.exp (2 * T - barrier T / 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [deficit] at hR
      nlinarith
    calc
      _ ≤ Real.sqrt T * (Real.exp (2 * b) * Real.exp (2 * T - barrier T / 2)) :=
        mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
      _ ≤ _ := by
        have hn : 0 ≤ Real.sqrt T * (Real.exp (2 * b) *
          Real.exp (2 * T - barrier T / 2)) := by positivity
        nlinarith
  · exact ⟨le_rfl, by positivity⟩

end CriticalFK.P57
