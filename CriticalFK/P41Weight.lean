import CriticalFK.S31StatementsBrownian

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P41
open S31

@[simp] lemma weight_zero_drift (R : ℝ) : weight 0 R = 2 * R := by simp [weight]
@[simp] lemma weight_at_zero (δ : ℝ) : weight δ 0 = 0 := by simp [weight]

lemma continuous_weight (δ : ℝ) : Continuous (weight δ) := by
  unfold weight
  split_ifs <;> fun_prop

lemma weight_bounds {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) :
    0 ≤ weight δ R ∧ weight δ R ≤ 2 * R := by
  by_cases h0 : δ = 0
  · simp [h0, hR]
  have hd : 0 < δ := lt_of_le_of_ne hδ (Ne.symm h0)
  rw [weight, if_neg h0]
  constructor
  · apply div_nonneg _ hδ
    have he : Real.exp (-2 * δ * R) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  · apply (div_le_iff₀ hd).mpr
    have he := Real.add_one_le_exp (-2 * δ * R)
    nlinarith

lemma weight_lower {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) :
    2 * R * Real.exp (-2 * δ * R) ≤ weight δ R := by
  by_cases h0 : δ = 0
  · simp [h0]
  have hd : 0 < δ := lt_of_le_of_ne hδ (Ne.symm h0)
  rw [weight, if_neg h0]
  apply (le_div_iff₀ hd).mpr
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * δ * R))
    (Real.exp_pos (-2 * δ * R)).le
  have hid : Real.exp (2 * δ * R) * Real.exp (-2 * δ * R) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  rw [hid] at he
  nlinarith

lemma weight_increment (δ R S : ℝ) :
    weight δ S - weight δ R = Real.exp (-2 * δ * R) * weight δ (S - R) := by
  by_cases h0 : δ = 0
  · simp [h0]; ring
  simp only [weight, if_neg h0]
  have he : Real.exp (-2 * δ * R) * Real.exp (-2 * δ * (S - R)) =
      Real.exp (-2 * δ * S) := by rw [← Real.exp_add]; congr 1; ring
  field_simp
  simp only [neg_mul] at he
  nlinarith

lemma weight_increment_bounds {δ R S : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hS : R ≤ S) :
    0 ≤ weight δ S - weight δ R ∧ weight δ S - weight δ R ≤ 2 * (S - R) := by
  rw [weight_increment]
  have hw := weight_bounds hδ (sub_nonneg.mpr hS)
  have he : Real.exp (-2 * δ * R) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact ⟨mul_nonneg (Real.exp_pos _).le hw.1,
    (mul_le_mul_of_nonneg_right he hw.1).trans (by simpa using hw.2)⟩

lemma weight_uniform_error {δ L R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hRL : R ≤ L) :
    |weight δ R - 2 * R| ≤ 2 * L * (1 - Real.exp (-2 * δ * L)) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (weight_bounds hδ hR).2)]
  have he : Real.exp (-2 * δ * L) ≤ Real.exp (-2 * δ * R) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have he1 : Real.exp (-2 * δ * L) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hR.trans hRL])
  have hlo := weight_lower hδ hR
  have hmul := mul_le_mul_of_nonneg_left he (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hR)
  have hmul' := mul_le_mul_of_nonneg_right hRL (sub_nonneg.mpr he1)
  nlinarith

theorem B0_Weight_of : CriticalFK.S31.B0_Weight := by
  refine ⟨fun δ hδ R hR => weight_bounds hδ.1 hR,
    fun δ hδ R hR S hS => weight_increment_bounds hδ.1 hR hS, ?_⟩
  intro L hL ε hε
  have hc : Continuous (fun δ : ℝ => 2 * L * (1 - Real.exp (-2 * δ * L))) := by fun_prop
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), 2 * L * (1 - Real.exp (-2 * δ * L)) < ε :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ hδ hmem
  intro R hR
  exact (weight_uniform_error hmem.1 hR.1 hR.2).trans_lt hδ

lemma weight_eq_sFun (δ R : ℝ) : weight δ R = 2 * MoT.S04L1.sFun 1 δ R := by
  unfold weight MoT.S04L1.sFun
  split_ifs with h
  · rfl
  · simp only [div_one]
    field_simp

end CriticalFK.P41
