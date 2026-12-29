import CriticalFK.S01StatementsCylinder
import MoT.S04L5A

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P44
open S01

/-- A measurable upper envelope on one Brownian unit interval. -/
def radialEnvelope (b a : ℝ) (k : ℕ) (w : VectorPath) : ℝ≥0∞ :=
  ⨆ t ∈ Icc (k : ℝ≥0) (k + 1), ENNReal.ofReal (Real.exp (-b * MoT.condPos 1 a w t))

theorem measurable_radialEnvelope (b a : ℝ) (k : ℕ) :
    Measurable (radialEnvelope b a k) := MoT.S04L5A.measurable_sup_exp _ _ _ _

theorem radialInf_pos_envelope {b₀ b : ℝ} (hb : b₀ ≤ b) (a : ℝ)
    (k : ℕ) (ω : ShapeSample) :
    ENNReal.ofReal (Real.exp (-b * radialInf a ω k (k + 1))) ≤
      radialEnvelope b₀ a k ω.1 := by
  have he : EqOn (radialDeficit a ω)
      (fun t : ℝ => MoT.condPos 1 a ω.1 t.toNNReal) (Icc (k : ℝ) (k + 1)) := by
    intro t ht
    simp [radialDeficit, (Nat.cast_nonneg k).trans ht.1]
  have hc : ContinuousOn (radialDeficit a ω) (Icc (k : ℝ) (k + 1)) :=
    ((MoT.continuous_condPos 1 a ω.1).comp (by fun_prop)).continuousOn.congr he
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_sInf_image_eq
    (nonempty_Icc.2 (by linarith : (k : ℝ) ≤ k + 1)) hc
  have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht.1
  have hti : t.toNNReal ∈ Icc (k : ℝ≥0) (k + 1) := by
    constructor
    · exact_mod_cast (show (k : ℝ) ≤ (t.toNNReal : ℝ) from by simpa [ht0] using ht.1)
    · exact_mod_cast (show (t.toNNReal : ℝ) ≤ (k : ℝ) + 1 from by simpa [ht0] using ht.2)
  rw [radialInf, hmin, he ht]
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans
    (le_iSup_of_le t.toNNReal (le_iSup_of_le hti le_rfl))
  exact mul_le_mul_of_nonneg_right (neg_le_neg hb) (MoT.condPos_nonneg _ _ _ _)

theorem radialInf_neg_envelope {b₀ b : ℝ} (hb : b₀ ≤ b) (a : ℝ)
    (k : ℕ) (hk : 1 ≤ k) (ω : ShapeSample) :
    ENNReal.ofReal (Real.exp (-b * radialInf a ω (-(k : ℝ) - 1) (-(k : ℝ)))) ≤
      radialEnvelope b₀ a k ω.2.1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have he : EqOn (radialDeficit a ω)
      (fun t : ℝ => MoT.condPos 1 a ω.2.1 (-t).toNNReal)
      (Icc (-(k : ℝ) - 1) (-(k : ℝ))) := by
    intro t ht
    simp [radialDeficit, show ¬0 ≤ t by linarith [ht.2]]
  have hc : ContinuousOn (radialDeficit a ω) (Icc (-(k : ℝ) - 1) (-(k : ℝ))) :=
    ((MoT.continuous_condPos 1 a ω.2.1).comp (by fun_prop)).continuousOn.congr he
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_sInf_image_eq
    (nonempty_Icc.2 (by linarith : -(k : ℝ) - 1 ≤ -(k : ℝ))) hc
  have ht0 : 0 ≤ -t := by linarith [ht.2]
  have hti : (-t).toNNReal ∈ Icc (k : ℝ≥0) (k + 1) := by
    constructor
    · exact_mod_cast (show (k : ℝ) ≤ ((-t).toNNReal : ℝ) by rw [Real.coe_toNNReal _ ht0]; linarith [ht.2])
    · exact_mod_cast (show (((-t).toNNReal : ℝ)) ≤ (k : ℝ) + 1 by rw [Real.coe_toNNReal _ ht0]; linarith [ht.1])
  rw [radialInf, hmin, he ht]
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans
    (le_iSup_of_le (-t).toNNReal (le_iSup_of_le hti le_rfl))
  exact mul_le_mul_of_nonneg_right (neg_le_neg hb) (MoT.condPos_nonneg _ _ _ _)

/-- A nonnegative real integral is bounded by any finite upper bound on its
nonnegative integral; this also covers the total Bochner integral convention. -/
theorem integral_le_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂P ≤ ENNReal.ofReal C) :
    ∫ x, f x ∂P ≤ C := by
  calc
    _ ≤ ‖∫ x, f x ∂P‖ := le_abs_self _
    _ ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂P).toReal := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hf _)] using norm_integral_le_lintegral_norm (μ := P) f
    _ ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = C := ENNReal.toReal_ofReal hC

/-- E2.4 follows directly from the proved Brownian unit-interval estimate. -/
theorem E2_4_of : S01.E2_4 := by
  intro b₀ hb₀ b₁ hb₁
  obtain ⟨C, hC⟩ := MoT.S04L5A.decay_uniform (v := 1) (by norm_num) hb₀ 1
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro b hb a ha k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hbound : (∫⁻ w, radialEnvelope b₀ a k w ∂vectorWiener) ≤
      ENNReal.ofReal (max C 1 * (k : ℝ) ^ (-3 / 2 : ℝ)) := by
    refine (hC a ha k).trans (ENNReal.ofReal_le_ofReal ?_)
    calc C * (1 + (k : ℝ)) ^ (-(3 / 2) : ℝ) ≤
        max C 1 * (1 + (k : ℝ)) ^ (-(3 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 1 * (k : ℝ) ^ (-3 / 2 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (le_max_right _ _))
        convert Real.rpow_le_rpow_of_nonpos hk0 (show (k : ℝ) ≤ 1 + k by linarith) (show (-3 / 2 : ℝ) ≤ 0 by norm_num) using 1 <;> congr 1 <;> norm_num
  have hp : (∫⁻ ω : ShapeSample, radialEnvelope b₀ a k ω.1 ∂shapeLaw) =
      ∫⁻ w, radialEnvelope b₀ a k w ∂vectorWiener :=
    (measurePreserving_fst (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw)).lintegral_comp
      (measurable_radialEnvelope _ _ _)
  have hn : (∫⁻ ω : ShapeSample, radialEnvelope b₀ a k ω.2.1 ∂shapeLaw) =
      ∫⁻ w, radialEnvelope b₀ a k w ∂vectorWiener :=
    ((measurePreserving_fst (μ := vectorWiener) (ν := lateralLaw)).comp
      (measurePreserving_snd (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw))).lintegral_comp
      (measurable_radialEnvelope _ _ _)
  constructor
  · apply integral_le_of_lintegral_le shapeLaw (fun _ => (Real.exp_pos _).le) (by positivity)
    exact (lintegral_mono (radialInf_pos_envelope hb.1 a k)).trans (hp.le.trans hbound)
  · apply integral_le_of_lintegral_le shapeLaw (fun _ => (Real.exp_pos _).le) (by positivity)
    exact (lintegral_mono (radialInf_neg_envelope hb.1 a k hk)).trans (hn.le.trans hbound)

end CriticalFK.P44
