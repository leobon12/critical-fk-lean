import CriticalFK.P576Abs
import CriticalFK.P575PlanDefs
import CriticalFK.P511Levels

/-! The limits of the joint readings are invariant under a shift of the scale. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

lemma telescope (G : ℤ → ℝ) (A B : ℤ) (h : A ≤ B) :
    ∑ i ∈ Finset.Icc A B, G (i+1) - ∑ i ∈ Finset.Icc A B, G i = G (B+1) - G A := by
  induction B, h using Int.leInduction with
  | base => simp
  | succ B hB ih =>
    have h1 : Finset.Icc A (B+1) = insert (B+1) (Finset.Icc A B) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : B+1 ∉ Finset.Icc A B := by simp
    rw [h1, Finset.sum_insert h2, Finset.sum_insert h2]
    linarith

lemma integral_uniformOn (Λ : Finset ℤ) (G : ℤ → ℝ) :
    ∫ i, G i ∂(S20.uniformOn Λ) = (Λ.card : ℝ)⁻¹ * ∑ i ∈ Λ, G i := by
  rw [S20.uniformOn, integral_smul_measure, integral_finsetSum_measure]
  · simp [ENNReal.toReal_inv]
  · intro i _
    exact integrable_dirac (by simp)

lemma level_shift {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (A B : ℤ) (F : Ω × ℤ → ℝ) (M : ℝ)
    (hF : ∀ x, |F x| ≤ M) :
    |∫ x, F (x.1,x.2+1) ∂(Q.prod (S20.uniformOn (Finset.Icc A B))) -
      ∫ x, F x ∂(Q.prod (S20.uniformOn (Finset.Icc A B)))| ≤
        2*M*((Finset.Icc A B).card : ℝ)⁻¹ := by
  by_cases hAB : A ≤ B
  swap
  · have : Finset.Icc A B = ∅ := Finset.Icc_eq_empty hAB
    simp [this, S20.uniformOn]
  have hcard : 0 < (Finset.Icc A B).card := Finset.card_pos.mpr (Finset.nonempty_Icc.mpr hAB)
  have hfin : IsFiniteMeasure (S20.uniformOn (Finset.Icc A B)) := by
    refine ⟨?_⟩
    simp only [S20.uniformOn, Measure.smul_apply, Measure.finsetSum_apply, measure_univ,
      Finset.sum_const, smul_eq_mul, nsmul_eq_mul, mul_one]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by exact_mod_cast hcard))
      (ENNReal.natCast_lt_top _)
  have hint : ∀ F : Ω × ℤ → ℝ, (∀ x, |F x| ≤ M) →
      Integrable F (Q.prod (S20.uniformOn (Finset.Icc A B))) := fun F hF =>
    Integrable.of_bound (measurable_of_countable F).aestronglyMeasurable M
      (Eventually.of_forall hF)
  rw [integral_prod_symm _ (hint _ fun x => hF _), integral_prod_symm _ (hint _ hF),
    integral_uniformOn, integral_uniformOn, ← mul_sub,
    telescope (fun i => ∫ x, F (x,i) ∂Q) A B hAB, abs_mul, abs_inv, Nat.abs_cast, mul_comm]
  have hb : ∀ i, |∫ x, F (x,i) ∂Q| ≤ M := fun i => by
    have := norm_integral_le_of_norm_le_const (μ := Q) (f := fun x => F (x,i)) (C := M)
      (Eventually.of_forall fun x => hF _)
    simpa using this
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have := abs_sub (∫ x, F (x,B+1) ∂Q) (∫ x, F (x,A) ∂Q)
  linarith [hb (B+1), hb A]

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval φ : ℕ → ℕ} {ν : Measure (PassageArray c.moment)}

lemma reading_shift (n : ℕ) (x : (HelperSample × (Fin c.moment → ℤ)) × ℤ) :
    P575.shift (passageReading c (s n) x) = passageReading c (s n) (x.1,x.2+1) := by
  funext h a
  have : x.2 + (h+1) = x.2 + 1 + h := by ring
  simp only [P575.shift, passageReading, this]

theorem shift_invariant (hs : S20.AdmissibleSequence c s) (hl : LiftFacts c buffers s interval)
    (hν : IsPassageExtraction c buffers s interval φ ν) : ν.map P575.shift = ν := by
  have hP := hν.2.1
  have hcont : Continuous (P575.shift (d := c.moment)) :=
    continuous_pi fun h => continuous_apply (h+1)
  have : IsProbabilityMeasure (ν.map P575.shift) :=
    (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).2 hP
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have h1 := hν.2.2.2.2 f
  have h2 := (P574.weak_map hν.2.2 hcont).2.2 f
  refine tendsto_nhds_unique h2 ?_
  have hd : Tendsto (fun n => ∫ x, f x ∂((passageArrayLaw c buffers s interval (φ n)).map
      P575.shift) - ∫ x, f x ∂(passageArrayLaw c buffers s interval (φ n))) atTop (𝓝 0) := by
    have hz : Tendsto (fun n => 2*‖f‖*((S20.logLevels c (s (φ n))).card : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using ((P511.logLevels_card_inv_tendsto hs).comp hν.1.tendsto_atTop).const_mul (2*‖f‖)
    refine squeeze_zero_norm' ?_ hz
    obtain ⟨c₀,-,hb⟩ := lifted_bound hs hl
    filter_upwards [hν.1.tendsto_atTop.eventually hb] with n hn
    have := hn.2.1
    have hm : Measurable (passageReading c (s (φ n))) := measurable_of_countable _
    rw [passageArrayLaw, Measure.map_map hcont.measurable hm,
      integral_map (hcont.measurable.comp hm).aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    simp only [Function.comp, reading_shift]
    exact level_shift (S20.liftedLaw c (helperExperiment c buffers s interval) (φ n)) _ _
      (fun x => f (passageReading c (s (φ n)) x)) ‖f‖ fun x => f.norm_coe_le_norm _
  simpa using hd.add h1

lemma ae_shift {p : PassageArray c.moment → Prop} (hν : ν.map P575.shift = ν)
    (h : ∀ᵐ w ∂ν, p w) : ∀ᵐ w ∂ν, p (P575.shift w) := by
  rw [← hν] at h
  exact ae_of_ae_map P575.measurable_shift.aemeasurable h

end CriticalFK.P576
