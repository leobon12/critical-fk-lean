import CriticalFK.P564Varying
import CriticalFK.P564Envelope
import CriticalFK.P564Kernel
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The two clauses of `S13.U7_4_nuisance` from three facts at finite sizes: the rest is
asymptotically independent of the readings given the key; most keys are valid; along valid
keys whose scales converge the conditional laws have one common limit. No measurability in
the scales is assumed: the kernel is found from the upper envelopes. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Classical BoundedContinuousFunction
namespace CriticalFK.P564

section
variable {X A S U N : Type*} [MeasurableSpace X] [Countable A] [MeasurableSpace A]
  [DiscreteMeasurableSpace A]
  [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
  [TopologicalSpace.PseudoMetrizableSpace U]
  [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [TopologicalSpace.PseudoMetrizableSpace N]
  {μ : ℕ → Measure X} {key : ℕ → X → A} {σ : ℕ → A → S} {V : ℕ → A → Prop}
  {read : ℕ → X → S × U} {rest : ℕ → X → N} {J : Measure ((S × U) × N)}

/-- Almost every limit scale is approached by the scales of valid keys. -/
theorem approached_ae (hrm : ∀ j, AEMeasurable (fun x => (read j x, rest j x)) (μ j))
    (hJ : S03.WeakLimit (fun j => (μ j).map fun x => (read j x, rest j x)) J)
    (hσ : ∀ j, ∀ᵐ x ∂μ j, (read j x).1 = σ j (key j x))
    (hV : Tendsto (fun j => μ j {x | ¬ V j (key j x)}) atTop (𝓝 0)) :
    ∀ᵐ s ∂J.fst.fst, Approached σ V s := by
  have hJf := hJ.2.1
  filter_upwards [Measure.support_mem_ae (μ := J.fst.fst)] with s hs ε hε
  let h : ((S × U) × N) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun e => max 0 (1 - dist e.1.1 s / ε)) (by fun_prop) 1 fun e => by
      have : 0 ≤ dist e.1.1 s / ε := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith)
  have hh0 : ∀ e, 0 ≤ h e := fun e => le_max_left _ _
  have hh1 : ∀ e, h e ≤ 1 := fun e => (le_abs_self _).trans (h.norm_coe_le_norm e |>.trans
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _))
  have hpos : 0 < ∫ e, h e ∂J := by
    rw [integral_pos_iff_support_of_nonneg hh0 (h.integrable J)]
    have hb : 0 < J.fst.fst (Metric.ball s ε) :=
      (Measure.mem_support_iff_forall s).1 hs _ (Metric.ball_mem_nhds s hε)
    rw [Measure.fst_apply Metric.isOpen_ball.measurableSet,
      Measure.fst_apply (measurable_fst Metric.isOpen_ball.measurableSet)] at hb
    refine hb.trans_le (measure_mono fun e he => ?_)
    have he' : dist e.1.1 s < ε := he
    have : dist e.1.1 s / ε < 1 := (div_lt_one hε).2 he'
    exact ne_of_gt (lt_max_of_lt_right (by linarith) : 0 < max 0 (1 - dist e.1.1 s / ε))
  have hlim := hJ.2.2 h
  have hV' : Tendsto (fun j => (μ j {x | ¬ V j (key j x)}).toReal) atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hV
  filter_upwards [hlim.eventually (lt_mem_nhds (half_lt_self hpos)),
    hV'.eventually (gt_mem_nhds (half_pos hpos)), hV.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
    with j h1 h2 h3
  by_contra hno
  push Not at hno
  rw [integral_map (hrm j) h.continuous.measurable.aestronglyMeasurable] at h1
  have hle : ∫ x, h (read j x, rest j x) ∂μ j ≤ (μ j {x | ¬ V j (key j x)}).toReal := by
    let B := toMeasurable (μ j) {x | ¬ V j (key j x)}
    have hB : μ j B = μ j {x | ¬ V j (key j x)} := measure_toMeasurable _
    calc ∫ x, h (read j x, rest j x) ∂μ j ≤ ∫ x, B.indicator (fun _ => (1:ℝ)) x ∂μ j := by
          refine integral_mono_of_nonneg (.of_forall fun x => hh0 _)
            ((integrable_indicator_iff (measurableSet_toMeasurable _ _)).2
              (integrableOn_const (by rw [hB]; exact h3.ne))) ?_
          filter_upwards [hσ j] with x hx
          by_cases hv : V j (key j x)
          · have hd := hno _ hv
            rw [← hx] at hd
            have : 1 ≤ dist (read j x).1 s / ε := (one_le_div hε).2 hd
            have h0 : h (read j x, rest j x) = 0 := max_eq_left (by
              change 1 - dist (read j x).1 s / ε ≤ 0
              linarith)
            rw [h0]
            exact indicator_nonneg (fun _ _ => zero_le_one) x
          · have hx' : x ∈ B := subset_toMeasurable _ _ hv
            simpa [hx'] using hh1 (read j x, rest j x)
      _ = _ := by
          rw [integral_indicator_const _ (measurableSet_toMeasurable _ _)]
          rw [measureReal_def, hB, smul_eq_mul, mul_one]
  linarith

/-- The keys may be replaced by the limit kernel in every bounded test of the readings. -/
theorem key_integral_tendsto (hμ : ∀ j, IsFiniteMeasure (μ j)) (hkey : ∀ j, Measurable (key j))
    (hrm : ∀ j, AEMeasurable (fun x => (read j x, rest j x)) (μ j))
    (hJ : S03.WeakLimit (fun j => (μ j).map fun x => (read j x, rest j x)) J)
    (hσ : ∀ j, ∀ᵐ x ∂μ j, (read j x).1 = σ j (key j x))
    (hV : Tendsto (fun j => μ j {x | ¬ V j (key j x)}) atTop (𝓝 0))
    {G : ℕ → A → ℝ} {C : ℝ} (hC : 0 ≤ C) (hG : ∀ j k, |G j k| ≤ C) {g : S → ℝ}
    (hg : Measurable g)
    (hl : ∀ᵐ s ∂J.fst.fst, ∀ a : ℕ → A, (∀ᶠ j in atTop, V j (a j)) →
      Tendsto (fun j => σ j (a j)) atTop (𝓝 s) → Tendsto (fun j => G j (a j)) atTop (𝓝 (g s)))
    (φ : (S × U) →ᵇ ℝ) :
    Tendsto (fun j => ∫ x, φ (read j x) * G j (key j x) ∂μ j) atTop
      (𝓝 (∫ e, φ e * g e.1 ∂J.fst)) := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric U
  have hJf := hJ.2.1
  have hr : ∀ j, AEMeasurable (read j) (μ j) := fun j => (hrm j).fst
  have hG' : ∀ j k, |(fun j k => -G j k) j k| ≤ C := fun j k => by simpa using hG j k
  let P := envelope σ V G C
  let M := envelope σ V (fun j k => -G j k) C
  have hP : ∀ j s, |P j s| ≤ C := envelope_abs_le hC hG
  have hM : ∀ j s, |M j s| ≤ C := envelope_abs_le hC hG'
  have hPm : ∀ j, Measurable (P j) := fun j => measurable_envelope j
  have hMm : ∀ j, Measurable (M j) := fun j => measurable_envelope j
  have hread : S03.WeakLimit (fun j => (μ j).map (read j)) J.fst := by
    refine ⟨fun j => inferInstance, inferInstance, fun f => ?_⟩
    have h1 := hJ.2.2 (f.compContinuous ⟨Prod.fst, continuous_fst⟩)
    have h2 : ∫ e, f e ∂J.fst = ∫ e, f e.1 ∂J := by
      rw [Measure.fst, integral_map measurable_fst.aemeasurable
        f.continuous.measurable.aestronglyMeasurable]
    have h3 : ∀ j, ∫ e, f e ∂(μ j).map (read j) =
        ∫ e, f e.1 ∂(μ j).map fun x => (read j x, rest j x) := by
      intro j
      rw [integral_map (hr j) f.continuous.measurable.aestronglyMeasurable,
        integral_map (hrm j) (by fun_prop :
          Continuous fun e : (S × U) × N => f e.1).measurable.aestronglyMeasurable]
    simp only [h2, h3]
    exact h1
  have happ := approached_ae hrm hJ hσ hV
  have hgood : ∀ᵐ e ∂J.fst, ∀ y : ℕ → S × U, Tendsto y atTop (𝓝 e) →
      Tendsto (fun j => P j (y j).1) atTop (𝓝 (g e.1)) ∧
      Tendsto (fun j => M j (y j).1) atTop (𝓝 (-g e.1)) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (happ.and hl)] with e he y hy
    have hy1 := (continuous_fst.tendsto e).comp hy
    exact ⟨envelope_tendsto hG he.1 he.2 hy1,
      envelope_tendsto hG' he.1 (fun a h1 h2 => (he.2 a h1 h2).neg) hy1⟩
  have hφ : ∀ e, |φ e| ≤ ‖φ‖ := φ.norm_coe_le_norm
  have mPM : ∀ j, Measurable fun e : S × U => P j e.1 + M j e.1 := fun j =>
    ((hPm j).comp measurable_fst).add ((hMm j).comp measurable_fst)
  have mφP : ∀ j, Measurable fun e : S × U => φ e * P j e.1 := fun j =>
    φ.continuous.measurable.mul ((hPm j).comp measurable_fst)
  -- the upper envelope has the right limit
  have t1 : Tendsto (fun j => ∫ e, φ e * P j e.1 ∂(μ j).map (read j)) atTop
      (𝓝 (∫ e, φ e * g e.1 ∂J.fst)) := by
    refine finite_varying hread
      (fun j => φ.continuous.measurable.mul ((hPm j).comp measurable_fst))
      (φ.continuous.measurable.mul (hg.comp measurable_fst)) (‖φ‖ * C) (fun j e => ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul (hφ e) (hP j e.1) (norm_nonneg _) (norm_nonneg _)
    · filter_upwards [hgood] with e he y hy
      exact ((φ.continuous.tendsto e).comp hy).mul (he y hy).1
  -- the two envelopes come together
  have t2 : Tendsto (fun j => ∫ e, (P j e.1 + M j e.1) ∂(μ j).map (read j)) atTop (𝓝 0) := by
    have := finite_varying (g := fun _ => 0) hread
      (fun j => ((hPm j).comp measurable_fst).add ((hMm j).comp measurable_fst))
      measurable_const (C + C)
      (fun j e => (norm_add_le _ _).trans (add_le_add (hP j e.1) (hM j e.1))) (by
        filter_upwards [hgood] with e he y hy
        simpa using (he y hy).1.add (he y hy).2)
    simpa using this
  have hV' : Tendsto (fun j => (μ j {x | ¬ V j (key j x)}).toReal) atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hV
  have hVm : ∀ j, MeasurableSet {x | ¬ V j (key j x)} := fun j =>
    hkey j (MeasurableSet.of_discrete (s := {k | ¬ V j k}))
  have t3 : Tendsto (fun j => ‖φ‖ * ((∫ e, (P j e.1 + M j e.1) ∂(μ j).map (read j)) +
      4 * C * (μ j {x | ¬ V j (key j x)}).toReal)) atTop (𝓝 0) := by
    simpa using (t2.add (hV'.const_mul (4 * C))).const_mul ‖φ‖
  have hread1 : ∀ j, AEMeasurable (fun x => (read j x).1) (μ j) := fun j => (hr j).fst
  have iG : ∀ j, Integrable (fun x => φ (read j x) * G j (key j x)) (μ j) := fun j =>
    .of_bound ((φ.continuous.measurable.comp_aemeasurable (hr j)).mul
      ((measurable_of_countable (G j)).comp (hkey j)).aemeasurable).aestronglyMeasurable
      (‖φ‖ * C) (.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul (hφ _) (hG j _) (norm_nonneg _) (norm_nonneg _))
  have iP : ∀ j, Integrable (fun x => φ (read j x) * P j (read j x).1) (μ j) := fun j =>
    .of_bound ((φ.continuous.measurable.comp_aemeasurable (hr j)).mul
      ((hPm j).comp_aemeasurable (hread1 j))).aestronglyMeasurable
      (‖φ‖ * C) (.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul (hφ _) (hP j _) (norm_nonneg _) (norm_nonneg _))
  have iD : ∀ j, Integrable (fun x => P j (read j x).1 + M j (read j x).1) (μ j) := fun j =>
    .of_bound (((hPm j).comp_aemeasurable (hread1 j)).add
      ((hMm j).comp_aemeasurable (hread1 j))).aestronglyMeasurable
      (C + C) (.of_forall fun x => (norm_add_le _ _).trans (add_le_add (hP j _) (hM j _)))
  have iB : ∀ j, Integrable ({x | ¬ V j (key j x)}.indicator fun _ => 4 * C) (μ j) := fun j =>
    (integrable_const _).indicator (hVm j)
  have t4 : Tendsto (fun j => ∫ x, φ (read j x) * G j (key j x) ∂μ j -
      ∫ x, φ (read j x) * P j (read j x).1 ∂μ j) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) t3
    rw [← integral_sub (iG j) (iP j),
      integral_map (hr j) (mPM j).aestronglyMeasurable]
    have he : 4 * C * (μ j {x | ¬ V j (key j x)}).toReal =
        ∫ x, {x | ¬ V j (key j x)}.indicator (fun _ => 4 * C) x ∂μ j := by
      rw [integral_indicator_const _ (hVm j), smul_eq_mul, mul_comm]
      rfl
    rw [he, ← integral_add (iD j) (iB j), ← integral_const_mul]
    refine norm_integral_le_of_norm_le (((iD j).add (iB j)).const_mul _) ?_
    filter_upwards [hσ j] with x hx
    rw [← mul_sub, norm_mul]
    refine mul_le_mul (hφ _) ?_ (norm_nonneg _) (norm_nonneg _)
    have a1 := abs_le.1 (hP j (read j x).1)
    have a2 := abs_le.1 (hM j (read j x).1)
    have a3 := abs_le.1 (hG j (key j x))
    by_cases hv : V j (key j x)
    · have b1 : G j (key j x) ≤ P j (read j x).1 := by rw [hx]; exact le_envelope hG hv
      have b2 : -G j (key j x) ≤ M j (read j x).1 := by rw [hx]; exact le_envelope hG' hv
      have b3 : {x | ¬ V j (key j x)}.indicator (fun _ => 4 * C) x = 0 := by simp [hv]
      rw [b3, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · have b3 : {x | ¬ V j (key j x)}.indicator (fun _ => 4 * C) x = 4 * C := by simp [hv]
      rw [b3, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  have t5 := t4.add t1
  rw [zero_add] at t5
  refine t5.congr fun j => ?_
  rw [integral_map (hr j) (mφP j).aestronglyMeasurable]
  ring

/-- The conditional law of the rest: one kernel of the scales, limit along all valid keys,
and the disintegration of the joint limit. -/
theorem disintegrate [Nonempty N] (hμ : ∀ j, IsFiniteMeasure (μ j))
    (hkey : ∀ j, Measurable (key j))
    (hrm : ∀ j, AEMeasurable (fun x => (read j x, rest j x)) (μ j))
    (hJ : S03.WeakLimit (fun j => (μ j).map fun x => (read j x, rest j x)) J)
    (hσ : ∀ j, ∀ᵐ x ∂μ j, (read j x).1 = σ j (key j x))
    (hV : Tendsto (fun j => μ j {x | ¬ V j (key j x)}) atTop (𝓝 0))
    (law : ℕ → A → Measure N) (hlaw : ∀ j k, law j k univ ≤ 1)
    {supp : Set S} (hsupp : ∀ᵐ s ∂J.fst.fst, s ∈ supp)
    (hlim : ∀ s ∈ supp, ∃ q : Measure N, IsProbabilityMeasure q ∧
      ∀ a : ℕ → A, (∀ᶠ j in atTop, V j (a j)) → Tendsto (fun j => σ j (a j)) atTop (𝓝 s) →
        ∀ ψ : N →ᵇ ℝ, Tendsto (fun j => ∫ n, ψ n ∂law j (a j)) atTop (𝓝 (∫ n, ψ n ∂q)))
    (hind : ∀ (φ : (S × U) →ᵇ ℝ) (ψ : N →ᵇ ℝ), Tendsto (fun j =>
      ∫ x, φ (read j x) * (ψ (rest j x) - ∫ n, ψ n ∂law j (key j x)) ∂μ j) atTop (𝓝 0)) :
    ∃ B : Set S, (∀ᵐ s ∂J.fst.fst, s ∈ B) ∧ ∃ Q : Kernel S N, IsMarkovKernel Q ∧
      (∀ s ∈ B, ∀ a : ℕ → A, (∀ᶠ j in atTop, V j (a j)) →
        Tendsto (fun j => σ j (a j)) atTop (𝓝 s) →
        ∀ ψ : N →ᵇ ℝ, Tendsto (fun j => ∫ n, ψ n ∂law j (a j)) atTop (𝓝 (∫ n, ψ n ∂Q s))) ∧
      J = J.fst ⊗ₘ Q.comap Prod.fst measurable_fst := by
  have hJf := hJ.2.1
  have hlf : ∀ j k, IsFiniteMeasure (law j k) := fun j k =>
    ⟨(hlaw j k).trans_lt ENNReal.one_lt_top⟩
  let good : Set S := {s | s ∈ supp ∧ Approached σ V s}
  have hgood : J.fst.fst goodᶜ = 0 := by
    have := hsupp.and (approached_ae hrm hJ hσ hV)
    exact this
  let B : Set S := (toMeasurable J.fst.fst goodᶜ)ᶜ
  have hBm : MeasurableSet B := (measurableSet_toMeasurable _ _).compl
  have hBg : B ⊆ good := by
    intro s hs
    by_contra h
    exact hs (subset_toMeasurable _ _ h)
  have hBa : ∀ᵐ s ∂J.fst.fst, s ∈ B := by
    rw [ae_iff]
    simpa [B] using (measure_toMeasurable (μ := J.fst.fst) goodᶜ).trans hgood
  let q : S → Measure N := fun s =>
    if h : s ∈ B then (hlim s (hBg h).1).choose else Measure.dirac (Classical.arbitrary N)
  have hq1 : ∀ s, IsProbabilityMeasure (q s) := by
    intro s
    by_cases h : s ∈ B
    · simp only [q, h, dite_true]
      exact (hlim s (hBg h).1).choose_spec.1
    · simp only [q, h, dite_false]
      infer_instance
  have hq2 : ∀ s ∈ B, ∀ a : ℕ → A, (∀ᶠ j in atTop, V j (a j)) →
      Tendsto (fun j => σ j (a j)) atTop (𝓝 s) →
      ∀ ψ : N →ᵇ ℝ, Tendsto (fun j => ∫ n, ψ n ∂law j (a j)) atTop (𝓝 (∫ n, ψ n ∂q s)) := by
    intro s h
    simp only [q, h, dite_true]
    exact (hlim s (hBg h).1).choose_spec.2
  have hbd : ∀ (ψ : N →ᵇ ℝ) j k, |∫ n, ψ n ∂law j k| ≤ ‖ψ‖ := by
    intro ψ j k
    refine (norm_integral_le_of_norm_le_const (.of_forall ψ.norm_coe_le_norm)).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (hlaw j k)
  have hqm : Measurable q := by
    refine measurable_of_integrals q hq1 fun ψ => ?_
    refine measurable_of_tendsto_metrizable (f := fun j s => if s ∈ B then
      envelope σ V (fun j k => ∫ n, ψ n ∂law j k) ‖ψ‖ j s else ψ (Classical.arbitrary N))
      (fun j => Measurable.ite hBm (measurable_envelope j) measurable_const)
      (tendsto_pi_nhds.2 fun s => ?_)
    by_cases h : s ∈ B
    · simp only [h, ite_true]
      exact envelope_tendsto (hbd ψ) (hBg h).2 (fun a h1 h2 => hq2 s h a h1 h2 ψ)
        tendsto_const_nhds
    · have e : q s = Measure.dirac (Classical.arbitrary N) := by simp only [q, h, dite_false]
      rw [e, integral_dirac' _ _ ψ.continuous.measurable.stronglyMeasurable]
      simp only [h, ite_false]
      exact tendsto_const_nhds
  let Q : Kernel S N := ⟨q, hqm⟩
  have hQ : IsMarkovKernel Q := ⟨hq1⟩
  refine ⟨B, hBa, Q, hQ, hq2, ?_⟩
  refine Measure.ext_of_integral_mul_boundedContinuousFunction fun φ ψ => ?_
  have hgm : Measurable fun s => ∫ n, ψ n ∂Q s :=
    (ψ.continuous.measurable.stronglyMeasurable.integral_kernel).measurable
  have r1 := key_integral_tendsto hμ hkey hrm hJ hσ hV (norm_nonneg ψ) (hbd ψ) hgm
    (hBa.mono fun s hs a h1 h2 => hq2 s hs a h1 h2 ψ) φ
  have r2 := (hind φ ψ).add r1
  have r3 := hJ.2.2 (BoundedContinuousFunction.ofNormedAddCommGroup
    (fun e : (S × U) × N => φ e.1 * ψ e.2) (by fun_prop) (‖φ‖ * ‖ψ‖) fun e => by
      rw [norm_mul]
      exact mul_le_mul (φ.norm_coe_le_norm _) (ψ.norm_coe_le_norm _) (norm_nonneg _)
        (norm_nonneg _))
  have r4 : ∀ j, ∫ x, φ (read j x) * (ψ (rest j x) - ∫ n, ψ n ∂law j (key j x)) ∂μ j +
      ∫ x, φ (read j x) * ∫ n, ψ n ∂law j (key j x) ∂μ j =
      ∫ e, φ e.1 * ψ e.2 ∂(μ j).map fun x => (read j x, rest j x) := by
    intro j
    have m1 := φ.continuous.measurable.comp_aemeasurable (hrm j).fst
    have m2 := ψ.continuous.measurable.comp_aemeasurable (hrm j).snd
    have m3 : AEMeasurable (fun x => ∫ n, ψ n ∂law j (key j x)) (μ j) :=
      ((measurable_of_countable fun k => ∫ n, ψ n ∂law j k).comp (hkey j)).aemeasurable
    have i1 : Integrable (fun x => φ (read j x) * ψ (rest j x)) (μ j) :=
      .of_bound (m1.mul m2).aestronglyMeasurable (‖φ‖ * ‖ψ‖) (.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul (φ.norm_coe_le_norm _) (ψ.norm_coe_le_norm _) (norm_nonneg _)
          (norm_nonneg _))
    have i2 : Integrable (fun x => φ (read j x) * ∫ n, ψ n ∂law j (key j x)) (μ j) :=
      .of_bound (m1.mul m3).aestronglyMeasurable (‖φ‖ * ‖ψ‖) (.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul (φ.norm_coe_le_norm _) (hbd ψ j _) (norm_nonneg _) (norm_nonneg _))
    rw [integral_map (hrm j) (by fun_prop : Continuous fun e : (S × U) × N =>
      φ e.1 * ψ e.2).measurable.aestronglyMeasurable]
    simp only [mul_sub]
    rw [integral_sub i1 i2, sub_add_cancel]
  have r5 : ∫ e, φ e.1 * ψ e.2 ∂J = ∫ e, φ e * ∫ n, ψ n ∂Q e.1 ∂J.fst := by
    refine tendsto_nhds_unique r3 ?_
    have r6 := r2.congr r4
    simpa using r6
  rw [r5, Measure.integral_compProd]
  · simp only [Kernel.comap_apply, integral_const_mul]
  · exact .of_bound (by fun_prop : Continuous fun e : (S × U) × N =>
      φ e.1 * ψ e.2).measurable.aestronglyMeasurable (‖φ‖ * ‖ψ‖) (.of_forall fun e => by
        rw [norm_mul]
        exact mul_le_mul (φ.norm_coe_le_norm _) (ψ.norm_coe_le_norm _) (norm_nonneg _)
          (norm_nonneg _))
end
#print axioms disintegrate
end CriticalFK.P564
