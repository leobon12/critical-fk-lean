import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalProbability

/-! P539: one family of laws seen in two couplings with the same limit. The laws have densities c n · D(read) on an
event with respect to the first coupling and are conditional laws in the second one. The constants converge, the
limiting density has mass one, and it carries the first reading to the second reading. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P539

variable {Ω Z R : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace R]

theorem bcf_bound {X : Type*} [TopologicalSpace X] (f : X →ᵇ ℝ≥0) : ∃ C : ℝ≥0, ∀ e, f e ≤ C := by
  obtain ⟨C, hC⟩ := f.isBounded_range.bddAbove
  exact ⟨C, fun e => hC (mem_range_self e)⟩

/-- Bounded tests of the readings on the event pass to the limit. -/
theorem test_limit [TopologicalSpace R] {P : Measure Ω} [IsProbabilityMeasure P] {x : ℕ → Ω → Z}
    (hx : ∀ n, Measurable (x n)) {E : Set Z} (hE : MeasurableSet E) {read : ℕ → Z → R}
    (hr : ∀ n, Measurable (read n)) {A : Set Ω} (hA : MeasurableSet A)
    (hxA : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (x n ω ∈ E ↔ ω ∈ A)) {r : Ω → R}
    (hxr : ∀ᵐ ω ∂P, ω ∈ A → Tendsto (fun n => read n (x n ω)) atTop (𝓝 (r ω)))
    {G : R → ℝ≥0∞} (hG : Measurable G) {K : ℝ≥0∞} (hK : K ≠ ∞) (hGK : ∀ v, G v ≤ K)
    (hc : ∀ᵐ ω ∂P, ω ∈ A → ContinuousAt G (r ω)) :
    Tendsto (fun n => ∫⁻ z in E, G (read n z) ∂(P.map (x n))) atTop (𝓝 (∫⁻ ω in A, G (r ω) ∂P)) := by
  have e (n) : ∫⁻ z in E, G (read n z) ∂(P.map (x n)) =
      ∫⁻ ω, (x n ⁻¹' E).indicator (fun ω => G (read n (x n ω))) ω ∂P := by
    rw [setLIntegral_map hE (f := fun z => G (read n z)) (hG.comp (hr n)) (hx n), lintegral_indicator ((hx n) hE)]
  simp_rw [e, ← lintegral_indicator hA]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => K)
    (fun n => (hG.comp ((hr n).comp (hx n))).indicator ((hx n) hE)) (fun n => .of_forall fun ω => ?_) ?_ ?_
  · exact (indicator_le_self _ _ _).trans (hGK _)
  · simpa using hK
  · filter_upwards [hxA, hxr, hc] with ω h1 h2 h3
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h]
      refine ((h3 h).tendsto.comp (h2 h)).congr' ?_
      filter_upwards [h1] with n hn
      rw [indicator_of_mem (show ω ∈ x n ⁻¹' E from hn.2 h)]; rfl
    · rw [indicator_of_notMem h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1] with n hn
      rw [indicator_of_notMem (show ω ∉ x n ⁻¹' E from fun hc => h (hn.1 hc))]

theorem density_limit [TopologicalSpace R] [HasOuterApproxClosed R] [BorelSpace R]
    {P : Measure Ω} [IsProbabilityMeasure P] {x y : ℕ → Ω → Z}
    (hx : ∀ n, Measurable (x n)) (hy : ∀ n, Measurable (y n)) {ν : ℕ → Measure Z}
    (hν : ∀ n, IsProbabilityMeasure (ν n)) {E : Set Z} (hE : MeasurableSet E) {read : ℕ → Z → R}
    (hr : ∀ n, Measurable (read n)) {D : R → ℝ≥0∞} (hD : Measurable D) (hDt : ∀ v, D v ≠ ∞) {c c' : ℕ → ℝ≥0∞}
    (h1 : ∀ n, ν n = c n • ((P.map (x n)).restrict E).withDensity (fun z => D (read n z)))
    (h2 : ∀ n, ν n = c' n • (P.map (y n)).restrict E)
    {A : Set Ω} (hA : MeasurableSet A) (hA0 : P A ≠ 0)
    (hxA : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (x n ω ∈ E ↔ ω ∈ A))
    (hyA : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (y n ω ∈ E ↔ ω ∈ A))
    {r r' : Ω → R} (hrm : Measurable r) (hrm' : Measurable r')
    (hxr : ∀ᵐ ω ∂P, ω ∈ A → Tendsto (fun n => read n (x n ω)) atTop (𝓝 (r ω)))
    (hyr : ∀ᵐ ω ∂P, ω ∈ A → Tendsto (fun n => read n (y n ω)) atTop (𝓝 (r' ω)))
    (hc : ∀ᵐ ω ∂P, ω ∈ A → ContinuousAt D (r ω) ∧ D (r ω) ≠ 0) (hc' : ∀ᵐ ω ∂P, ω ∈ A → ContinuousAt D (r' ω)) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∫⁻ ω in A, C * D (r ω) ∂P = 1 ∧
      Tendsto (fun n => ∫⁻ ω, (A.indicator (fun ω => C * D (r ω)) ω -
        (x n ⁻¹' E).indicator (fun ω => c n * D (read n (x n ω))) ω) ∂P) atTop (𝓝 0) ∧
      ((P.restrict A).withDensity (fun ω => C * D (r ω))).map r = (P A)⁻¹ • (P.restrict A).map r' := by
  have hAt : P A ≠ ∞ := measure_ne_top _ _
  let w : R → ℝ≥0∞ := fun v => (1 + D v)⁻¹
  have hw : Measurable w := (measurable_const.add hD).inv
  have hw1 (v) : w v ≤ 1 := ENNReal.inv_le_one.2 le_self_add
  have hw0 (v) : w v ≠ 0 := ENNReal.inv_ne_zero.2 (by finiteness [hDt v])
  have hDw (v) : D v * w v ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by simp)
  have hwc {v : R} (h : ContinuousAt D v) : ContinuousAt w v := (continuousAt_const.add h).inv
  -- the two readings of one test
  have key (t : R →ᵇ ℝ≥0) :
      Tendsto (fun n => ∫⁻ z, w (read n z) * t (read n z) ∂(ν n)) atTop
        (𝓝 ((P A)⁻¹ * ∫⁻ ω in A, w (r' ω) * t (r' ω) ∂P)) ∧
      Tendsto (fun n => ∫⁻ z in E, (D (read n z) * w (read n z)) * t (read n z) ∂(P.map (x n))) atTop
        (𝓝 (∫⁻ ω in A, (D (r ω) * w (r ω)) * t (r ω) ∂P)) ∧
      ∀ n, ∫⁻ z, w (read n z) * t (read n z) ∂(ν n) =
        c n * ∫⁻ z in E, (D (read n z) * w (read n z)) * t (read n z) ∂(P.map (x n)) := by
    obtain ⟨K, hK⟩ := bcf_bound t
    have ht : Measurable fun v => (t v : ℝ≥0∞) := t.continuous.measurable.coe_nnreal_ennreal
    have htc (v) : ContinuousAt (fun v => (t v : ℝ≥0∞)) v :=
      (ENNReal.continuous_coe.comp t.continuous).continuousAt
    have hm (v) : t v ≠ (∞ : ℝ≥0∞) := ENNReal.coe_ne_top
    refine ⟨?_, ?_, fun n => ?_⟩
    · have hc0 : Tendsto c' atTop (𝓝 (P A)⁻¹) := by
        have h3 := test_limit (G := fun _ => 1) hy hE hr hA hyA hyr measurable_const ENNReal.one_ne_top
          (fun _ => le_rfl) (.of_forall fun _ _ => continuousAt_const)
        simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul] at h3
        refine (tendsto_inv_iff.2 h3).congr fun n => ?_
        have h4 := (hν n).measure_univ
        rw [h2, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul] at h4
        exact (ENNReal.eq_inv_of_mul_eq_one_left h4).symm
      have h3 := test_limit (G := fun v => w v * t v) hy hE hr hA hyA hyr (hw.mul ht)
        (K := K) ENNReal.coe_ne_top
        (fun v => (mul_le_mul' (hw1 v) (ENNReal.coe_le_coe.2 (hK v))).trans (one_mul _).le) (by
          filter_upwards [hc'] with ω h h'
          exact ENNReal.Tendsto.mul (hwc (h h')) (.inr (hm _)) (htc _) (.inr ((hw1 _).trans_lt ENNReal.one_lt_top).ne))
      refine (ENNReal.Tendsto.mul hc0 (.inr ?_) h3 (.inr (ENNReal.inv_ne_top.2 hA0))).congr fun n => ?_
      · refine ne_top_of_le_ne_top (b := K * P A) (by finiteness) ?_
        rw [← setLIntegral_const]
        exact lintegral_mono fun ω => (mul_le_mul' (hw1 _) (ENNReal.coe_le_coe.2 (hK _))).trans (one_mul _).le
      · rw [h2 n, lintegral_smul_measure, smul_eq_mul]
    · refine test_limit (G := fun v => (D v * w v) * t v) hx hE hr hA hxA hxr ((hD.mul hw).mul ht)
        (K := K) ENNReal.coe_ne_top
        (fun v => (mul_le_mul' (hDw v) (ENNReal.coe_le_coe.2 (hK v))).trans (one_mul _).le) ?_
      filter_upwards [hc] with ω h h'
      obtain ⟨h3, h4⟩ := h h'
      refine ENNReal.Tendsto.mul (ENNReal.Tendsto.mul h3 (.inl h4) (hwc h3) (.inr (hDt _)))
        (.inr (hm _)) (htc _) (.inr ((hDw _).trans_lt ENNReal.one_lt_top).ne)
    · rw [h1 n, lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _
        (f := fun z => D (read n z)) (hD.comp (hr n)) (g := fun z => w (read n z) * t (read n z))
        ((hw.comp (hr n)).mul (ht.comp (hr n)))]
      simp only [Pi.mul_apply, mul_assoc]
  -- the constants
  let a : (R →ᵇ ℝ≥0) → ℝ≥0∞ := fun t => ∫⁻ ω in A, (D (r ω) * w (r ω)) * t (r ω) ∂P
  let b : (R →ᵇ ℝ≥0) → ℝ≥0∞ := fun t => (P A)⁻¹ * ∫⁻ ω in A, w (r' ω) * t (r' ω) ∂P
  have hAr {p : Ω → Prop} (h : ∀ᵐ ω ∂P, ω ∈ A → p ω) : ∀ᵐ ω ∂P.restrict A, p ω := (ae_restrict_iff' hA).2 h
  have hpos {f : Ω → ℝ≥0∞} (hf : Measurable f) (h : ∀ᵐ ω ∂P.restrict A, f ω ≠ 0) : ∫⁻ ω in A, f ω ∂P ≠ 0 := by
    intro h0
    have h3 : ∀ᵐ ω ∂P.restrict A, False := by
      filter_upwards [(lintegral_eq_zero_iff hf).1 h0, h] with ω h4 h5 using h5 h4
    rw [ae_iff] at h3
    simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h3
    exact hA0 h3
  have hle {f : Ω → ℝ≥0∞} (h : ∀ ω, f ω ≤ 1) : ∫⁻ ω in A, f ω ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top hAt ((lintegral_mono h).trans ?_)
    simp
  have h11 (v : R) : (((1 : R →ᵇ ℝ≥0) v : ℝ≥0) : ℝ≥0∞) = 1 := rfl
  have ha1 : a 1 ≠ 0 := by
    refine hpos (((hD.mul hw).comp hrm).mul (measurable_const (a := (1 : ℝ≥0∞)))) (hAr ?_)
    filter_upwards [hc] with ω h h'
    simpa [h11] using ⟨(h h').2, hw0 _⟩
  have ha2 : a 1 ≠ ∞ := hle fun ω => by simpa [h11] using hDw (r ω)
  have hb1 : b 1 ≠ 0 := by
    refine mul_ne_zero (ENNReal.inv_ne_zero.2 hAt) (hpos ((hw.comp hrm').mul (measurable_const (a := (1 : ℝ≥0∞)))) (.of_forall fun ω => ?_))
    simpa [h11] using hw0 _
  have hb2 : b 1 ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hA0) (hle fun ω => by simpa [h11] using hw1 (r' ω))
  obtain ⟨C, hC⟩ : ∃ C, C = b 1 / a 1 := ⟨_, rfl⟩
  have hC0 : C ≠ 0 := by rw [hC]; exact ENNReal.div_ne_zero.2 ⟨hb1, ha2⟩
  have hCt : C ≠ ∞ := by rw [hC]; exact ENNReal.div_ne_top hb2 ha1
  have hcn : Tendsto c atTop (𝓝 C) := by
    obtain ⟨k1, k2, k3⟩ := key 1
    rw [hC]
    refine (ENNReal.Tendsto.div k1 (.inl hb1) k2 (.inl ha2)).congr' ?_
    filter_upwards [k2.eventually_ne ha1, k2.eventually_lt_const (lt_top_iff_ne_top.2 ha2)] with n h3 h4
    rw [k3, mul_div_assoc, ENNReal.div_self h3 h4.ne, mul_one]
  have hab (t) : C * a t = b t := by
    obtain ⟨k1, k2, k3⟩ := key t
    refine tendsto_nhds_unique ?_ k1
    simp_rw [k3]
    exact ENNReal.Tendsto.mul hcn (.inl hC0) k2 (.inr hCt)
  have hlaw : ((P.restrict A).withDensity (fun ω => C * D (r ω))).map r = (P A)⁻¹ • (P.restrict A).map r' := by
    have hg : Measurable fun ω => C * D (r ω) := measurable_const.mul (hD.comp hrm)
    have hf2 : IsFiniteMeasure ((P A)⁻¹ • (P.restrict A).map r') :=
      ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hA0)) (measure_lt_top _ _)⟩
    have hf3 : IsFiniteMeasure (((P A)⁻¹ • (P.restrict A).map r').withDensity w) := by
      refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top ((P A)⁻¹ • (P.restrict A).map r') univ) ((lintegral_mono hw1).trans ?_))
      simp
    have e : ((P A)⁻¹ • (P.restrict A).map r').withDensity w =
        (((P.restrict A).withDensity (fun ω => C * D (r ω))).map r).withDensity w := by
      refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun t => ?_
      have ht : Measurable fun v => (t v : ℝ≥0∞) := t.continuous.measurable.coe_nnreal_ennreal
      rw [lintegral_withDensity_eq_lintegral_mul _ hw ht, lintegral_withDensity_eq_lintegral_mul _ hw ht,
        lintegral_smul_measure, lintegral_map (hw.mul ht) hrm', lintegral_map (hw.mul ht) hrm,
        lintegral_withDensity_eq_lintegral_mul _ hg (g := fun ω => (w * fun v => (t v : ℝ≥0∞)) (r ω)) ((hw.mul ht).comp hrm)]
      refine (hab t).symm.trans ?_
      refine (lintegral_const_mul _ (((hD.mul hw).comp hrm).mul (ht.comp hrm))).symm.trans ?_
      refine lintegral_congr fun ω => ?_
      simp only [Pi.mul_apply, Function.comp_apply, mul_assoc]
    have k {m : Measure R} : (m.withDensity w).withDensity (fun v => (w v)⁻¹) = m :=
      withDensity_inv_same hw (.of_forall hw0) (.of_forall fun v => ((hw1 v).trans_lt ENNReal.one_lt_top).ne)
    rw [← k (m := ((P.restrict A).withDensity (fun ω => C * D (r ω))).map r), ← e, k]
  have hone : ∫⁻ ω in A, C * D (r ω) ∂P = 1 := by
    have h3 := congrArg (fun m => m univ) hlaw
    simp only [Measure.map_apply hrm MeasurableSet.univ, Measure.smul_apply, Measure.map_apply hrm' MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ENNReal.inv_mul_cancel hA0 hAt] at h3
    exact h3
  refine ⟨C, hC0, hCt, hone, ?_, hlaw⟩
  have hgm : Measurable (A.indicator fun ω => C * D (r ω)) := (measurable_const.mul (hD.comp hrm)).indicator hA
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := P) (f := fun _ => 0) (A.indicator fun ω => C * D (r ω))
    (F := fun n ω => A.indicator (fun ω => C * D (r ω)) ω -
        (x n ⁻¹' E).indicator (fun ω => c n * D (read n (x n ω))) ω)
    (fun n => hgm.sub ((measurable_const.mul (hD.comp ((hr n).comp (hx n)))).indicator (hx n hE)))
    (fun n => .of_forall fun ω => tsub_le_self) (by rw [lintegral_indicator hA, hone]; exact ENNReal.one_ne_top) ?_
  · simpa using hlim
  · filter_upwards [hxA, hxr, hc] with ω k1 k2 k3
    by_cases h : ω ∈ A
    · rw [← tsub_self (A.indicator (fun ω => C * D (r ω)) ω)]
      refine ENNReal.Tendsto.sub tendsto_const_nhds ?_ (.inl ?_)
      · rw [indicator_of_mem h]
        refine (ENNReal.Tendsto.mul hcn (.inl hC0) ((k3 h).1.tendsto.comp (k2 h)) (.inr hCt)).congr' ?_
        filter_upwards [k1] with n hn
        rw [indicator_of_mem (show ω ∈ x n ⁻¹' E from hn.2 h)]; rfl
      · rw [indicator_of_mem h]; exact ENNReal.mul_ne_top hCt (hDt _)
    · simp [indicator_of_notMem h]

end CriticalFK.P539
