import CriticalFK.P1024MomentLimit

/-! P1167: integrals against a random counting measure pass to a limit in total variation
when the second moments of the counts are bounded. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1167
open Lib.N25_2

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem norm_integral_sub_le_tv (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) {K : ℝ} (h1 : ∀ x, f x ≤ K) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ K * tv μ ν := by
  have hi (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable f ρ :=
    (integrable_const K).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)
  have hl (ρ : Measure X) [IsFiniteMeasure ρ] :
      ∫ x, f x ∂ρ = ∫ t in (0 : ℝ)..K, ρ.real {x | t ≤ f x} := by
    by_cases hK : 0 ≤ K
    · rw [Integrable.integral_eq_integral_Ioc_meas_le (hi ρ) (ae_of_all _ h0) (ae_of_all _ h1),
        intervalIntegral.integral_of_le hK]
    · have hem : IsEmpty X := ⟨fun x => hK ((h0 x).trans (h1 x))⟩
      have hz : ρ = 0 := Measure.eq_zero_of_isEmpty ρ
      simp [hz]
  have hm (ρ : Measure X) [IsFiniteMeasure ρ] :
      IntervalIntegrable (fun t => ρ.real {x | t ≤ f x}) volume 0 K :=
    Antitone.intervalIntegrable fun s t hst =>
      measureReal_mono (fun x (hx : t ≤ f x) => hst.trans hx)
  by_cases hK : 0 ≤ K
  · rw [hl μ, hl ν, ← intervalIntegral.integral_sub (hm μ) (hm ν)]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := K)
      (C := tv μ ν) (f := fun t => μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x})
      (fun t _ => le_tv (measurableSet_le measurable_const hf))
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hK, mul_comm] using hb
  · have hem : IsEmpty X := ⟨fun x => hK ((h0 x).trans (h1 x))⟩
    have h2 : μ = 0 := Measure.eq_zero_of_isEmpty μ
    have h3 : ν = 0 := Measure.eq_zero_of_isEmpty ν
    subst h2 h3
    have : tv (0 : Measure X) 0 = 0 := le_antisymm (tv_le fun A _ => by simp) tv_nonneg
    simp [this]

theorem tendsto_integral_real (μ : ℕ → Measure X) (ν : Measure X)
    [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (hlim : Tendsto (fun n => tv (μ n) ν) atTop (𝓝 0))
    {f : X → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have key : ∀ {g : X → ℝ}, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ K) →
      Tendsto (fun n => ∫ x, g x ∂μ n) atTop (𝓝 (∫ x, g x ∂ν)) := fun hg h0 h1 => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => norm_integral_sub_le_tv (μ n) ν hg h0 h1) ?_
    simpa using hlim.const_mul K
  have hp := key (g := fun x => max (f x) 0) (hf.max measurable_const) (fun _ => le_max_right _ _)
    (fun x => max_le ((le_abs_self _).trans (hK x)) ((abs_nonneg _).trans (hK x)))
  have hq := key (g := fun x => max (-f x) 0) (hf.neg.max measurable_const)
    (fun _ => le_max_right _ _)
    (fun x => max_le ((neg_le_abs _).trans (hK x)) ((abs_nonneg _).trans (hK x)))
  have hs (ρ : Measure X) [IsFiniteMeasure ρ] :
      ∫ x, f x ∂ρ = (∫ x, max (f x) 0 ∂ρ) - ∫ x, max (-f x) 0 ∂ρ := by
    have hb : ∀ {g : X → ℝ}, Measurable g → (∀ x, |g x| ≤ K) → Integrable g ρ := fun hg h =>
      (integrable_const K).mono' hg.aestronglyMeasurable (ae_of_all _ h)
    rw [← integral_sub]
    · congr 1
      funext x
      rcases le_total 0 (f x) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · refine hb (hf.max measurable_const) fun x => ?_
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (hK x)) ((abs_nonneg _).trans (hK x))
    · refine hb (hf.neg.max measurable_const) fun x => ?_
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((neg_le_abs _).trans (hK x)) ((abs_nonneg _).trans (hK x))
  rw [hs ν]
  exact (hp.sub hq).congr fun n => (hs (μ n)).symm

theorem tendsto_integral_complex (μ : ℕ → Measure X) (ν : Measure X)
    [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (hlim : Tendsto (fun n => tv (μ n) ν) atTop (𝓝 0))
    {f : X → ℂ} (hf : Measurable f) {K : ℝ} (hK : ∀ x, ‖f x‖ ≤ K) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have hi (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable f ρ :=
    (integrable_const K).mono' hf.aestronglyMeasurable (ae_of_all _ hK)
  have h1 := tendsto_integral_real μ ν hlim (Complex.measurable_re.comp hf)
    (fun x => (Complex.abs_re_le_norm _).trans (hK x))
  have h2 := tendsto_integral_real μ ν hlim (Complex.measurable_im.comp hf)
    (fun x => (Complex.abs_im_le_norm _).trans (hK x))
  have hs (ρ : Measure X) [IsFiniteMeasure ρ] : ∫ x, f x ∂ρ =
      ((∫ x, (f x).re ∂ρ : ℝ) : ℂ) + ((∫ x, (f x).im ∂ρ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simpa using (integral_re (hi ρ)).symm
    · simpa using (integral_im (hi ρ)).symm
  rw [hs ν]
  refine Tendsto.congr (fun n => (hs (μ n)).symm) ?_
  exact ((Complex.continuous_ofReal.tendsto _).comp h1).add
    (((Complex.continuous_ofReal.tendsto _).comp h2).mul_const _)

/-- The counting measure in a window, removed when its mass exceeds `m`. -/
def cutCount {B : Set Y} (hB : MeasurableSet B) (m : ℕ) : Kernel (Measure Y) Y where
  toFun θ := if θ B ≤ m then θ.restrict B else 0
  measurable' := by
    refine Measurable.ite (measurableSet_le (Measure.measurable_coe hB) measurable_const) ?_
      measurable_const
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    simp only [Measure.restrict_apply hE]
    exact Measure.measurable_coe (hE.inter hB)

instance {B : Set Y} (hB : MeasurableSet B) (m : ℕ) : IsFiniteKernel (cutCount hB m) := by
  refine ⟨m, ENNReal.natCast_lt_top m, fun θ => ?_⟩
  show (if θ B ≤ m then θ.restrict B else 0) univ ≤ m
  split_ifs with h
  · rwa [Measure.restrict_apply_univ]
  · simp

/-- The part of the count of `A` which is seen while there are at most `m` points. -/
def cutMass {B : Set Y} (hB : MeasurableSet B) (m : ℕ) (A : Set (X × Y))
    (x : X × Measure Y) : ℝ≥0∞ := cutCount hB m x.2 (Prod.mk x.1 ⁻¹' A)

theorem measurable_cutMass {B : Set Y} (hB : MeasurableSet B) (m : ℕ) {A : Set (X × Y)}
    (hA : MeasurableSet A) : Measurable (cutMass hB m A) := by
  have h : MeasurableSet {p : (X × Measure Y) × Y | (p.1.1, p.2) ∈ A} :=
    (measurable_fst.fst.prodMk measurable_snd) hA
  exact Kernel.measurable_kernel_prodMk_left
    (κ := (cutCount hB m).comap (Prod.snd : X × Measure Y → Measure Y) measurable_snd) h

omit [MeasurableSpace X] in
theorem cutMass_le {B : Set Y} (hB : MeasurableSet B) (m : ℕ) (A : Set (X × Y))
    (x : X × Measure Y) : cutMass hB m A x ≤ m := by
  show (if x.2 B ≤ m then x.2.restrict B else 0) _ ≤ (m : ℝ≥0∞)
  split_ifs with h
  · exact (measure_mono (subset_univ _)).trans (by rwa [Measure.restrict_apply_univ])
  · simp

theorem cutMass_le_count {B : Set Y} (hB : MeasurableSet B) (m : ℕ) {A : Set (X × Y)}
    (hA : MeasurableSet A) (x : X × Measure Y) :
    cutMass hB m A x ≤ x.2 {y | y ∈ B ∧ (x.1, y) ∈ A} := by
  show (if x.2 B ≤ m then x.2.restrict B else 0) _ ≤ _
  split_ifs with h
  · rw [Measure.restrict_apply (measurable_prodMk_left hA)]
    exact measure_mono fun y hy => ⟨hy.2, hy.1⟩
  · simp

theorem count_le_cutMass {B : Set Y} (hB : MeasurableSet B) {m : ℕ} (hm : 0 < m)
    {A : Set (X × Y)} (hA : MeasurableSet A) (x : X × Measure Y) :
    x.2 {y | y ∈ B ∧ (x.1, y) ∈ A} ≤ cutMass hB m A x + (m : ℝ≥0∞)⁻¹ * (x.2 B) ^ 2 := by
  by_cases h : x.2 B ≤ m
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    show _ ≤ (if x.2 B ≤ m then x.2.restrict B else 0) _
    rw [ite_eq_left h, Measure.restrict_apply (measurable_prodMk_left hA)]
    exact measure_mono fun y hy => ⟨hy.2, hy.1⟩
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (measure_mono (fun y hy => hy.1) : _ ≤ x.2 B).trans ?_
    have h0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
    calc x.2 B = (m : ℝ≥0∞)⁻¹ * (m * x.2 B) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top m), one_mul]
      _ ≤ (m : ℝ≥0∞)⁻¹ * (x.2 B) ^ 2 := by
          rw [pow_two]
          gcongr
          exact (not_le.1 h).le

/-- The Palm measure of `μ` in the window `B`: the sample, and one counted point. -/
def IsPalm (B : Set Y) (μ : Measure (X × Measure Y)) (P : Measure (X × Y)) : Prop :=
  ∀ A, MeasurableSet A → P A = ∫⁻ x, x.2 {y | y ∈ B ∧ (x.1, y) ∈ A} ∂μ

theorem palm_bounds {B : Set Y} (hB : MeasurableSet B) {μ : Measure (X × Measure Y)}
    [IsFiniteMeasure μ] {P : Measure (X × Y)} [IsFiniteMeasure P] (hP : IsPalm B μ P)
    {C : ℝ≥0∞} (hC : C < ∞) (hμ : (∫⁻ x, (x.2 B) ^ 2 ∂μ) ≤ C) {m : ℕ} (hm : 0 < m)
    {A : Set (X × Y)} (hA : MeasurableSet A) :
    (∫ x, (cutMass hB m A x).toReal ∂μ) ≤ P.real A ∧
      P.real A ≤ (∫ x, (cutMass hB m A x).toReal ∂μ) + (m : ℝ)⁻¹ * C.toReal := by
  have hmm := measurable_cutMass hB m hA
  have hfin : (∫⁻ x, cutMass hB m A x ∂μ) ≠ ∞ := by
    refine ((lintegral_mono (cutMass_le hB m A)).trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) (measure_lt_top _ _)
  rw [integral_toReal hmm.aemeasurable
    (ae_of_all _ fun x => (cutMass_le hB m A x).trans_lt (ENNReal.natCast_lt_top m))]
  have h0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  have hmi : (m : ℝ≥0∞)⁻¹ * C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h0) hC.ne
  constructor
  · refine ENNReal.toReal_mono (measure_ne_top P A) ?_
    rw [hP A hA]
    exact lintegral_mono (cutMass_le_count hB m hA)
  · have h1 : P A ≤ (∫⁻ x, cutMass hB m A x ∂μ) + (m : ℝ≥0∞)⁻¹ * C := by
      rw [hP A hA]
      refine (lintegral_mono (count_le_cutMass hB hm hA)).trans ?_
      rw [lintegral_add_left hmm, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0)]
      gcongr
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, hmi⟩) h1
    rwa [ENNReal.toReal_add hfin hmi, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast] at h2

/-- Total variation convergence passes to the Palm measures in a window of bounded second
moment. -/
theorem tendsto_palm {B : Set Y} (hB : MeasurableSet B) (μ : ℕ → Measure (X × Measure Y))
    (ν : Measure (X × Measure Y)) [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (hlim : Tendsto (fun n => tv (μ n) ν) atTop (𝓝 0))
    (P : ℕ → Measure (X × Y)) (Q : Measure (X × Y))
    [∀ n, IsFiniteMeasure (P n)] [IsFiniteMeasure Q]
    (hP : ∀ᶠ n in atTop, IsPalm B (μ n) (P n)) (hQ : IsPalm B ν Q)
    {C : ℝ≥0∞} (hC : C < ∞) (hμ : ∀ᶠ n in atTop, (∫⁻ x, (x.2 B) ^ 2 ∂μ n) ≤ C)
    (hν : (∫⁻ x, (x.2 B) ^ 2 ∂ν) ≤ C) :
    Tendsto (fun n => tv (P n) Q) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (C.toReal / (ε / 4))
  have hm0 : (0 : ℝ) < m := (div_nonneg ENNReal.toReal_nonneg (by positivity)).trans_lt hm
  have hm' : 0 < m := by exact_mod_cast hm0
  have hCm : (m : ℝ)⁻¹ * C.toReal < ε / 4 := by
    rw [div_lt_iff₀ (by positivity)] at hm
    rw [inv_mul_lt_iff₀ hm0]
    linarith
  have hl := (hlim.const_mul (m : ℝ)).eventually_lt_const
    (show (m : ℝ) * 0 < ε / 4 by simpa using by positivity)
  filter_upwards [hP, hμ, hl] with n h1 h2 h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tv_nonneg]
  refine (tv_le (c := ε / 2) fun A hA => ?_).trans_lt (by linarith)
  have b1 := palm_bounds hB h1 hC h2 hm' hA
  have b2 := palm_bounds hB hQ hC hν hm' hA
  have b3 := norm_integral_sub_le_tv (μ n) ν
    (measurable_cutMass hB m hA).ennreal_toReal (fun _ => ENNReal.toReal_nonneg)
    (K := m) (fun x => ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg m)
      (by rw [ENNReal.ofReal_natCast]; exact cutMass_le hB m A x))
  rw [abs_le] at b3
  show |(P n).real A - Q.real A| ≤ ε / 2
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

end CriticalFK.P1167
