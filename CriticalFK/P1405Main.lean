import CriticalFK.P1405Cancel
import CriticalFK.P1405Loss
import CriticalFK.P1298Lower
import CriticalFK.P1298Disint
import CriticalFK.P1299Plan

/-! `P1299.Gap4` from tightness of the block parameters. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1405
open I01 P1298 P1299

/-- Compact containment of all block parameters along the scales P. -/
def ParamsTight (c : FiniteChartCode) (P : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Set (Fin c.blocks → BlockParameter), IsCompact S ∧
    ∀ᶠ j in atTop, (Measure.pi fun b => referenceBlockLaw c b (P j))
      {a | paramsOf c (P j) a ∉ S} ≤ ENNReal.ofReal ε

theorem timeCut_one {m : ℕ} {t : ℝ} (h1 : 2 / ((m : ℝ) + 1) ≤ t) (h2 : t ≤ (m : ℝ) + 1) :
    timeCut m t = 1 := by
  have hm : 0 < (m : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hm] at h1
  have h3 : t / ((m : ℝ) + 1) ≤ 1 := (div_le_one hm).2 h2
  rw [timeCut, min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right zero_le_one,
    one_mul]

theorem atomic_lintegral {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (w : A → ℝ≥0∞) (f : A → ℝ≥0∞) : ∫⁻ a, f a ∂S13.atomicLaw w = ∑' a, w a * f a := by
  rw [S13.atomicLaw, lintegral_sum_measure]
  exact tsum_congr fun a => by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem loss_bound (c : FiniteChartCode) (m : ℕ) (P : ℝ) (hP : 1 < P) (a : BlockAtoms c) :
    completionScale c P * ∫⁻ n, ENNReal.ofReal (1 - recordCut c m (nuisanceRecord c P n))
        ∂S13.atomicLaw (nuisanceMass c P a) ≤
      ∑ i : P1431.FreeSweep c, eventTotal c P a i.1 (touched m (F05.peelingTime P)) := by
  have hT := peelingTime_pos hP
  simp only [eventTotal]
  rw [← Finset.mul_sum, atomic_lintegral, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine mul_le_mul_right (ENNReal.tsum_le_tsum fun n => ?_) _
  by_cases h : ∃ i : P1431.FreeSweep c, touched m (F05.peelingTime P) (n.2.2 i.1).length
  · obtain ⟨i, hi⟩ := h
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : P1431.FreeSweep c =>
      if touched m (F05.peelingTime P) (n.2.2 i.1).length then nuisanceMass c P a n else 0)
      (fun _ _ => zero_le) (Finset.mem_univ i))
    rw [ite_eq_left hi]
    refine mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.2 ?_)
    linarith [(recordCut_mem c m (nuisanceRecord c P n)).1]
  · have h1 : recordCut c m (nuisanceRecord c P n) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hi : c.sweepRetained i.val
      · rw [ite_eq_left hi]
      · rw [ite_eq_right hi]
        have h2 : ¬ touched m (F05.peelingTime P) (n.2.2 i).length := fun h3 => h ⟨⟨i, hi⟩, h3⟩
        simp only [touched, not_or, not_lt] at h2
        exact timeCut_one ((le_div_iff₀ hT).2 h2.1) ((div_le_iff₀ hT).2 h2.2)
    rw [h1, sub_self, ENNReal.ofReal_zero, mul_zero]
    exact zero_le

/-- Conditional means of a bounded test: the localized part and the loss. -/
theorem mean_split (c : FiniteChartCode) (hc : c.Separable) (m : ℕ) (P : ℝ) (hP : 1 < P)
    (a : BlockAtoms c) (ha : a ∈ supported c) (G : Macro →ᵇ ℝ) (κ ε : ℝ) (hκ : 0 < κ)
    (hε : 0 ≤ ε) (h1 : ENNReal.ofReal κ ≤ completionScale c P * ∑' n, nuisanceMass c P a n)
    (h2 : ∀ i : P1431.FreeSweep c,
      eventTotal c P a i.1 (touched m (F05.peelingTime P)) ≤ ENNReal.ofReal ε) :
    |kernelMean c P a G| ≤ κ⁻¹ *
      (|∫ n, G (joinMacro c (paramsOf c P a) n) ∂scaledNuisance c m P a| +
        ‖G‖ * (Fintype.card (P1431.FreeSweep c) * ε)) := by
  obtain ⟨t0, t1, he⟩ := nuisance_total c hc P hP a ha
  set μ := S13.atomicLaw (nuisanceMass c P a) with hμ
  have hfin : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 t1⟩
  set s := (completionScale c P).toReal with hs
  have hst : completionScale c P ≠ ∞ := ENNReal.ofReal_ne_top
  have hs0 : 0 < s := ENNReal.toReal_pos (completionScale_ne_zero c hP) hst
  set T := (μ univ).toReal with hT
  have hT0 : 0 < T := ENNReal.toReal_pos t0 t1
  let r : NuisanceStage c → ℝ := fun n => G (macroOf c P (a, n))
  let q : NuisanceStage c → ℝ := fun n => recordCut c m (nuisanceRecord c P n)
  have hr : ∀ n, |r n| ≤ ‖G‖ := fun n => G.norm_coe_le_norm _
  have hq : ∀ n, 0 ≤ q n ∧ q n ≤ 1 := fun n => recordCut_mem c m _
  have hm : ∀ f : NuisanceStage c → ℝ, Measurable f := fun f => measurable_of_countable f
  have e1 : kernelMean c P a G = T⁻¹ * ∫ n, r n ∂μ := by
    unfold kernelMean
    rw [he, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  have e2 : ∫ n, G (joinMacro c (paramsOf c P a) n) ∂scaledNuisance c m P a =
      s * ∫ n, q n * r n ∂μ := by
    rw [scaled_integral c m P a (fun n => G (joinMacro c (paramsOf c P a) n))
      ((G.continuous.comp ((joinMacro_continuous c).comp
        (Continuous.prodMk_right (paramsOf c P a)))).measurable)]
    simp only [← join_macro c hc]; rfl
  have i1 : Integrable (fun n => q n * r n) μ := bdd_integrable _ (hm _) ‖G‖ fun n => by
    rw [abs_mul, abs_of_nonneg (hq n).1]
    exact (mul_le_mul (hq n).2 (hr n) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have i2 : Integrable (fun n => (1 - q n) * r n) μ := bdd_integrable _ (hm _) ‖G‖ fun n => by
    rw [abs_mul, abs_of_nonneg (by linarith [(hq n).2])]
    exact (mul_le_mul (by linarith [(hq n).1]) (hr n) (abs_nonneg _) zero_le_one).trans
      (one_mul _).le
  have e3 : ∫ n, r n ∂μ = ∫ n, q n * r n ∂μ + ∫ n, (1 - q n) * r n ∂μ := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (ae_of_all _ fun n => by ring)
  have e4 : s * ∫ n, (1 - q n) ∂μ ≤ Fintype.card (P1431.FreeSweep c) * ε := by
    have h3 := (loss_bound c m P hP a).trans (Finset.sum_le_sum fun i _ => h2 i)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)] at h3
    have h4 := ENNReal.toReal_le_of_le_ofReal (by positivity) h3
    rwa [ENNReal.toReal_mul, ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun n => by simpa using (hq n).2) (hm _).aestronglyMeasurable] at h4
  have e5 : |s * ∫ n, (1 - q n) * r n ∂μ| ≤ ‖G‖ * (Fintype.card (P1431.FreeSweep c) * ε) := by
    rw [abs_mul, abs_of_pos hs0]
    have h3 : |∫ n, (1 - q n) * r n ∂μ| ≤ ‖G‖ * ∫ n, (1 - q n) ∂μ := by
      rw [← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans (integral_mono i2.abs
        ((bdd_integrable _ (hm _) 1 fun n => by
          rw [abs_of_nonneg (by linarith [(hq n).2])]; linarith [(hq n).1]).const_mul _)
        fun n => ?_)
      simp only
      rw [abs_mul, abs_of_nonneg (by linarith [(hq n).2]), mul_comm]
      exact mul_le_mul_of_nonneg_right (hr n) (by linarith [(hq n).2])
    calc _ ≤ s * (‖G‖ * ∫ n, (1 - q n) ∂μ) := mul_le_mul_of_nonneg_left h3 hs0.le
      _ = ‖G‖ * (s * ∫ n, (1 - q n) ∂μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e4 (norm_nonneg _)
  have e6 : κ ≤ s * T := by
    have hu : μ univ = ∑' n, nuisanceMass c P a n := P309.atomicLaw_univ _
    rw [← hu] at h1
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hst t1) h1
    rwa [ENNReal.toReal_ofReal hκ.le, ENNReal.toReal_mul] at this
  have e7 : kernelMean c P a G = (s * T)⁻¹ *
      (s * ∫ n, q n * r n ∂μ + s * ∫ n, (1 - q n) * r n ∂μ) := by
    rw [e1, e3]; field_simp
  rw [e7, abs_mul, abs_of_pos (by positivity : 0 < (s * T)⁻¹), e2]
  exact mul_le_mul (inv_anti₀ hκ e6) ((abs_add_le _ _).trans (add_le_add le_rfl e5))
    (abs_nonneg _) (by positivity)

/-- The cancellation is uniform over blocks with parameters in a compact set. -/
theorem uniform_cancel (c : FiniteChartCode) (hc : c.Separable) (h : Nuis c → ℝ)
    (q : (ChartScales × (Nuis c → ℝ)) →ᵇ ℝ) (K : ℝ)
    (hq : ∀ p : ChartScales × (Nuis c → ℝ), (∃ i, K < |p.2 i|) → q p = 0) (m : ℕ)
    (P : ℕ → ℝ) (hP : Tendsto P atTop atTop) (S : Set (Fin c.blocks → BlockParameter))
    (hS : IsCompact S) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ∀ a ∈ supported c, paramsOf c (P j) a ∈ S →
      discrepancySize c (P j) a ≤ η →
      |∫ n, diffTest h q K hq (pairOf c (joinMacro c (paramsOf c (P j) a) n))
        ∂scaledNuisance c m (P j) a| ≤ ε := by
  by_contra hn
  push Not at hn
  have hp : ∀ n : ℕ, ∃ j, (n : ℝ) ≤ P j ∧ 1 < P j ∧ ∃ a ∈ supported c, paramsOf c (P j) a ∈ S ∧
      discrepancySize c (P j) a ≤ 1 / ((n : ℝ) + 1) ∧
      ε < |∫ n, diffTest h q K hq (pairOf c (joinMacro c (paramsOf c (P j) a) n))
        ∂scaledNuisance c m (P j) a| := by
    intro n
    have h1 := (hn (1 / ((n : ℝ) + 1)) (by positivity)).and_eventually
      ((hP.eventually_ge_atTop (n : ℝ)).and (hP.eventually_gt_atTop 1))
    obtain ⟨j, ⟨a, h2, h3, h4, h5⟩, h6, h7⟩ := h1.exists
    exact ⟨j, h6, h7, a, h2, h3, h4, h5⟩
  choose j hj1 hj2 a ha haS had hae using hp
  have hPt : Tendsto (fun n => P (j n)) atTop atTop :=
    tendsto_atTop_mono hj1 tendsto_natCast_atTop_atTop
  obtain ⟨x, -, φ, hφ, hx⟩ := hS.tendsto_subseq haS
  have hsmall := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim := cancel c hc h q K hq m (fun k => P (j (φ k))) (fun k => a (φ k)) x
    (fun k => hj2 _) (hPt.comp hφ.tendsto_atTop) (fun k => ha _)
    (squeeze_zero (fun k => discrepancySize_nonneg c _ _) (fun k => had (φ k))
      (hsmall.comp hφ.tendsto_atTop)) hx
  have h1 := hlim.abs
  rw [abs_zero] at h1
  obtain ⟨k, hk⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  exact absurd hk (not_lt.2 (hae (φ k)).le)

theorem integral_split {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (μ : Measure A) [IsProbabilityMeasure μ] (f : A → ℝ) (B t r : ℝ) (hB : ∀ a, |f a| ≤ B)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (S : Set A) (hS : μ S ≤ ENNReal.ofReal r)
    (hf : ∀ a ∉ S, |f a| ≤ t) : |∫ a, f a ∂μ| ≤ t + B * r := by
  have hB0 : 0 ≤ B := by
    have : Nonempty A := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hB (Classical.arbitrary A))
  have hSm : MeasurableSet S := (to_countable _).measurableSet
  have hi : Integrable (fun a => t + S.indicator (fun _ => B) a) μ :=
    (integrable_const t).add ((integrable_const B).indicator hSm)
  refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) hi (ae_of_all _ fun a => ?_)).trans ?_)
  · by_cases ha : a ∈ S
    · simp only [indicator_of_mem ha]; linarith [hB a]
    · simp only [indicator_of_notMem ha, add_zero]; exact hf a ha
  · rw [integral_add (integrable_const t) ((integrable_const B).indicator hSm),
      integral_const, probReal_univ, one_smul, integral_indicator_const _ hSm, smul_eq_mul, mul_comm]
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal hr hS

/-- Disintegration of one test over the blocks. -/
theorem key_integral (c : FiniteChartCode) (P : ℝ) (H : BlockAtoms c → ℝ)
    (hH : ∀ a, 0 ≤ H a ∧ H a ≤ 1) (G : Macro →ᵇ ℝ) :
    ∫ k, H k.1 * G (macroOf c P k) ∂completedReferenceLaw c P =
      ∫ a, H a * kernelMean c P a G ∂Measure.pi fun b => referenceBlockLaw c b P := by
  have := fun b => blockLaw_probability c b P
  have := P562.nuisanceKernel_markov c P
  have : IsProbabilityMeasure (completedReferenceLaw c P) := by
    change IsProbabilityMeasure (_ ⊗ₘ _); infer_instance
  rw [completedReferenceLaw, Measure.integral_compProd (bdd_integrable _
    (measurable_of_countable _) ‖G‖ fun k => by
      rw [abs_mul, abs_of_nonneg (hH _).1]
      exact (mul_le_mul (hH _).2 (G.norm_coe_le_norm _) (abs_nonneg _) zero_le_one).trans
        (one_mul _).le)]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only
  rw [S13.kernelOrZero_apply _ (measurable_of_countable _), integral_const_mul]
  rfl

theorem Gap4_of_tight (ht : ∀ c : FiniteChartCode, c.Separable → ∀ P : ℕ → ℝ,
    Tendsto P atTop atTop → ParamsTight c P) : P1299.Gap4 := by
  intro c hc P _ hP H hH h q K hq
  let D := diffTest h q K hq
  let G : Macro →ᵇ ℝ := D.compContinuous ⟨pairOf c, pairOf_continuous c⟩
  have hprob := fun j => P1297.completedReference_probability c (P j)
  have hblk := fun P b => blockLaw_probability c b P
  -- one test
  have e1 : ∀ j, ∫ k, H j k.1 * q (keyPair c (P j) k) ∂completedReferenceLaw c (P j) -
      ∫ k, H j k.1 * (q ((keyPair c (P j) k).1, (keyPair c (P j) k).2 + h) *
        stdRatio h (keyPair c (P j) k).2) ∂completedReferenceLaw c (P j) =
      ∫ a, H j a * kernelMean c (P j) a G ∂Measure.pi fun b => referenceBlockLaw c b (P j) := by
    intro j
    obtain ⟨B, -, hB⟩ := tilted_bound h q K hq
    rw [← key_integral c (P j) (H j) (hH j) G, ← integral_sub]
    · refine integral_congr_ae (ae_of_all _ fun k => ?_)
      change _ = H j k.1 * (q (keyPair c (P j) k) -
        q ((keyPair c (P j) k).1, (keyPair c (P j) k).2 + h) * stdRatio h (keyPair c (P j) k).2)
      simp only; ring
    · refine bdd_integrable _ (measurable_of_countable _) ‖q‖ fun k => ?_
      rw [abs_mul, abs_of_nonneg (hH _ _).1]
      exact (mul_le_mul (hH _ _).2 (q.norm_coe_le_norm _) (abs_nonneg _) zero_le_one).trans
        (one_mul _).le
    · refine bdd_integrable _ (measurable_of_countable _) B fun k => ?_
      rw [abs_mul, abs_of_nonneg (hH _ _).1]
      exact (mul_le_mul (hH _ _).2 (hB _) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  refine Tendsto.congr (fun j => (e1 j).symm) ?_
  rw [Metric.tendsto_atTop']
  -- constants
  set N : ℝ := ((Fintype.card (P1431.FreeSweep c) : ℕ) : ℝ)
  have hN : 0 ≤ N := by positivity
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |∫ a, H j a * kernelMean c (P j) a G ∂Measure.pi fun b => referenceBlockLaw c b (P j)| ≤
        ε * (1 + ‖G‖ * N) + ‖G‖ * (ε * (2 + N)) := by
    intro ε hε
    obtain ⟨S, hS, hSt⟩ := ht c hc P hP ε hε
    obtain ⟨B, hB⟩ : ∃ B, ∀ x ∈ S, ∀ b i, |rowsFrom c x b i| ≤ B := by
      have h1 : ∀ b i, ∃ B, ∀ x ∈ S, |rowsFrom c x b i| ≤ B := fun b i => by
        obtain ⟨B, hB⟩ := (hS.image (((continuous_apply i).comp ((continuous_apply b).comp
          (rowsFrom_continuous c))).abs)).bddAbove
        exact ⟨B, fun x hx => hB ⟨x, hx, rfl⟩⟩
      choose B hB using h1
      refine ⟨∑ b, ∑ i, |B b i|, fun x hx b i => (hB b i x hx).trans ((le_abs_self _).trans ?_)⟩
      exact (Finset.single_le_sum (f := fun i => |B b i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun b => ∑ i, |B b i|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b))
    obtain ⟨κ, P₀, hκ, hlow⟩ := lower_mass c (nuisance_limit' c hc) B
    let ε₁ := min ε (ε * κ)
    have hε₁ : 0 < ε₁ := lt_min hε (by positivity)
    choose M P₁ hM using fun i : P1431.FreeSweep c => loss_small c hc i.1 i.2 ε₁ hε₁
    let m := ∑ i, M i
    have hm : ∀ i, M i ≤ m := fun i =>
      Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    obtain ⟨η, hη, hu⟩ := uniform_cancel c hc h q K hq m P hP S hS (ε * κ) (by positivity)
    have hη' : 0 < min η κ := lt_min hη hκ
    have hd := (ENNReal.tendsto_nhds_zero.1 ((discrepancy_vanishes c _ hη').comp hP))
      (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    have hP1 : ∀ᶠ j in atTop, ∀ i, P₁ i ≤ P j :=
      eventually_all.2 fun i => hP.eventually_ge_atTop (P₁ i)
    filter_upwards [hSt, hu, hd, hP1, hP.eventually_gt_atTop 1, hP.eventually_ge_atTop P₀]
      with j h1 h2 h3 h4 h5 h6
    set μ := Measure.pi fun b => referenceBlockLaw c b (P j)
    let W : P1431.FreeSweep c → Set (BlockAtoms c) := fun i =>
      {a | ENNReal.ofReal ε₁ ≤ eventTotal c (P j) a i.1 (touched m (F05.peelingTime (P j)))}
    let V : Set (BlockAtoms c) := (supported c)ᶜ ∪ ({a | paramsOf c (P j) a ∉ S} ∪
      ({a | min η κ ≤ discrepancySize c (P j) a} ∪ ⋃ i, W i))
    have hV : μ V ≤ ENNReal.ofReal (ε * (2 + N)) := by
      have w1 : μ (⋃ i, W i) ≤ ENNReal.ofReal (N * ε) := by
        refine (measure_iUnion_le _).trans ?_
        rw [tsum_fintype]
        refine (Finset.sum_le_sum fun i _ => (hM i m (hm i) (P j) (h4 i) h5).trans
          (ENNReal.ofReal_le_ofReal (min_le_left _ _))).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hN,
          ENNReal.ofReal_natCast]
      have w0 : μ (supported c)ᶜ = 0 := blocks_supported c hc (P j) h5
      calc μ V ≤ 0 + (ENNReal.ofReal ε + (ENNReal.ofReal ε + ENNReal.ofReal (N * ε))) := by
            refine (measure_union_le _ _).trans (add_le_add w0.le ?_)
            refine (measure_union_le _ _).trans (add_le_add h1 ?_)
            exact (measure_union_le _ _).trans (add_le_add h3 w1)
        _ = _ := by
            rw [zero_add, ← ENNReal.ofReal_add hε.le (by positivity),
              ← ENNReal.ofReal_add hε.le (by positivity)]
            congr 1; ring
    refine integral_split μ _ ‖G‖ (ε * (1 + ‖G‖ * N)) _ (fun a => ?_) (by positivity)
      (by positivity) V hV fun a ha => ?_
    · rw [abs_mul, abs_of_nonneg (hH _ _).1]
      exact (mul_le_mul (hH _ _).2 (kernelMean_le c _ _ _ _ fun s => G.norm_coe_le_norm s)
        (abs_nonneg _) zero_le_one).trans (one_mul _).le
    · simp only [V, mem_union, mem_compl_iff, mem_ofPred_eq, mem_iUnion, not_or, not_not,
        not_exists, not_le, W] at ha
      obtain ⟨a1, a2, a3, a4⟩ := ha
      rw [abs_mul, abs_of_nonneg (hH _ _).1]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hH _ _).2).trans ?_
      have b1 := hlow (P j) h6 h5 a a1 (fun b i => by
        rw [← rowsFrom_params]; exact hB _ a2 b i) (a3.le.trans (min_le_right _ _))
      have b2 := mean_split c hc m (P j) h5 a a1 G κ (ε * κ) hκ (by positivity) b1 fun i =>
        (a4 i).le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
      refine b2.trans ?_
      have b3 := h2 a a1 a2 (a3.le.trans (min_le_left _ _))
      calc _ ≤ κ⁻¹ * (ε * κ + ‖G‖ * (N * (ε * κ))) := by gcongr; exact b3
        _ = _ := by field_simp
  intro ε hε
  let C : ℝ := (1 + ‖G‖ * N) + ‖G‖ * (2 + N) + 1
  have hC : 0 < C := by positivity
  have h1 := key (ε / (2 * C)) (by positivity)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h1
  refine ⟨J, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero]
  refine (hJ j (le_of_lt hj)).trans_lt ?_
  have h2 : ε / (2 * C) * (1 + ‖G‖ * N) + ‖G‖ * (ε / (2 * C) * (2 + N)) =
      ε / (2 * C) * (C - 1) := by simp only [C]; ring
  rw [h2]
  calc _ ≤ ε / (2 * C) * C := by gcongr; linarith
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end CriticalFK.P1405
