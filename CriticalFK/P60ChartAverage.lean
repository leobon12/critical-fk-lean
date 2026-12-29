import IGBlueprint.Lib.N76_1FinSmeared

noncomputable section
open MeasureTheory Set Filter Topology Metric TopologicalSpace QuantumZipper LQGMetric
open scoped ENNReal NNReal Classical Distributions

namespace CriticalFK.P60

open IGBlueprint IGBlueprint.Lib
open N76_1Fin N76_1CircleIndex N76_1ZeroWidth N76_1TargetSmooth
  N76_1TargetBuffer N76_1CircleRead N76_1TestContinuity N76_1MollifierMass

/-- A compact mixture of curves can be paired before or after taking their
zero-width readings. The source probability need not be the IG mollifier. -/
theorem chart_average {U : Window} {h : Fld U} (hh : ChartGood h)
    {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (i B k l : ℕ) (c : A → CurveIndex) (hc : Continuous c)
    (hg : ∀ a s, 0 < s → s ≤ aa k →
      (c a, s) ∈ good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) 0)
    (e : A × ℂ → ℂ) (he : Measurable e)
    (hec : ∀ a v, e (a, v) = circleEval (c a, 0) v)
    (ψ : Test U)
    (hψs : tsupport (ψ : ℂ → ℝ) ⊆ (carrier U ((B : ℝ) + 1) (aa k) : Set ℂ))
    (hpush : ∀ f : ℂ → ℝ, Measurable f → (∃ C, ∀ w, ‖f w‖ ≤ C) →
      ∫ w, f w * ψ w = ∫ p, f (e p) ∂μ.prod (circleUnif 0 1)) :
    h ψ = ∫ a, rawRead h (c a) ∂μ := by
  obtain ⟨M, -, hM⟩ := N76_1Fin.class_control hh i B k l
  have ha0 := aa_pos k
  let s : ℕ → ℝ := fun n => aa (k + n)
  have hs0 : ∀ n, 0 < s n := fun n => aa_pos _
  have hsa : ∀ n, s n ≤ aa k := fun n => by
    simp only [s, aa]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hslim : Tendsto s atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat k).2 aa_tendsto
    simpa only [s, add_comm k] using this
  let ν : ℕ → Measure ℂ := fun n => weight volume (scaledBump (s n))
  have hνp : ∀ n, IsProbabilityMeasure (ν n) := fun n =>
    N76_1TargetDensity.bump_probability (hs0 n)
  let law : Measure ℂ := (μ.prod (circleUnif 0 1)).map e
  have hlawp : IsProbabilityMeasure law :=
    ⟨by rw [Measure.map_apply he MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hlaw : ∀ᵐ v ∂law, v ∈ buffer U ((B : ℝ) + 1) (aa k) := by
    apply (ae_map_iff he.aemeasurable (isCompact_buffer _ _ _).measurableSet).2
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_unit_circle] with p hp
    let v : UnitCircle := ⟨p.2, by simpa [mem_sphere, dist_zero_right] using hp⟩
    rw [show p = (p.1, p.2) from rfl, hec]
    exact (circleEval_coe (c p.1, 0) v) ▸ (hg p.1 _ ha0 le_rfl).2.1 v
  let ψK := cTest (U := U) (B := (B : ℝ) + 1) (a := aa k) ψ ψ.contDiff hψs
  let ψs : ℕ → 𝓓^{⊤}_{carrier U ((B : ℝ) + 1) (aa k)}(ℂ, ℝ) := fun n =>
    cTest (targetKernel (s n) law) (targetKernel_smooth (hs0 n) law)
      (kernel_support (hs0 n) (hsa n) hlaw)
  let x : ℕ → A → good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) 0 :=
    fun n a => ⟨(c a, s n), hg a (s n) (hs0 n) (hsa n)⟩
  have hx : ∀ n, Continuous (x n) := fun n =>
    (hc.prodMk continuous_const).subtype_mk _
  have hψ : ∀ n w, ψs n w = ∫ y, ψK (w - y) ∂ν n := by
    intro n w
    obtain ⟨C, hC⟩ := (scaledBump_smooth (s n)).continuous.bounded_above_of_compact_support
      (scaledBump_compact (hs0 n))
    have h1 := hpush (fun v => scaledBump (s n) (w - v))
      ((scaledBump_smooth (s n)).continuous.measurable.comp (measurable_const.sub measurable_id))
      ⟨C, fun v => hC _⟩
    have h2 : ψs n w = ∫ p, scaledBump (s n) (w - e p) ∂μ.prod (circleUnif 0 1) :=
      integral_map he.aemeasurable ((scaledBump_smooth (s n)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
    have h3 : ∫ y, ψK (w - y) ∂ν n = ∫ y, scaledBump (s n) y * ψK (w - y) :=
      GoodSample.integral_withDensity_ofReal (scaledBump_smooth (s n)).continuous.measurable
        (scaledBump_nonneg (hs0 n)) _
    rw [h2, ← h1, h3,
      ← integral_sub_left_eq_self (fun y => scaledBump (s n) y * ψK (w - y)) volume w]
    exact integral_congr_ae (ae_of_all _ fun v => by simp only [sub_sub_cancel]; rfl)
  have hmain := N76_1AverageIdentification.identify_average (carrier_sub ha0) h μ ψK ψs ν hslim
    (fun n => ae_bump_norm (hs0 n)) hψ (fun n a => kTest (x n a))
    (fun n => continuous_kTest.comp (hx n))
    (fun n j => N76_1MixtureTest.mixture_jets μ (circleUnif 0 1) (hs0 n) e he
      (fun a => kTest (x n a)) (continuous_kTest.comp (hx n)) (ψs n)
      (fun a w => by
        change targetKernel (s n) ((circleUnif 0 1).map (circleEval (c a, s n))) w = _
        simp_rw [hec]
        rfl) (fun _ => rfl) j)
    (fun a => rawRead h (c a))
    (by
      refine Metric.continuous_iff.2 fun a ε hε => ?_
      obtain ⟨δ, hδ, hd⟩ := (hM 0).1 ε hε
      obtain ⟨η, hη, hηc⟩ := Metric.continuous_iff.1 hc a δ hδ
      exact ⟨η, hη, fun a' ha' =>
        hd _ (hg a' _ ha0 le_rfl) _ (hg a _ ha0 le_rfl) (hηc a' ha')⟩)
    (by
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := (hM 0).2.2 ε hε
      filter_upwards [hslim.eventually (Iio_mem_nhds hδ)] with n hn a
      rw [kTest_read ha0]
      exact (hd _ _ (hg a (s n) (hs0 n) (hsa n)) hn).le)
  have hψe : TestFunction.ofSupportedIn (carrier_sub ha0) ψK = ψ := by ext w; rfl
  rwa [hψe] at hmain

end CriticalFK.P60
