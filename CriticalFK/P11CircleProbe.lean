import IGBlueprint.Lib.N76_1FinGood

noncomputable section
open Set Filter Topology Metric MeasureTheory TopologicalSpace QuantumZipper
open scoped Distributions Classical
namespace CriticalFK.P11
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N76_1Fin
open N76_1CircleIndex N76_1ZeroWidth N76_1CircleRead N76_1TargetSmooth

/-- A chart-good field pairs with every smooth probability mixture of buffered
image circles by averaging its continuous circle readings. -/
theorem circle_probe_average {U : Window} {h : Fld U} (hh : ChartGood h)
    {A : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {c : A → CurveIndex} (hc : Continuous c) (i B k l : ℕ)
    (hg : ∀ a s, 0 < s → s ≤ aa k →
      (c a, s) ∈ good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) 0)
    (M : A × ℂ → ℂ) (hM : Measurable M)
    (hMc : ∀ a s, (circleUnif 0 1).map (fun v => M (a,v)) =
      (circleUnif 0 1).map (circleEval (c a,s)))
    (ψ : Test U) (hψ0 : ∀ z, 0 ≤ ψ z)
    (hψs : tsupport (ψ : ℂ → ℝ) ⊆ (carrier U ((B : ℝ) + 1) (aa k) : Set ℂ))
    (hlaw : ((μ.prod (circleUnif 0 1)).map M) =
      volume.withDensity (fun z => ENNReal.ofReal (ψ z))) :
    h ψ = ∫ a, rawRead h (c a) ∂μ := by
  obtain ⟨C, -, hC⟩ := class_control hh i B k l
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
  let law := (μ.prod (circleUnif 0 1)).map M
  have hlawp : IsProbabilityMeasure law :=
    ⟨by rw [Measure.map_apply hM MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hbufm : MeasurableSet (buffer U ((B : ℝ) + 1) (aa k)) :=
    (isCompact_buffer _ _ _).measurableSet
  have hbuf : ∀ᵐ v ∂law, v ∈ buffer U ((B : ℝ) + 1) (aa k) := by
    apply (ae_map_iff hM.aemeasurable hbufm).2
    apply (Measure.ae_prod_iff_ae_ae (hbufm.preimage hM)).2
    apply ae_of_all
    intro a
    have ht := ae_eval_buffer (hg a (aa k) ha0 le_rfl)
    rw [← hMc a (aa k)] at ht
    exact ae_of_ae_map (hM.comp measurable_prodMk_left).aemeasurable ht
  let ψK := cTest (U := U) (B := (B : ℝ) + 1) (a := aa k) (ψ : ℂ → ℝ) ψ.contDiff hψs
  let ψs : ℕ → 𝓓^{⊤}_{carrier U ((B : ℝ) + 1) (aa k)}(ℂ, ℝ) := fun n =>
    cTest (targetKernel (s n) law) (targetKernel_smooth (hs0 n) law)
      (kernel_support (hs0 n) (hsa n) hbuf)
  let x : ℕ → A → good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) 0 :=
    fun n a => ⟨(c a, s n), hg a (s n) (hs0 n) (hsa n)⟩
  have hx : ∀ n, Continuous (x n) := fun n =>
    (hc.prodMk continuous_const).subtype_mk _
  have he : ∀ n w, ψs n w = ∫ y, ψK (w - y) ∂ν n := by
    intro n w
    change targetKernel (s n) law w = _
    rw [show law = volume.withDensity (fun z => ENNReal.ofReal (ψ z)) from hlaw]
    rw [targetKernel, GoodSample.integral_withDensity_ofReal ψ.continuous.measurable hψ0]
    change _ = ∫ y, ψ (w - y) ∂weight volume (scaledBump (s n))
    rw [show weight volume (scaledBump (s n)) =
      volume.withDensity (fun z => ENNReal.ofReal (scaledBump (s n) z)) from rfl,
      GoodSample.integral_withDensity_ofReal (scaledBump_smooth (s n)).continuous.measurable
        (N76_1MollifierMass.scaledBump_nonneg (hs0 n)),
      ← integral_sub_left_eq_self (fun y => scaledBump (s n) y * ψ (w - y)) volume w]
    apply integral_congr_ae
    apply ae_of_all
    intro v
    simp only [sub_sub_cancel]
    ring
  have havg := N76_1AverageIdentification.identify_average (carrier_sub ha0) h μ ψK ψs ν hslim
    (fun n => ae_bump_norm (hs0 n)) he (fun n a => kTest (x n a))
    (fun n => continuous_kTest.comp (hx n))
    (fun n j => N76_1MixtureTest.mixture_jets μ (circleUnif 0 1) (hs0 n) M hM
      (fun a => kTest (x n a)) (continuous_kTest.comp (hx n)) (ψs n)
      (fun a z => by change targetKernel _ _ _ = _; rw [hMc a (s n)])
      (fun _ => rfl) j)
    (fun a => rawRead h (c a))
    (by
      refine Metric.continuous_iff.2 fun a ε hε => ?_
      obtain ⟨δ, hδ, hd⟩ := (hC 0).1 ε hε
      obtain ⟨η, hη, he⟩ := Metric.continuous_iff.1 hc a δ hδ
      exact ⟨η, hη, fun a' ha' => hd _ (hg a' _ ha0 le_rfl)
        _ (hg a _ ha0 le_rfl) (he a' ha')⟩)
    (by
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := (hC 0).2.2 ε hε
      filter_upwards [hslim.eventually (Iio_mem_nhds hδ)] with n hn a
      rw [kTest_read ha0]
      exact (hd _ _ (hg a (s n) (hs0 n) (hsa n)) hn).le)
  have hψe : TestFunction.ofSupportedIn (carrier_sub ha0) ψK = ψ := by ext w; rfl
  rwa [hψe] at havg

end CriticalFK.P11
