import CriticalFK.P42Subsequence
import CriticalFK.P42Measurable

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P42
open CriticalFK.S01

/-- The subsequence criterion over a countably generated parameter filter. -/
theorem inMeasure_of_subseq {Ω ι : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω → ℝ} {Y : Ω → ℝ} (hm : ∀ i, AEMeasurable (X i) P)
    (hs : ∀ u : ℕ → ι, Tendsto u atTop l → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => X (u (ns n)) ω) atTop (𝓝 (Y ω))) :
    TendstoInMeasure P X l Y := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  apply Filter.tendsto_iff_seq_tendsto.2
  intro u hu
  have ht : TendstoInMeasure P (fun n => X (u n)) atTop Y := by
    apply (exists_seq_tendstoInMeasure_atTop_iff
      (fun n => (hm (u n)).aestronglyMeasurable)).2
    intro ns hns
    exact hs (u ∘ ns) (hu.comp hns.tendsto_atTop)
  exact tendstoInMeasure_iff_dist.1 ht ε hε

/-- Local weak convergence in probability is stable under dependent, locally uniformly
convergent continuous exponential weights. -/
theorem localWeak_weight {Ω ι : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι} [l.IsCountablyGenerated]
    {U : Window} {N : ι → Ω → Measure ℂ} {M : Ω → Measure ℂ}
    {F : ι → Ω → ℂ → ℝ} {G : Ω → ℂ → ℝ} {a : ι → ℝ} {b : ℝ}
    (ha : Tendsto a l (𝓝 b))
    (hn : ∀ i, Measurable (N i) ∧ Measurable (fun x : Ω × ℂ => F i x.1 x.2))
    (hm : Measurable M) (hg : Measurable (fun x : Ω × ℂ => G x.1 x.2))
    (hN : ∀ i, ∀ᵐ ω ∂P, LocalMeasure U (N i ω) ∧ ContinuousOn (F i ω) (points U))
    (hM : ∀ᵐ ω ∂P, LocalMeasure U (M ω) ∧ ContinuousOn (G ω) (points U))
    (hw : LocalWeakInProbability P l U N M)
    (hu : ∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∀ η > 0,
      Tendsto (fun i => P {ω | ∃ z ∈ K, η < |F i ω z - G ω z|}) l (𝓝 0)) :
    LocalWeakInProbability P l U
      (fun i ω => (N i ω).withDensity (fun z => ENNReal.ofReal (Real.exp (a i * F i ω z))))
      (fun ω => (M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (b * G ω z)))) := by
  intro φ hφ
  have hmeas (i : ι) := aemeasurable_weighted_integral (hn i).1 (hn i).2
    ((hN i).mono fun _ H => H.1) (a i) φ hφ
  refine ⟨hmeas, aemeasurable_weighted_integral hm hg (hM.mono fun _ H => H.1) b φ hφ, ?_⟩
  apply inMeasure_of_subseq hmeas
  intro u hut
  obtain ⟨ns, hns, hae⟩ := subseq_local (fun n => hN (u n)) hM
    (fun ψ hψ => ((hw ψ hψ).2.2).comp hut)
    (fun K hK hKU η hη => (hu K hK hKU η hη).comp hut)
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae] with ω hω
  have hat : Tendsto (fun n => a (u (ns n))) atTop (𝓝 b) :=
    (ha.comp hut).comp hns.tendsto_atTop
  have ht := QuantumZipper.GoodSample.tendsto_integral_exp_mul U.isOpen
    (Eventually.of_forall fun n => (hω.1 n).1.2)
    (fun f hf hfc hfU => hω.2.2.1 f ⟨hf, hfc, hfU⟩)
    (hω.2.1.2.const_mul b)
    (Eventually.of_forall fun n => (hω.1 n).2.const_mul (a (u (ns n))))
    (fun K hK hKU => uniform_scalar hK hat (hω.2.1.2.mono hKU)
      (hω.2.2.2 K hK hKU)) φ.continuous hφ.1 hφ.2
  have hFi (n : ℕ) : Measurable (fun z => Real.exp (a (u (ns n)) * F (u (ns n)) ω z)) :=
    (((hn (u (ns n))).2.comp (f := fun z : ℂ => (ω, z))
      (measurable_const.prodMk measurable_id)).const_mul _).exp
  have hGi : Measurable (fun z => Real.exp (b * G ω z)) :=
    ((hg.comp (f := fun z : ℂ => (ω, z))
      (measurable_const.prodMk measurable_id)).const_mul b).exp
  simp_rw [QuantumZipper.GoodSample.integral_withDensity_ofReal
    (hFi _) (fun _ => (Real.exp_pos _).le),
    QuantumZipper.GoodSample.integral_withDensity_ofReal hGi (fun _ => (Real.exp_pos _).le)]
  exact ht

end CriticalFK.P42
