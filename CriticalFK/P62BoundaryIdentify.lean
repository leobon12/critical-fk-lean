import CriticalFK.P62BoundaryProbability

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open S32 MoT MoT.Anc MoT.S03A2

theorem localLimit_unique {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter T} [NeBot l] [IsCountablyGenerated l] {I : Set ℝ} (hI : IsOpen I)
    {m : T → Ω → Measure ℝ} {M N : Ω → Measure ℝ}
    (hM : ∀ᵐ ω ∂P, S04.LocalFiniteOn I (M ω))
    (hN : ∀ᵐ ω ∂P, S04.LocalFiniteOn I (N ω))
    (hmM : S04.LocalMeasureProbability P I l m M)
    (hmN : S04.LocalMeasureProbability P I l m N) : M =ᵐ[P] N := by
  obtain ⟨F, hFc, hFt, hF⟩ := exists_family hI
  have he : ∀ f ∈ F, (fun ω => ∫ x, f x ∂M ω) =ᵐ[P] (fun ω => ∫ x, f x ∂N ω) := by
    intro f hf
    have ht := hFt f hf
    exact tendstoInMeasure_ae_unique (inProb_iff.mp (hmM f ht.1 ht.2.1 ht.2.2))
      (inProb_iff.mp (hmN f ht.1 ht.2.1 ht.2.2))
  filter_upwards [hM, hN, (ae_ball_iff hFc).2 he] with ω hM hN he
  have hv : Vg I (fun _ : ℕ => M ω) (N ω) :=
    hF _ _ (fun K hK hKI => Eventually.of_forall fun _ => hM.2 K hK hKI)
      hN.1 (fun K hKI hK => hN.2 K hK hKI)
      (fun f hf => (he f hf) ▸ tendsto_const_nhds)
  exact (show Vg I (fun _ : ℕ => M ω) (M ω) from
    ⟨hM.1, hM.2, fun _ _ _ _ => tendsto_const_nhds⟩).unique hI hv

theorem signed_near_of_E4 (hE : E4_NearCritical) {z r : ℝ} (hr : 0 < r)
    {f : C(ℝ, ℝ)} (hf : TestIn (edgeInterval z r) f) :
    TendstoInMeasure (S01.diskLaw z r)
      (fun α h => ∫ x, f x ∂normalizedChaos α z r h) (𝓝[<] criticalExponent)
      (fun h => ∫ x, f x ∂diskChaos z r h) := by
  have hp := (hE z r hr (tsupport f) hf.1 hf.2 (positive f)
    ⟨positive_tsupport f, positive_nonneg f⟩).2
  have hn := (hE z r hr (tsupport f) hf.1 hf.2 (negative f)
    ⟨negative_tsupport f, negative_nonneg f⟩).2
  apply (P62.inMeasure_sub hp hn).congr'
  · filter_upwards [self_mem_nhdsWithin] with α hα
    exact ae_of_all _ fun h => by
      dsimp only
      rw [integral_normalized hα, integral_test_sub (rawChaos_local α z r h) hf]
      ring
  · filter_upwards [diskChaos_local z r] with h hh
    exact (integral_test_sub hh hf).symm

theorem signed_boundary_of_E4 (hE : E4_NearCritical) {z r : ℝ} (hr : 0 < r) :
    S04.LocalMeasureProbability (S01.diskLaw z r) (edgeInterval z r) (𝓝[<] 2)
      (fun γ h => S04.boundaryBelow γ (edgeInterval z r) (S03F1.evenFld (halfBallW z r) h))
      (boundaryReference z r) := by
  intro f hf hc hs
  apply inProb_iff.mpr
  have ht := P59.inMeasure_const_mul ((signed_near_of_E4 hE hr (f := ⟨f, hf⟩) ⟨hc, hs⟩).comp
    alpha_tendsto) criticalExponent
  apply ht.congr' _ (ae_of_all _ fun h => (boundary_integral z r h f).symm)
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact ae_of_all _ fun h => (below_raw_integral hγ z r h f).symm

theorem boundaryReference_local (z r : ℝ) :
    ∀ᵐ h ∂S01.diskLaw z r, S04.LocalFiniteOn (edgeInterval z r) (boundaryReference z r h) := by
  filter_upwards [diskChaos_local z r] with h hh
  refine ⟨by simp [boundaryReference, Measure.smul_apply, hh.1], fun K hK hKI => ?_⟩
  simpa only [boundaryReference, Measure.smul_apply, smul_eq_mul] using
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hh.2 K hK hKI)

end CriticalFK.P62.Boundary
namespace CriticalFK.P62
open S32 MoT MoT.Anc

theorem S32_R0_SelectorIdentification_of (hR : CriticalFK.S32.R0_ReferenceSelection)
    (hP : CriticalFK.S32.R_Preparation) (hE : CriticalFK.S32.E4_NearCritical) :
    CriticalFK.S32.R0_SelectorIdentification := by
  intro z r hr
  let e := S03F1.evenFld (halfBallW z r) (U := ballW z r)
  have he : Measurable e := (hP z r hr).2.1
  letI := Boundary.diskLaw_probability z r
  letI : IsProbabilityMeasure (gffLaw (ballW z r) (fun _ => 0)) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) locallyIntegrableOn_zero
  letI : IsProbabilityMeasure (S04.mixedLaw z r) :=
    ⟨by unfold S04.mixedLaw
        rw [Measure.map_apply he MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hspec := boundaryCritical_spec_of hR _ _ (MoT.S03A9A.flat_half z r)
  have hlim := hspec.2 (S04.mixedLaw z r) inferInstance (hP z r hr).2.2.1
  have hl : ∀ᵐ Z ∂S01.diskLaw z r, S04.LocalFiniteOn (edgeInterval z r)
      (S04.boundaryCritical (halfBallW z r) (edgeInterval z r) (e Z)) :=
    ae_of_ae_map he.aemeasurable hlim.1
  apply Boundary.localLimit_unique isOpen_Ioo hl (Boundary.boundaryReference_local z r) _
    (Boundary.signed_boundary_of_E4 hE hr)
  intro f hf hc hs
  apply Boundary.inProb_iff.mpr
  exact (Boundary.inMeasure_map_iff he.aemeasurable
    (fun γ => Boundary.measurable_integral (Boundary.measurable_below γ (MoT.S03A9A.flat_half z r)) hf.measurable)
    (Boundary.measurable_integral hspec.1 hf.measurable)).1
      (Boundary.inProb_iff.mp (hlim.2 f hf hc hs))

end CriticalFK.P62
