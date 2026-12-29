import CriticalFK.P62BoundaryWeightedLimit

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62
open MoT MoT.Anc MoT.S03A2

/-- Random continuous weights need neither independence nor integrable bounds. -/
theorem R3_ContinuousWeights_of : CriticalFK.S32.R3_ContinuousWeights := by
  intro Ω _ P hP U I H u v N hI hH hLaw hN hu hv hcont hconv
  letI := hP
  letI : IsProbabilityMeasure (P.map H) :=
    ⟨by rw [Measure.map_apply hH MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hbase := hN.2 (P.map H) inferInstance hLaw
  have hn : ∀ᵐ ω ∂P, S04.LocalFiniteOn I (N (H ω)) := ae_of_ae_map hH.aemeasurable hbase.1
  apply Boundary.localWeak_of_subseq_ae
  · intro γ hγ
    exact Boundary.weighted_below_aemeasurable hI hH hLaw hγ
      (hu.comp (measurable_const.prodMk measurable_id)) (hcont.mono fun ω hh => hh.2 γ hγ)
  intro a ha ht
  have hp : S04.LocalMeasureProbability P I atTop
      (fun n ω => S04.boundaryBelow (a n) I (H ω)) (fun ω => N (H ω)) := by
    intro f hf hs hsupport
    exact Boundary.inProb_iff.mpr (P62.inMeasure_pullback
      (f := fun n h => ∫ x, f x ∂S04.boundaryBelow (a n) I h)
      (g := fun h => ∫ x, f x ∂N h) hH.aemeasurable
      ((Boundary.inProb_iff.mp (hbase.2 f hf hs hsupport)).comp ht))
  obtain ⟨b, hb, hlim⟩ := Boundary.exists_vague_subseq hI.1
    (fun n ω => Boundary.below_local (ha n).2 I (H ω)) hn hp
  have hline : Complex.ofReal '' I ⊆ points U ∪ onLine I := subset_union_right
  obtain ⟨c, hc, hunif⟩ := Boundary.uniform_subsequence hI.1 (fun n => ha (b n))
    (hcont.mono fun ω hh => ⟨hh.1.mono hline, fun γ hγ => (hh.2 γ hγ).mono hline⟩)
    (fun K hK hKI => (Boundary.inProb_iff.mp
      (hconv (Complex.ofReal '' K) (hK.image Complex.continuous_ofReal)
        ((image_mono hKI).trans hline))).comp (ht.comp hb.tendsto_atTop))
  refine ⟨b ∘ c, hb.comp hc, ?_⟩
  filter_upwards [hcont, hlim, hunif] with ω hω hlim hunif
  have hvR : ContinuousOn (fun x : ℝ => v ω x) I :=
    hω.1.comp Complex.continuous_ofReal.continuousOn (fun x hx => Or.inr ⟨x, hx, rfl⟩)
  have huR (n : ℕ) : ContinuousOn (fun x : ℝ => a (b (c n)) / 2 * u (a (b (c n))) ω x) I :=
    continuousOn_const.mul ((hω.2 _ (ha _)).comp Complex.continuous_ofReal.continuousOn
      (fun x hx => Or.inr ⟨x, hx, rfl⟩))
  have hseq : Tendsto (fun n => a (b (c n)) / 2) atTop (𝓝 1) := by
    simpa using ((tendsto_nhds_of_tendsto_nhdsWithin ht).comp (hb.comp hc).tendsto_atTop).div_const 2
  exact Boundary.vague_varying_exp hI.1 (fun n => Boundary.below_local (ha _).2 I (H ω))
    ⟨hlim.1, hlim.2.1, fun f hf hs hsupport => (hlim.2.2 f hf hs hsupport).comp hc.tendsto_atTop⟩
    hvR huR (fun K hK hKI => Boundary.scaled_uniform hK hKI hvR hseq (hunif K hK hKI))

end CriticalFK.P62
