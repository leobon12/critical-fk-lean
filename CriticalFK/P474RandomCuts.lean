import CriticalFK.P474RandomRegularity
import CriticalFK.S44Glue

/-! Transport of the mixed cutting statement to a random list of targets. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem measurable_signedSample (ht : S44.Q13_transport) (c : ℝ) :
    Measurable (S44.signedSample c) :=
  measurable_fst.prodMk ((measurable_geo ht).comp
    (measurable_const.prodMk
      (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))))

def listCut (c : ℝ) (i : ℕ)
    (w : (ℕ → ℝ) × (S05.MarkedD × Fld dWin)) : CutSample :=
  S44.signedSample c (freshMarked w.2.1.1 (w.1 i), w.2.2)

theorem measurable_listCut (ht : S44.Q13_transport) (c : ℝ) (i : ℕ) :
    Measurable (listCut c i) :=
  (measurable_signedSample ht c).comp
    ((measurable_fresh.comp (measurable_snd.fst.fst.prodMk
      ((measurable_pi_apply i).comp measurable_fst))).prodMk measurable_snd.snd)

def listSplit (z : ℝ × ℝ) (i : ℕ) (u : ℕ → ℝ) : ℝ × ℝ :=
  ((z.1 + z.2) * u i, (z.1 + z.2) * (1 - u i))

theorem measurable_listSplit (z : ℝ × ℝ) (i : ℕ) : Measurable (listSplit z i) :=
  ((measurable_pi_apply i).const_mul _).prodMk
    ((measurable_const.sub (measurable_pi_apply i)).const_mul _)

theorem listSplit_pos {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    {u : ℕ → ℝ} {i : ℕ} (hu : u i ∈ Ioo (0 : ℝ) 1) :
    listSplit z i u ∈ F04.positiveQuadrant :=
  ⟨mul_pos (add_pos hz.1 hz.2) hu.1,
    mul_pos (add_pos hz.1 hz.2) (sub_pos.2 hu.2)⟩

theorem listCut_fixed_law (ht : S44.Q13_transport)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (u : ℕ → ℝ) (i : ℕ) (hu : u i ∈ Ioo (0 : ℝ) 1) :
    (signedInputLaw z c).map (fun w => listCut c i (u, w)) =
      S44.cutLaw (listSplit z i u) := by
  change (signedInputLaw z c).map
    (S44.signedSample c ∘ (fun w => (freshMarked w.1.1 (u i), w.2))) = _
  rw [← Measure.map_map (measurable_signedSample ht c) (measurable_remark (u i)),
    remark_split hz]
  exact (ht.2.2 _ (listSplit_pos hz hu) c).2

/-- Equality of laws is used before transferring the geometric event. In
particular, no measurability of `GoodCutBranch` is presumed. -/
theorem listCut_law (ht : S44.Q13_transport)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ] (i : ℕ)
    (hu : ∀ᵐ u ∂μ, u i ∈ Ioo (0 : ℝ) 1) :
    (μ.prod (signedInputLaw z c)).map (listCut c i) =
      S44.cutMix (μ.map (listSplit z i)) := by
  have := signed_prob hz c
  ext A hA
  rw [Measure.map_apply (measurable_listCut ht c i) hA,
    Measure.prod_apply ((measurable_listCut ht c i) hA), S44.cutMix,
    Measure.bind_apply hA S44.measurable_cutLaw.aemeasurable]
  have hInt : Measurable (fun a => S44.cutLaw a A) :=
    (Measure.measurable_coe hA).comp S44.measurable_cutLaw
  rw [lintegral_map hInt (measurable_listSplit z i)]
  apply lintegral_congr_ae
  filter_upwards [hu] with u hu
  have H := congrArg (fun ν : Measure CutSample => ν A) (listCut_fixed_law ht hz c u i hu)
  have hMu : Measurable (fun w => listCut c i (u, w)) :=
    (measurable_listCut ht c i).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hMu hA] at H
  exact H

theorem good_on_random_list (ht : S44.Q13_transport) (hm : S44.P5_3_mixed)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i,
      S44.GoodCutBranch (S44.branchInField (freshMarked w.2.1.1 (w.1 i)) c w.2.2) := by
  refine ae_all_iff.2 fun i => ?_
  have hi := hu.mono fun _ h => h i
  have hp : IsProbabilityMeasure (μ.map (listSplit z i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_listSplit z i).aemeasurable).2
      inferInstance
  have hρ : S44.SplitLaw (μ.map (listSplit z i)) := by
    refine ⟨hp, ?_⟩
    exact (ae_map_iff (measurable_listSplit z i).aemeasurable
      (measurableSet_lt measurable_const measurable_fst |>.inter
        (measurableSet_lt measurable_const measurable_snd))).2
          (hi.mono fun _ h => listSplit_pos hz h)
  have H := hm _ hρ
  rw [← listCut_law ht hz c μ i hi] at H
  exact ae_of_ae_map (measurable_listCut ht c i).aemeasurable H

end CriticalFK.P474
