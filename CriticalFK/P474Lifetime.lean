import CriticalFK.P474SampleCount
import CriticalFK.P474MixtureInputs

/-! Finite positive lifetime for arbitrary mixtures and random target lists. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474

theorem duration_aemeasurable_of_ae {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (γ : ℝ) (d : X → S05.MarkedD) (g : X → S05.Geometry)
    (hd : Measurable d) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ, P112.Marks (d x) ∧ P106.Gen (g x)) :
    AEMeasurable (fun x => S05.duration γ (d x) (g x)) μ := by
  by_cases hμ : μ = 0
  · subst μ; exact aemeasurable_zero_measure
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨x₀, hx₀⟩ := h.exists
  let N := toMeasurable μ {x | ¬ (P112.Marks (d x) ∧ P106.Gen (g x))}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hzero : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  have ha : ∀ᵐ x ∂μ, x ∉ N := by rw [ae_iff]; simpa using hzero
  have good : ∀ x, x ∉ N → P112.Marks (d x) ∧ P106.Gen (g x) := by
    intro x hx
    by_contra hh
    exact hx (subset_toMeasurable _ _ hh)
  let P : RawSamples X := {
    disk := fun x => if x ∈ N then d x₀ else d x
    geo := fun x => if x ∈ N then g x₀ else g x
    disk_meas := Measurable.ite hN measurable_const hd
    geo_meas := Measurable.ite hN measurable_const hg
    marks := fun x => by
      split_ifs with hn
      · exact hx₀.1
      · exact (good x hn).1
    gen := fun x => by
      split_ifs with hn
      · exact hx₀.2
      · exact (good x hn).2 }
  apply (P.duration_aemeasurable γ μ).congr
  filter_upwards [ha] with x hx
  simp only [P, if_neg hx]

theorem cutMix_duration_aemeasurable (h : S44.P5_3)
    {ρ : Measure (ℝ × ℝ)} (hρ : S44.SplitLaw ρ) :
    AEMeasurable (fun p : S07.CutSample => S05.duration 2 p.1 p.2) (S44.cutMix ρ) := by
  have := cutMix_prob hρ
  exact duration_aemeasurable_of_ae _ 2 Prod.fst Prod.snd measurable_fst measurable_snd
    ((cutMix_marks hρ).and (cutMix_gen h hρ))

theorem cutMix_finite_positive_lifetime (h : S44.P5_3)
    {ρ : Measure (ℝ × ℝ)} (hρ : S44.SplitLaw ρ) :
    ∀ᵐ p ∂S44.cutMix ρ, 0 < S05.duration 2 p.1 p.2 ∧ S05.duration 2 p.1 p.2 < ⊤ := by
  have hm := cutMix_duration_aemeasurable h hρ
  apply ae_bind_of_nullMeasurable S44.measurable_cutLaw
    ((hm.nullMeasurable measurableSet_Ioi).inter (hm.nullMeasurable measurableSet_Iio))
  exact hρ.2.mono fun _ hz => finite_positive_lifetime h hz

theorem list_finite_positive_lifetime (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂μ.prod (S07.signedInputLaw z c), ∀ i,
      0 < S05.duration 2 (listCut c i w).1 (listCut c i w).2 ∧
        S05.duration 2 (listCut c i w).1 (listCut c i w).2 < ⊤ := by
  refine ae_all_iff.2 fun i => ?_
  have hi := hu.mono fun _ hu => hu i
  have hp : IsProbabilityMeasure (μ.map (listSplit z i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_listSplit z i).aemeasurable).2 inferInstance
  have hρ : S44.SplitLaw (μ.map (listSplit z i)) := by
    refine ⟨hp, ?_⟩
    exact (ae_map_iff (measurable_listSplit z i).aemeasurable
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd))).2
      (hi.mono fun _ h => listSplit_pos hz h)
  have H := cutMix_finite_positive_lifetime h hρ
  rw [← listCut_law ht hz c μ i hi] at H
  exact ae_of_ae_map (measurable_listCut ht c i).aemeasurable H

end CriticalFK.P474
