import CriticalFK.P03FreshCompletion
import CriticalFK.P03SphereLength

/-! Measurable completion and whole-sphere length for the normalized law.
The input distances here are the continuous local versions of L2.10. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P03
open ST2 S02

def ExtendsRegular (ξ : Ioi (0 : ℝ)) (D : DGMetric)
    (H : HMinusOne) (c : SphereDistance) : Prop :=
  CompletionAddsMarks c ∧ ∀ x y : S01.sampledPlaneWindow,
    ENNReal.ofReal (c (pt (x : ℂ), pt (y : ℂ))) =
      localMetric ξ D S01.sampledPlaneWindow
        (restrictField S01.sampledPlaneWindow (localField 2 H)) (x, y)

theorem exists_measurable_regular_completion
    (h6 : S01.P2_6) (h9 : S01.P2_9) (h10 : S02.L2_10)
    (hcov : S02.C2_15_sample_covariance)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D) :
    ∃ M : HMinusOne → SphereDistance, Measurable M ∧
      ∀ᵐ s ∂(Pcrit : Measure State), ExtendsRegular ξ D s.1 (M s.1) := by
  obtain ⟨M, hM, he⟩ := measurable_sphere_local_reconstruction h10 ξ D hD
  refine ⟨M, hM, ?_⟩
  filter_upwards [ae_regular_sphere_completion h6 h9 h10 hcov ξ D hD] with s hs
  obtain ⟨c, hc, hd⟩ := hs
  rw [he s.1 c hc hd]
  exact ⟨hc, hd⟩

theorem regular_completion_length (ξ : Ioi (0 : ℝ)) (D : DGMetric)
    (H : HMinusOne) (c : SphereDistance) (hc : ExtendsRegular ξ D H c)
    (hd : P02.IsLocalLengthMetric (localMetric ξ D S01.sampledPlaneWindow
      (restrictField S01.sampledPlaneWindow (localField 2 H)))) :
    (∀ x ∈ ST2.punctured, ∀ y ∈ ST2.punctured,
      ST2.internalDistance c ST2.punctured x y = ENNReal.ofReal (c (x, y))) ∧
    (∀ x y : Sphere, ST2.internalDistance c univ x y = ENNReal.ofReal (c (x, y))) := by
  have hr := regular_sphere_length _ hd c hc.2
  exact ⟨hr, sphere_length_of_completion c hc.1 hr⟩

theorem ae_regular_completion_length
    (h9 : S01.P2_9) (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (M : HMinusOne → SphereDistance)
    (hM : ∀ᵐ s ∂(Pcrit : Measure State), ExtendsRegular ξ D s.1 (M s.1)) :
    ∀ᵐ s ∂(Pcrit : Measure State),
      (∀ x ∈ ST2.punctured, ∀ y ∈ ST2.punctured,
        ST2.internalDistance (M s.1) ST2.punctured x y =
          ENNReal.ofReal (M s.1 (x, y))) ∧
      (∀ x y : Sphere, ST2.internalDistance (M s.1) univ x y =
        ENNReal.ofReal (M s.1 (x, y))) := by
  filter_upwards [hM, (h10.2 ξ D hD).1.local_length (Pcrit : Measure State)
    S01.sampledPlaneWindow _ (P46.sampledPlane_locallyAC h10 h9)] with s hc hd
  exact regular_completion_length ξ D s.1 (M s.1) hc hd

theorem regular_completion_unique (ξ : Ioi (0 : ℝ)) (D : DGMetric)
    (H : HMinusOne) (c d : SphereDistance)
    (hc : ExtendsRegular ξ D H c) (hd : ExtendsRegular ξ D H d) : c = d := by
  apply sphere_extension_unique d hd.1 c
  intro x hx y hy
  obtain ⟨u, rfl⟩ := regular_chart_surjective ⟨x, hx⟩
  obtain ⟨v, rfl⟩ := regular_chart_surjective ⟨y, hy⟩
  have he := congrArg ENNReal.toReal ((hc.2 u v).trans (hd.2 u v).symm)
  simpa only [ENNReal.toReal_ofReal (sphereDistance_nonneg hc.1 _ _),
    ENNReal.toReal_ofReal (sphereDistance_nonneg hd.1 _ _)] using he

end CriticalFK.P03
