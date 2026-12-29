import CriticalFK.P491PlacedLoops

/-! Uniform continuity of a closure chart on loops in the closed disc. -/
noncomputable section
open Set Topology Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

lemma plane_continuous_closed : ContinuousOn plane closedDisc := by
  intro z hz
  apply (P192.planeValue_continuousAt _).continuousWithinAt
  obtain ⟨w, -, rfl⟩ := hz
  exact OnePoint.coe_ne_infty w

def chartTour (φ : S07.ClosureMap) (η : ParametrizedLoop) (hη : range η ⊆ closedDisc) :
    ParametrizedLoop :=
  ⟨fun t => OnePoint.some (ext φ (plane (η t))),
    OnePoint.continuous_coe.comp
      ((ext_continuous φ).comp_continuous
        (plane_continuous_closed.comp_continuous η.continuous (fun t => hη ⟨t,rfl⟩))
        (fun t => plane_mem (hη ⟨t,rfl⟩)))⟩

lemma chartTour_trace (φ : S07.ClosureMap) (η : ParametrizedLoop)
    (hη : range η ⊆ closedDisc) :
    (loopOf (chartTour φ η hη)).trace =
      (fun z => OnePoint.some (ext φ z)) '' {z : ℂ | OnePoint.some z ∈ range η} := by
  rw [trace_loopOf]
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨plane (η t), ?_, rfl⟩
    change OnePoint.some (plane (η t)) ∈ range η
    rw [coe_plane (hη ⟨t,rfl⟩)]
    exact mem_range_self t
  · rintro ⟨z, ⟨t, ht⟩, rfl⟩
    refine ⟨t, ?_⟩
    change OnePoint.some (ext φ (plane (η t))) = _
    rw [ht]; rfl

lemma chart_dLoop_uniform (φ : S07.ClosureMap) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (η ζ : ParametrizedLoop) (hη : range η ⊆ closedDisc) (hζ : range ζ ⊆ closedDisc),
      dLoop (loopOf η) (loopOf ζ) < δ →
      dLoop (loopOf (chartTour φ η hη)) (loopOf (chartTour φ ζ hζ)) < ε := by
  obtain ⟨δ,hδ,hd⟩ := uniform_chart φ (show 0 < ε / 2 by positivity)
  refine ⟨δ,hδ,fun η ζ hη hζ h => ?_⟩
  rw [dLoop_loopOf] at h ⊢
  obtain ⟨r,hr⟩ := P12.frechet_exists_lt h
  apply lt_of_le_of_lt (P12.frechet_le _ _ r)
  apply lt_of_le_of_lt ((ContinuousMap.dist_le (show 0 ≤ ε / 2 by positivity)).mpr _) (by linarith)
  intro t
  exact (hd _ (hη ⟨t,rfl⟩) _ (hζ ⟨r t,rfl⟩)
    ((ContinuousMap.dist_apply_le_dist t).trans_lt hr)).le

lemma chart_diameter_uniform (φ : S07.ClosureMap) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (η : ParametrizedLoop) (hη : range η ⊆ closedDisc),
      (loopOf η).diameter < δ → (loopOf (chartTour φ η hη)).diameter < ε := by
  obtain ⟨δ,hδ,hd⟩ := uniform_chart φ (show 0 < ε / 2 by positivity)
  refine ⟨δ,hδ,fun η hη h => ?_⟩
  unfold Loop.diameter at h ⊢
  rw [trace_loopOf] at h ⊢
  apply lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (show 0 ≤ ε / 2 by positivity) _) (by linarith)
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  apply (hd _ (hη ⟨s,rfl⟩) _ (hη ⟨t,rfl⟩) _).le
  exact (Metric.dist_le_diam_of_mem (isCompact_range η.continuous).isBounded
    ⟨s,rfl⟩ ⟨t,rfl⟩).trans_lt h

lemma chart_inside_uniform (φ : S07.ClosureMap) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (𝒦 : Set (Set ℂ)), (∀ K ∈ 𝒦, K ⊆ closedBall 0 1) →
      ∀ (η : ParametrizedLoop) (hη : range η ⊆ closedDisc),
        InsideOne δ 𝒦 (range η) →
        InsideOne ε ((fun K => ext φ '' K) '' 𝒦) (range (chartTour φ η hη)) := by
  obtain ⟨δ,hδ,hd⟩ := uniform_chart φ hε
  refine ⟨δ,hδ,fun 𝒦 hK η hη ⟨K,hK',hin⟩ => ?_⟩
  refine ⟨ext φ '' K, ⟨K,hK',rfl⟩, ?_⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨z,hz,ht⟩ := hin _ ⟨t,rfl⟩
  refine ⟨ext φ z, ⟨z,hz,rfl⟩, ?_⟩
  have hz' : OnePoint.some z ∈ closedDisc := ⟨z,hK K hK' hz,rfl⟩
  exact hd (η t) (hη ⟨t,rfl⟩) (OnePoint.some z) hz' ht

end CriticalFK.P491
