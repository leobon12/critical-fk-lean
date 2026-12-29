import CriticalFK.P1139Side
import CriticalFK.P1084Measurable
import CriticalFK.P38BoundaryAlignment

/-! P1139: on its bounded side the lift at a wall has the prescribed boundary height. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1139
open S10 P202

/-- The bounded side of a wall is a bounded disk. -/
theorem side_boundedDisk {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) {s : Side}
    (hs : pole ∉ W.side s) : S43.BoundedDisk (sideWindow W s) := by
  have he : onSphere (sideWindow W s) = W.side s := by
    change pt '' points (sideWindow W s) = _
    rw [P209.points_sideWindow hW, P1086.image_preimage_pt]
    exact sdiff_singleton_eq_self hs
  refine ⟨⟨sideChart W s, he.symm ▸ (P205.sideChart_spec hW s).1.1⟩, ?_⟩
  have h := P209.sides hW s
  have hpo : pole ∈ W.side s.opp :=
    ((h.union ▸ hp : pole ∈ W.side s ∪ W.side s.opp)).resolve_left hs
  obtain ⟨n, hn⟩ := P209.exists_far h.openB hpo
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := n)).subset fun z hz => ?_
  rw [P209.points_sideWindow hW] at hz
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  exact h.disj.le_bot ⟨hz, hn (not_le.1 hlt).le⟩

theorem measurableSet_pole_side (s : Side) :
    MeasurableSet {W : Wall | pole ∈ W.side s} := by
  cases s
  · exact P1084.measurableSet_pole_left
  · have e : {W : Wall | pole ∈ W.side .right} =
        {W | pole ∈ W.loop.trace}ᶜ ∩ {W | pole ∈ W.side .left}ᶜ := rfl
    rw [e]
    exact (P209.measurableSet_trace pole).compl.inter P1084.measurableSet_pole_left.compl

/-- The windows, heights and fields with the given boundary height. -/
def heightSet : Set (Window × ℝ × Fld ⊤) :=
  {p | p.1 ≤ ⊤ ∧ P38.BoundaryHeight p.1 p.2.1 (restrictField p.1 p.2.2)}

theorem measurableSet_heightSet : MeasurableSet heightSet := P38.measurableLocal_boundaryHeight ⊤

theorem mem_heightSet {V : Window} {a : ℝ} {h : Fld ⊤} :
    (V, a, h) ∈ heightSet ↔ P38.BoundaryHeight V a (restrictField V h) :=
  ⟨fun h => h.2, fun h => ⟨le_top, h⟩⟩

/-- The good pairs of a wall and a field. -/
def heightPairs (s : Side) : Set (Wall × PlaneField) :=
  (Prod.fst ⁻¹' {W : Wall | pole ∈ W.side s}) ∪
    (fun x : Wall × PlaneField => (sw s x.1, x.1.datum s, x.2)) ⁻¹' heightSet

theorem measurableSet_heightPairs (s : Side) : MeasurableSet (heightPairs s) := by
  have hf : Measurable fun x : Wall × PlaneField => (sw s x.1, x.1.datum s, x.2) :=
    ((measurable_sw s).comp measurable_fst).prodMk
      (((measurable_datum s).comp measurable_fst).prodMk measurable_snd)
  exact (measurable_fst (measurableSet_pole_side s)).union (hf measurableSet_heightSet)

theorem mem_heightPairs {s : Side} {W : Wall} {h : PlaneField} (hW : W.Valid) :
    (W, h) ∈ heightPairs s ↔ (pole ∉ W.side s →
      P38.BoundaryHeight (sideWindow W s) (W.datum s) (restrictField (U := ⊤) (sideWindow W s) h)) := by
  have h1 : (W, h) ∈ heightPairs s ↔ pole ∈ W.side s ∨ (sw s W, W.datum s, h) ∈ heightSet := Iff.rfl
  rw [h1, sw_eq hW, mem_heightSet, or_iff_not_imp_left]

theorem ae_heightPairs {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) (s : Side) {μ : Measure PlaneField}
    (h : μ.map (restrictField (sideWindow W s)) = gffLaw (sideWindow W s) fun _ => W.datum s) :
    ∀ᵐ h ∂μ, (W, h) ∈ heightPairs s := by
  by_cases hps : pole ∈ W.side s
  · exact ae_of_all _ fun _ => (mem_heightPairs hW).2 fun h => (h hps).elim
  · have h3 := P38.ae_boundaryHeight (side_boundedDisk hW hp hps) (W.datum s)
    rw [← h] at h3
    filter_upwards [ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h3] with h hh
    exact (mem_heightPairs hW).2 fun _ => hh

/-- On its side `s`, when bounded, the lift at the wall has the prescribed boundary height. -/
def LiftHeight (s : Side) (x : PalmSample) : Prop :=
  pole ∉ x.2.side s → P38.BoundaryHeight (sideWindow x.2 s) (x.2.datum s)
    (restrictField (sideWindow x.2 s) (liftAtWall x.1.1 x.2))

/-- On the bounded side the lift at the wall has the prescribed boundary height. -/
theorem lift_boundaryHeight {Q : Measure WallSample} (hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid)
    (hL : AEMeasurable (fun x : PalmSample => (x.2, liftAtWall x.1.1 x.2)) (wallCampbell Q))
    (hG : SideGaussian (wallCampbell Q)) (hs : SigmaFinite ((wallCampbell Q).map Prod.snd))
    (hp : ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace) (s : Side) :
    ∀ᵐ x ∂wallCampbell Q, LiftHeight s x := by
  refine P1086.ae_of_finite_wall_windows hs fun E hE hfin => ?_
  have := window_finite hfin
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : Nonempty PlaneField := ⟨0⟩
  set J := ((wallCampbell Q).restrict (Prod.snd ⁻¹' E)).map
    fun x : PalmSample => (x.2, liftAtWall x.1.1 x.2) with hJ
  have hfst : J.fst = ((wallCampbell Q).restrict (Prod.snd ⁻¹' E)).map Prod.snd := by
    rw [Measure.fst, hJ, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hL.restrict]
    rfl
  have hK : ((wallCampbell Q).restrict (Prod.snd ⁻¹' E)).map Prod.snd ⊗ₘ J.condKernel = J := by
    rw [← hfst]; exact J.disintegrate _
  have h2 : ∀ᵐ x ∂J, x ∈ heightPairs s := by
    rw [← hK]
    refine Measure.ae_compProd_of_ae_ae (measurableSet_heightPairs s) ?_
    filter_upwards [side_law hv hL hG hE hfin hK hp] with W hW
    exact ae_heightPairs hW.1 hW.2.1 s (hW.2.2 s)
  filter_upwards [ae_of_ae_map hL.restrict h2, ae_restrict_of_ae hv] with x hx hvx
  exact (mem_heightPairs hvx).1 hx

end CriticalFK.P1139
