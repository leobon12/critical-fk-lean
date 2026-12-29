import CriticalFK.P977Closed

/-! The ancestor map of an indexed child, with its chart cut to the closed disk. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P977
open S05 S07 P474 P928

theorem measurable_exploration : Measurable fun s : LaunchState => s.branch.exploration :=
  (comap_measurable (fun b : CriticalBranch => (b.parent, b.exploration))).snd.comp
    (comap_measurable (fun s : LaunchState =>
      (s.branch, s.auxiliary, s.constant, s.intoAncestor))).fst

theorem measurable_childChart : Measurable fun c : PinchDisk S05.D => c.chart :=
  (comap_measurable (fun c : PinchDisk S05.D => (c.disk, c.time, c.side, c.positive,
    c.perimeter, c.root, c.chart, c.prime, c.boundary))).snd.snd.snd.snd.snd.snd.fst

theorem measurable_postChart : Measurable fun c : Component S05.D => c.chart :=
  (comap_measurable (fun c : Component S05.D => (c.disk, c.chart, c.source, c.target,
    c.prime, c.boundary))).snd.fst

theorem measurable_remaining_at (t : ℝ≥0) :
    Measurable fun e : S05.E => e.remaining t :=
  (measurable_pi_apply t).comp P114.measurable_parts.snd.snd.snd.fst

/-- For all marks and fields the signed geometry is a tame trace. -/
theorem geo_tame (c : ℝ) (x y : ℂ) (J : Fld dWin) : P103.Tame (S44.geo c x y J) := by
  by_cases h : S44.GoodMarks x y
  · change P103.Tame (S44.signedExploration _ _ _ _).geometry
    rw [S44.geometry_eq _ _ _ _ h]
    exact ⟨(S44.steady_crit _).1, S44.half_crit _⟩
  · have he : S44.geo c x y J = emptyGeometry := by
      simp only [S44.geo, S44.signedExploration, S44.signedExplorationFamily, h, ite_false]
    rw [he]
    exact ⟨continuous_const, fun _ => le_rfl⟩

/-- The geometry of the parent of a launch record. -/
def seedGeo (p : BranchSeed) : Geometry := S44.geo p.2.1 p.1.1.2 p.1.2 p.2.2

theorem exploration_eq {s : LaunchState} (hs : Shaped s) :
    s.branch.exploration = pinchRun 2 (stateSeed s).1 (seedGeo (stateSeed s)) :=
  congrArg (fun b : CriticalBranch => b.exploration) (shaped_seed hs)

/-- The chart of a numbered child is the chart of a component of the complement. -/
theorem child_chart {s : LaunchState} (hs : Shaped s) {n : ℕ} {ch : PinchDisk S05.D}
    (hn : s.branch.exploration.offspring n = some ch) :
    ∃ U, ch.chart = componentChart U ∧ ∃ r,
      IsComp (complementAt (stateSeed s).1 (seedGeo (stateSeed s)) r) U := by
  rw [exploration_eq hs] at hn
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hn
  obtain ⟨hcut, -, rfl⟩ := P100.raw_iff.1 hc
  exact ⟨_, rfl, _, hcut.comp⟩

/-- Unconditional: the child's ancestor map with the chart cut to the closed disk. -/
theorem child_closed (hr : UniversalBranchReader) {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {s : X → LaunchState}
    (hS : ∀ x, Shaped (s x)) (hs : Readable μ s) {k : X → ℕ} (hk : AEMeasurable k μ) :
    JointVersion μ (fun x => ((s x).branch.exploration.offspring (k x)).elim id
      (fun ch => (s x).intoAncestor ∘ cl ch.chart)) := by
  refine JointVersion.select (F := fun n x => ((s x).branch.exploration.offspring n).elim id
    (fun ch => (s x).intoAncestor ∘ cl ch.chart)) (fun n => ?_) hk
  have ho : AEMeasurable (fun x => (s x).branch.exploration.offspring n) μ :=
    ((P114.measurable_offspring n).comp measurable_exploration).comp_aemeasurable
      (hs.state hr hS)
  have hE : AEMeasurable (fun x => ((s x).branch.exploration.offspring n).elim
      (fun _ => 0) (fun ch => ch.chart)) μ :=
    (MoT.S06P1.measurable_elim _ measurable_childChart).comp_aemeasurable ho
  have hj := joint_of_closed hE (fun x => by
    cases hn : (s x).branch.exploration.offspring n with
    | none => exact continuousOn_const
    | some ch =>
      obtain ⟨U, he, r, hU⟩ := child_chart (hS x) hn
      simpa only [Option.elim_some, he] using component_cont (geo_tame _ _ _ _) hU)
  have hb : AEMeasurable (fun x => ((s x).branch.exploration.offspring n).elim
      false (fun _ => true)) μ :=
    (MoT.S06P1.measurable_elim _ measurable_const).comp_aemeasurable ho
  have hp : NullMeasurableSet {x | ((s x).branch.exploration.offspring n).elim
      false (fun _ => true) = true} μ :=
    hb.nullMeasurable (measurableSet_singleton true)
  refine (joint_ite hp (hs.2.compose hj) JointVersion.identity).congr (ae_of_all _ fun x => ?_)
  dsimp only
  cases (s x).branch.exploration.offspring n <;> simp

end CriticalFK.P977
