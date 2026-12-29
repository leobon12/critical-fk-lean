import CriticalFK.P209Sphere
import MoT.Pf.S18_N4wb

/-! P209: the event that a given point of the plane is on a given side of a wall is measurable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
namespace CriticalFK.P209
open S10

theorem measurable_wall : Measurable fun W : Wall => (W.loop, W.leftPoint, W.level) :=
  comap_measurable _

theorem measurable_loop : Measurable fun W : Wall => W.loop := measurable_wall.fst
theorem measurable_leftPoint : Measurable fun W : Wall => W.leftPoint := measurable_wall.snd.fst
theorem measurable_level : Measurable fun W : Wall => W.level := measurable_wall.snd.snd

theorem measurableSet_trace (x : Sph) : MeasurableSet {W : Wall | x ∈ W.loop.trace} :=
  P39.trace_membership_measurable.preimage
    (measurable_loop.prodMk (measurable_const (a := x)))

theorem measurable_comp (q : ℂ) : Measurable fun W : Wall => P39.componentWindow W.loop q := by
  have h1 : Measurable fun W : Wall => (W.loop, q) := measurable_loop.prodMk measurable_const
  exact Measurable.comp (g := fun p : ST3.Loop × ℂ => P39.componentWindow p.1 p.2)
    (f := fun W : Wall => (W.loop, q)) P39.component_measurable h1

def FarIn (q : ℂ) (W : Wall) (n : ℕ) : Prop :=
  {w : ℂ | (n : ℝ) ≤ ‖w‖} ⊆ points (P39.componentWindow W.loop q)

theorem measurableSet_farIn (q : ℂ) (n : ℕ) : MeasurableSet {W : Wall | FarIn q W n} := by
  have e : {W : Wall | FarIn q W n} = ⋂ m : ℕ, {W : Wall |
      closedBall (0 : ℂ) m ∩ {w : ℂ | (n : ℝ) ≤ ‖w‖} ⊆ points (P39.componentWindow W.loop q)} := by
    ext W
    rw [mem_iInter]
    refine ⟨fun h m => inter_subset_right.trans h, fun h w hw => ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_ge ‖w‖
    exact h m ⟨mem_closedBall_zero_iff.2 hm, hw⟩
  rw [e]
  refine MeasurableSet.iInter fun m => ?_
  exact (measurable_comp q) (MoT.S05M2.meas_sub ((isCompact_closedBall 0 (m : ℝ)).inter_right
    (isClosed_le continuous_const continuous_norm)))

theorem left_iff (q : ℂ) (W : Wall) : pt q ∈ W.left ↔
    (W.leftPoint = pole ∧ pole ∉ W.loop.trace ∧ ∃ n, FarIn q W n) ∨
    (W.leftPoint ≠ pole ∧ q ∈ points (P39.componentWindow W.loop (value W.leftPoint))) := by
  by_cases hp : W.leftPoint = pole
  · rw [mem_left_pole hp q]
    exact ⟨fun h => Or.inl ⟨hp, h⟩, fun h => h.elim (fun h => h.2) fun h => (h.1 hp).elim⟩
  · have hx : W.leftPoint = pt (value W.leftPoint) := by
      generalize W.leftPoint = y at hp
      cases y using OnePoint.rec with
      | infty => exact (hp rfl).elim
      | coe w => rfl
    rw [mem_left_pt hx q]
    exact ⟨fun h => Or.inr ⟨hp, h⟩, fun h => h.elim (fun h => (hp h.1).elim) fun h => h.2⟩

theorem measurableSet_pole : MeasurableSet {W : Wall | W.leftPoint = pole} :=
  measurable_leftPoint (measurableSet_singleton pole)

theorem measurableSet_near (q : ℂ) : MeasurableSet {W : Wall |
    q ∈ points (P39.componentWindow W.loop (value W.leftPoint))} := by
  have h1 : Measurable fun W : Wall => value W.leftPoint :=
    MoT.Pf.S18_N4wb.measurable_value.comp measurable_leftPoint
  have h2 : Measurable fun W : Wall => (W.loop, value W.leftPoint, q) :=
    measurable_loop.prodMk (h1.prodMk measurable_const)
  exact measurableSet_preimage h2 P39.component_membership_measurable

theorem measurableSet_far (q : ℂ) : MeasurableSet {W : Wall | ∃ n, FarIn q W n} := by
  have e : {W : Wall | ∃ n, FarIn q W n} = ⋃ n, {W : Wall | FarIn q W n} := by
    ext W; rw [mem_iUnion]; exact Iff.rfl
  rw [e]; exact MeasurableSet.iUnion fun n => measurableSet_farIn q n

theorem measurableSet_left (q : ℂ) : MeasurableSet {W : Wall | pt q ∈ W.left} := by
  have e : {W : Wall | pt q ∈ W.left} =
      ({W | W.leftPoint = pole} ∩ ({W | pole ∈ W.loop.trace}ᶜ ∩ {W : Wall | ∃ n, FarIn q W n})) ∪
      ({W | W.leftPoint = pole}ᶜ ∩ {W : Wall |
        q ∈ points (P39.componentWindow W.loop (value W.leftPoint))}) :=
    Set.ext fun W => left_iff q W
  rw [e]
  exact MeasurableSet.union
    (measurableSet_pole.inter (MeasurableSet.inter (MeasurableSet.compl (measurableSet_trace pole))
      (measurableSet_far q)))
    (MeasurableSet.inter (MeasurableSet.compl measurableSet_pole) (measurableSet_near q))

theorem measurableSet_side (q : ℂ) (s : Side) : MeasurableSet {W : Wall | pt q ∈ W.side s} := by
  cases s with
  | left => exact measurableSet_left q
  | right =>
    exact MeasurableSet.inter (MeasurableSet.compl (measurableSet_trace (pt q)))
      (MeasurableSet.compl (measurableSet_left q))

end CriticalFK.P209
