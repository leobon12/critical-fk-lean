import CriticalFK.S10DefsPalm
import CriticalFK.P206Coding
import IGBlueprint.Lib.SphereTopology
import MoT.S05M2

/-! Hitting events of unrooted loops, and the component of a point in the
complement of a loop, as measurable functions of the loop and the point. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10

/-- A countable basis of the sphere of nonempty connected open sets. -/
theorem exists_connected_basis : ∃ B : ℕ → Set Sph,
    IsTopologicalBasis (range B) ∧ ∀ n, IsOpen (B n) ∧ IsPreconnected (B n) ∧ (B n).Nonempty := by
  let 𝓑 : Set (Set Sph) := {s | IsOpen s ∧ IsPreconnected s ∧ s.Nonempty}
  have hb : IsTopologicalBasis 𝓑 := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun s hs => hs.1) fun x u hx hu => ?_
    exact ⟨connectedComponentIn u x, ⟨hu.connectedComponentIn, isPreconnected_connectedComponentIn,
      ⟨x, mem_connectedComponentIn hx⟩⟩, mem_connectedComponentIn hx,
      connectedComponentIn_subset _ _⟩
  obtain ⟨c, hc, hcount, hcb⟩ := hb.exists_countable
  have hne : c.Nonempty := by
    obtain ⟨s, hs, _⟩ := hcb.exists_subset_of_mem_open (mem_univ (pt 0)) isOpen_univ
    exact ⟨s, hs⟩
  obtain ⟨B, rfl⟩ := hcount.exists_eq_range hne
  exact ⟨B, hcb, fun n => hc (mem_range_self n)⟩

def cb : ℕ → Set Sph := exists_connected_basis.choose
theorem cb_basis : IsTopologicalBasis (range cb) := exists_connected_basis.choose_spec.1
theorem cb_open (n : ℕ) : IsOpen (cb n) := (exists_connected_basis.choose_spec.2 n).1
theorem cb_conn (n : ℕ) : IsPreconnected (cb n) := (exists_connected_basis.choose_spec.2 n).2.1
theorem cb_nonempty (n : ℕ) : (cb n).Nonempty := (exists_connected_basis.choose_spec.2 n).2.2
def cbPoint (n : ℕ) : Sph := (cb_nonempty n).some
theorem cbPoint_mem (n : ℕ) : cbPoint n ∈ cb n := (cb_nonempty n).some_mem

theorem cb_exists {O : Set Sph} (hO : IsOpen O) {x : Sph} (hx : x ∈ O) :
    ∃ n, x ∈ cb n ∧ cb n ⊆ O := by
  obtain ⟨_, ⟨n, rfl⟩, hxn, hn⟩ := cb_basis.exists_subset_of_mem_open hx hO
  exact ⟨n, hxn, hn⟩

/-- Basis sets inside O which are reached from x in at most n steps. -/
def Reach (O : Set Sph) (x : Sph) : ℕ → ℕ → Prop
  | 0, k => cb k ⊆ O ∧ x ∈ cb k
  | n + 1, k => cb k ⊆ O ∧ ∃ j, Reach O x n j ∧ (cb j ∩ cb k).Nonempty

theorem reach_subset {O : Set Sph} {x : Sph} {n k : ℕ} (h : Reach O x n k) : cb k ⊆ O := by
  cases n <;> exact h.1

theorem reach_component {O : Set Sph} {x : Sph} {n k : ℕ} (h : Reach O x n k) :
    cb k ⊆ connectedComponentIn O x := by
  induction n generalizing k with
  | zero => exact (cb_conn k).subset_connectedComponentIn h.2 h.1
  | succ n ih =>
    obtain ⟨hk, j, hj, y, hyj, hyk⟩ := h
    have hy := ih hj hyj
    rw [connectedComponentIn_eq hy]
    exact (cb_conn k).subset_connectedComponentIn hyk hk

theorem mem_component_iff {O : Set Sph} (hO : IsOpen O) {x y : Sph} :
    y ∈ connectedComponentIn O x ↔ ∃ n k, Reach O x n k ∧ y ∈ cb k := by
  constructor
  swap
  · rintro ⟨n, k, h, hy⟩
    exact reach_component h hy
  intro hy
  have hx : x ∈ O := by
    by_contra hx
    simp [connectedComponentIn, hx] at hy
  let A : Set Sph := ⋃ n, ⋃ k, ⋃ (_ : Reach O x n k), cb k
  let C : Set Sph := ⋃ k, ⋃ (_ : cb k ⊆ O ∧ ∀ n, ¬ Reach O x n k), cb k
  have hA : IsOpen A := isOpen_iUnion fun n => isOpen_iUnion fun k => isOpen_iUnion fun _ => cb_open k
  have hC : IsOpen C := isOpen_iUnion fun k => isOpen_iUnion fun _ => cb_open k
  have hd : Disjoint A C := by
    rw [Set.disjoint_left]
    intro z hzA hzC
    simp only [A, C, mem_iUnion, exists_prop] at hzA hzC
    obtain ⟨n, j, hj, hzj⟩ := hzA
    obtain ⟨k, hk, hzk⟩ := hzC
    exact hk.2 (n + 1) ⟨hk.1, j, hj, z, hzj, hzk⟩
  have hcover : connectedComponentIn O x ⊆ A ∪ C := by
    intro z hz
    obtain ⟨k, hzk, hk⟩ := cb_exists hO (connectedComponentIn_subset _ _ hz)
    by_cases hr : ∃ n, Reach O x n k
    · obtain ⟨n, hn⟩ := hr
      exact Or.inl (mem_iUnion₂.2 ⟨n, k, mem_iUnion.2 ⟨hn, hzk⟩⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨k, ⟨hk, fun n hn => hr ⟨n, hn⟩⟩, hzk⟩)
  have hxA : x ∈ A := by
    obtain ⟨k, hxk, hk⟩ := cb_exists hO hx
    exact mem_iUnion₂.2 ⟨0, k, mem_iUnion.2 ⟨⟨hk, hxk⟩, hxk⟩⟩
  have := isPreconnected_connectedComponentIn.subset_left_of_subset_union hA hC hd hcover
    ⟨x, mem_connectedComponentIn hx, hxA⟩ hy
  simpa only [A, mem_iUnion, exists_prop] using this

theorem loop_trace_compact (L : ST3.Loop) : IsCompact L.trace :=
  isCompact_range (Quot.out L : ST3.ParametrizedLoop).continuous

theorem loop_trace_nonempty (L : ST3.Loop) : L.trace.Nonempty :=
  range_nonempty _

theorem loop_trace_connected (L : ST3.Loop) : IsConnected L.trace :=
  isConnected_range (Quot.out L : ST3.ParametrizedLoop).continuous

theorem isOpen_loop_hit {O : Set Sph} (hO : IsOpen O) :
    IsOpen {L : ST3.Loop | (L.trace ∩ O).Nonempty} := by
  rw [Metric.isOpen_iff]
  rintro L ⟨_, ⟨t, rfl⟩, ht⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO _ ht
  refine ⟨ε, hε, fun M hM => ?_⟩
  have hM' : ST3.rawLoopDist (Quot.out L) (Quot.out M) < ε := by
    have h := Metric.mem_ball'.1 hM
    exact h
  obtain ⟨_, ⟨h, rfl⟩, hh⟩ := exists_lt_of_csInf_lt (range_nonempty _) hM'
  refine ⟨(Quot.out M : ST3.ParametrizedLoop) (h t), mem_range_self _, hb ?_⟩
  rw [Metric.mem_ball']
  exact (ContinuousMap.dist_apply_le_dist t).trans_lt hh

theorem measurable_loop_hit {O : Set Sph} (hO : IsOpen O) :
    MeasurableSet {L : ST3.Loop | (L.trace ∩ O).Nonempty} := (isOpen_loop_hit hO).measurableSet

/-- Two compact sets of the sphere meet if they are met by common small basis sets. -/
theorem compact_meet_iff {A B : Set Sph} (hA : IsCompact A) (hB : IsCompact B) :
    (A ∩ B).Nonempty ↔ ∀ n : ℕ, ∃ k, (∃ c, cb k ⊆ Metric.ball c (1 / ((n : ℝ) + 1))) ∧
      (A ∩ cb k).Nonempty ∧ (B ∩ cb k).Nonempty := by
  constructor
  · rintro ⟨x, hxA, hxB⟩ n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨k, hxk, hk⟩ := cb_exists Metric.isOpen_ball (Metric.mem_ball_self (x := x) hn)
    exact ⟨k, ⟨x, hk⟩, ⟨x, hxA, hxk⟩, ⟨x, hxB, hxk⟩⟩
  · intro h
    by_contra hne
    have hd : Disjoint A B := by
      rw [Set.disjoint_iff_inter_eq_empty]; exact not_nonempty_iff_eq_empty.1 hne
    obtain ⟨δ, hδ, hdi⟩ := hd.exists_thickenings hA hB.isClosed
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨k, ⟨c, hk⟩, ⟨a, haA, hak⟩, ⟨b, hbB, hbk⟩⟩ := h n
    have h1 : c ∈ Metric.thickening δ A :=
      Metric.mem_thickening_iff.2 ⟨a, haA, (Metric.mem_ball'.1 (hk hak)).trans hn⟩
    have h2 : c ∈ Metric.thickening δ B :=
      Metric.mem_thickening_iff.2 ⟨b, hbB, (Metric.mem_ball'.1 (hk hbk)).trans hn⟩
    exact Set.disjoint_left.1 hdi h1 h2

theorem measurable_loops_meet :
    MeasurableSet {p : ST3.Loop × ST3.Loop | (p.1.trace ∩ p.2.trace).Nonempty} := by
  simp only [compact_meet_iff (loop_trace_compact _) (loop_trace_compact _), setOf_forall,
    setOf_exists]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter
    ((measurable_fst (measurable_loop_hit (cb_open k))).inter
      (measurable_snd (measurable_loop_hit (cb_open k))))

theorem measurable_loop_meet_compact {K : Set Sph} (hK : IsCompact K) :
    MeasurableSet {L : ST3.Loop | (L.trace ∩ K).Nonempty} := by
  simp only [compact_meet_iff (loop_trace_compact _) hK, setOf_forall, setOf_exists]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter
    ((measurable_loop_hit (cb_open k)).inter (MeasurableSet.const _))

theorem subset_compl_iff_not_hit {A B : Set Sph} : B ⊆ Aᶜ ↔ ¬ (A ∩ B).Nonempty := by
  rw [Set.subset_compl_iff_disjoint_left, Set.not_nonempty_iff_eq_empty,
    Set.disjoint_iff_inter_eq_empty]

theorem measurable_reach (n k : ℕ) :
    MeasurableSet {p : ST3.Loop × Sph | Reach p.1.traceᶜ p.2 n k} := by
  have h0 (k : ℕ) : MeasurableSet {p : ST3.Loop × Sph | cb k ⊆ p.1.traceᶜ} := by
    simp only [subset_compl_iff_not_hit]
    exact measurable_fst (measurable_loop_hit (cb_open k)).compl
  induction n generalizing k with
  | zero => exact (h0 k).inter (measurable_snd (cb_open k).measurableSet)
  | succ n ih =>
    simp only [Reach, setOf_and, setOf_exists]
    exact (h0 k).inter (MeasurableSet.iUnion fun j => (ih j).inter (MeasurableSet.const _))

theorem measurable_mem_left (y : Sph) : MeasurableSet {W : S10.Wall | y ∈ W.left} := by
  have h : MeasurableSet {p : ST3.Loop × Sph | y ∈ connectedComponentIn p.1.traceᶜ p.2} := by
    simp only [mem_component_iff (loop_trace_compact _).isClosed.isOpen_compl, setOf_exists,
      setOf_and]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k =>
      (measurable_reach n k).inter (MeasurableSet.const _)
  have hW : Measurable fun W : S10.Wall => (W.loop, W.leftPoint) :=
    P206.measurable_wallCode.fst.prodMk P206.measurable_wallCode.snd.fst
  exact hW h

theorem measurable_mem_trace (y : Sph) : MeasurableSet {L : ST3.Loop | y ∈ L.trace} := by
  have h := measurable_loop_meet_compact (isCompact_singleton (x := y))
  simpa only [inter_singleton_nonempty] using h

theorem measurable_wall_loop : Measurable (fun W : S10.Wall => W.loop) := P206.measurable_wallCode.fst

theorem measurable_mem_side (y : Sph) (s : Side) : MeasurableSet {W : S10.Wall | y ∈ W.side s} := by
  cases s
  · exact measurable_mem_left y
  · exact (measurable_wall_loop (measurable_mem_trace y)).compl.inter (measurable_mem_left y).compl

theorem left_open (W : S10.Wall) : IsOpen W.left :=
  (loop_trace_compact _).isClosed.isOpen_compl.connectedComponentIn

theorem right_open (W : S10.Wall) : IsOpen W.right := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have ho : IsOpen W.loop.traceᶜ := (loop_trace_compact _).isClosed.isOpen_compl
  refine Filter.mem_of_superset (ho.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx.1))
    fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hl => hx.2 ?_⟩
  rw [Wall.left, connectedComponentIn_eq hl, ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hx.1

theorem side_open (W : S10.Wall) (s : Side) : IsOpen (W.side s) := by
  cases s
  · exact left_open W
  · exact right_open W

theorem side_subset (W : S10.Wall) (s : Side) : W.side s ⊆ W.loop.traceᶜ := by
  cases s
  · exact connectedComponentIn_subset _ _
  · exact diff_subset

/-- A connected set off the loop lies in a side as soon as one of its points does. -/
theorem connected_subset_side (W : S10.Wall) (s : Side) {A : Set Sph} (hA : IsPreconnected A)
    (ht : A ⊆ W.loop.traceᶜ) {x : Sph} (hx : x ∈ A) (hs : x ∈ W.side s) : A ⊆ W.side s := by
  cases s
  · intro y hy
    change y ∈ connectedComponentIn _ _
    rw [connectedComponentIn_eq hs]
    exact hA.subset_connectedComponentIn hx ht hy
  · intro y hy
    refine ⟨ht hy, fun hl => hs.2 ?_⟩
    change x ∈ connectedComponentIn _ _
    rw [connectedComponentIn_eq hl]
    exact hA.subset_connectedComponentIn hy ht hx

theorem measurable_connected_subset_side {A : Set Sph} (hA : IsPreconnected A) {x : Sph}
    (hx : x ∈ A) (hm : MeasurableSet {L : ST3.Loop | (L.trace ∩ A).Nonempty}) (s : Side) :
    MeasurableSet {W : S10.Wall | A ⊆ W.side s} := by
  have he : {W : S10.Wall | A ⊆ W.side s} =
      {W | ¬ (W.loop.trace ∩ A).Nonempty} ∩ {W | x ∈ W.side s} := by
    ext W
    constructor
    · intro h
      exact ⟨subset_compl_iff_not_hit.1 (h.trans (side_subset W s)), h hx⟩
    · rintro ⟨h1, h2⟩
      exact connected_subset_side W s hA (subset_compl_iff_not_hit.2 h1) hx h2
  rw [he]
  exact (measurable_wall_loop hm).compl.inter (measurable_mem_side x s)

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem points_sideWindow (W : S10.Wall) (s : Side) :
    points (sideWindow W s) = pt ⁻¹' W.side s :=
  ((side_open W s).preimage continuous_pt).interior_eq

theorem measurable_sideWindow (s : Side) : Measurable fun W : S10.Wall => sideWindow W s := by
  rw [MoT.S05M2.measurable_window_iff]
  intro q r hr
  simp only [points_sideWindow, ← image_subset_iff]
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr.le
  exact measurable_connected_subset_side
    ((convex_closedBall _ _).isPreconnected.image _ continuous_pt.continuousOn)
    (mem_image_of_mem _ (Metric.mem_closedBall_self hr'))
    (measurable_loop_meet_compact ((isCompact_closedBall _ _).image continuous_pt)) s

theorem measurable_loop_meet_side (s : Side) :
    MeasurableSet {p : ST3.Loop × S10.Wall | (p.1.trace ∩ p.2.side s).Nonempty} := by
  have he : {p : ST3.Loop × S10.Wall | (p.1.trace ∩ p.2.side s).Nonempty} =
      ⋃ k, {p | (p.1.trace ∩ cb k).Nonempty} ∩ {p | cb k ⊆ p.2.side s} := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨x, hx, hs⟩
      obtain ⟨k, hxk, hk⟩ := cb_exists (side_open p.2 s) hs
      exact ⟨k, ⟨x, hx, hxk⟩, hk⟩
    · rintro ⟨k, ⟨x, hx, hxk⟩, hk⟩
      exact ⟨x, hx, hk hxk⟩
  rw [he]
  exact MeasurableSet.iUnion fun k => (measurable_fst (measurable_loop_hit (cb_open k))).inter
    (measurable_snd (measurable_connected_subset_side (cb_conn k) (cbPoint_mem k)
      (measurable_loop_hit (cb_open k)) s))

end CriticalFK.P223
