import CriticalFK.P1121Tree
import CriticalFK.P1121Meas
import CriticalFK.P1121Geom
import CriticalFK.P209Limit

/-! The tree of a pulled window: one sample, then almost every sample. An unbounded side of a
wall contains the pole. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Bornology
open scoped Classical
namespace CriticalFK.P1121
open S10 P801 P1013

variable {p q : ℂ}

section
variable {D : Window} {c : ℝ} {k : Fld D} {E : JordanHierarchy}
  (hE : RealizesHierarchy (diskHierarchy D c k) E)
include hE

theorem act_iff (s : Address) : E.tree.active s ↔ P38.ActiveNode D c k s :=
  (P1076.realizes_active hE s).trans (P38.s43_activeNode D c k s)

theorem dom_eq {s : Address} (hs : E.tree.active s) :
    points (P38.nodeState D c k s).1 = pt ⁻¹' E.tree.domain s := by
  rw [← P38.s43_nodeState]; exact hE.2.1 s hs

/-- The puncture lies in a cell or away from its closure. -/
theorem in_or_off (h0 : q ∈ D)
    (hpt : ∀ s, P38.ActiveNode D c k s → q ∈ points (P38.nodeState D c k s).1 →
      ∃ i, P38.ActiveNode D c k (i :: s) ∧ q ∈ points (P38.nodeState D c k (i :: s)).1)
    (s : Address) (hs : E.tree.active s) :
    pt q ∈ E.tree.domain s ∨ pt q ∉ closure (E.tree.domain s) := by
  induction s with
  | nil => exact Or.inl ((dom_eq hE hs).subset h0)
  | cons i s ih =>
    have hp := E.tree.parent_active i s hs
    rcases ih hp with h | h
    · obtain ⟨j, hj, hqj⟩ := hpt s ((act_iff hE s).1 hp) ((dom_eq hE hp).symm.subset h)
      have hj' := (act_iff hE _).2 hj
      have h1 : pt q ∈ E.tree.domain (j :: s) := (dom_eq hE hj').subset hqj
      by_cases e : i = j
      · subst e; exact Or.inl h1
      · exact Or.inr fun h2 => (E.tree.siblings s i j hs hj' e).le_bot ⟨h2, subset_closure h1⟩
    · exact Or.inr fun h2 => h (subset_closure (E.tree.child_closure i s hs h2))

theorem off_front (h0 : q ∈ D)
    (hpt : ∀ s, P38.ActiveNode D c k s → q ∈ points (P38.nodeState D c k s).1 →
      ∃ i, P38.ActiveNode D c k (i :: s) ∧ q ∈ points (P38.nodeState D c k (i :: s)).1)
    (s : Address) (hs : P38.ActiveNode D c k s) :
    q ∉ frontier (points (P38.nodeState D c k s).1) := by
  have ha := (act_iff hE s).2 hs
  intro hf
  rw [show frontier (points (P38.nodeState D c k s).1) = _ from
    (P38.nodeState D c k s).1.isOpen.frontier_eq] at hf
  rcases in_or_off hE h0 hpt s ha with h | h
  · exact hf.2 ((dom_eq hE ha).symm.subset h)
  · have h1 := hf.1
    change q ∈ closure (points (P38.nodeState D c k s).1) at h1
    rw [dom_eq hE ha] at h1
    exact h (OnePoint.continuous_coe.closure_preimage_subset _ h1)

/-- **One sample.** -/
theorem realize (hr : ∀ n, rationalPoint n ≠ q) (h0 : q ∈ D)
    (hroot : E.tree.domain [] = onSphere D) (hreg : TreeRegular E)
    (hpt : ∀ s, P38.ActiveNode D c k s → q ∈ points (P38.nodeState D c k s).1 →
      ∃ i, P38.ActiveNode D c k (i :: s) ∧ q ∈ points (P38.nodeState D c k (i :: s)).1)
    (hok : ∀ s, P38.ActiveNode D c k s → Ok p q (P38.nodeState D c k s).1 (P38.nodeState D c k s).2
      (restrictField (P38.nodeState D c k s).1 k)) :
    ∃ E' : JordanHierarchy, E'.tree.domain [] = M p q ⁻¹' onSphere D ∧
      RealizesHierarchy (diskHierarchy (pull p q D) c (fl p q D k)) E' ∧ TreeRegular E' := by
  have hk : ∀ s, P38.ActiveNode D c k s → Same (pull p q (P38.nodeState D c k s).1)
      (src p q (P38.nodeState D c k s).1 (P38.nodeState D c k s).2
        (restrictField (P38.nodeState D c k s).1 k))
      (tgt p q (P38.nodeState D c k s).1 (P38.nodeLayer D c k s)) :=
    fun s hs => hok s hs (off_front hE h0 hpt s hs)
  have hst := tree_states hr hk
  have R : Ren E (P38.ActiveNode (pull p q D) c (fl p q D k)) (tau p q D c k)
      (fun s => J p q D c k (tau p q D c k s)) :=
    { root := trivial
      par := fun _ _ h => h.1
      nil := P38.treeReindex_eq_nil_iff _
      cons := fun _ _ => rfl
      act := fun s hs => (act_iff hE _).2 (hst s hs).1
      bij := fun s hs => by
        have h := tree_children hr hk s hs
        have e1 : {i | P38.ActiveNode (pull p q D) c (fl p q D k) (i :: s)} =
            {i | CellIndex (P38.nodeState (pull p q D) c (fl p q D k) s).1
              (P38.nodeLayer (pull p q D) c (fl p q D k) s) i} :=
          Set.ext fun i => ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
        have e2 : {j | E.tree.active (j :: tau p q D c k s)} =
            {i | CellIndex (P38.nodeState D c k (tau p q D c k s)).1
              (P38.nodeLayer D c k (tau p q D c k s)) i} :=
          Set.ext fun i => (act_iff hE _).trans ⟨fun h => h.2, fun h => ⟨(hst s hs).1, h⟩⟩
        rw [e1, e2]; exact h
      inj := tau_inj hr hk }
  have hpole : ∀ s, E.tree.active s → pole ∉ E.tree.domain s := fun s hs h => by
    have h1 := E.tree.domain_suffix s [] (by rwa [List.append_nil])
    rw [List.append_nil, hroot] at h1
    exact P201.pole_onSphere D (h1 h)
  have hj : ∀ s, s ≠ [] → E.tree.active s → JordanDisk (M p q ⁻¹' E.tree.domain s) :=
    fun s hs ha => jordan_pre p q (E.jordan s hs ha) (hpole s ha)
  refine ⟨moved R (M p q) hj, ?_, ⟨fun s => ?_, fun s hs => ?_, fun s hs => ?_⟩,
    moved_regular R (M p q) hj (null_pre p q) hreg⟩
  · show M p q ⁻¹' E.tree.domain [] = _
    rw [hroot]
  · show P38.ActiveNode (pull p q D) c (fl p q D k) s ↔
      decide (S43.ActiveNode (pull p q D) c (fl p q D k) s) = true
    rw [decide_eq_true_eq, P38.s43_activeNode]
  · show points (S43.nodeState (pull p q D) c (fl p q D k) s).1 =
      pt ⁻¹' (M p q ⁻¹' E.tree.domain (tau p q D c k s))
    have ha := R.act s hs
    rw [P38.s43_nodeState, (hst s hs).2]
    ext z
    rw [mem_pull]
    show _ ↔ M p q (pt z) ∈ E.tree.domain (tau p q D c k s)
    generalize M p q (pt z) = x
    induction x using OnePoint.rec with
    | infty => exact iff_of_false (P201.pole_onSphere _) (hpole _ ha)
    | coe w =>
      refine P201.mem_onSphere.trans ?_
      rw [dom_eq hE ha]; rfl
  · show E.height (tau p q D c k s) = (S43.nodeState (pull p q D) c (fl p q D k) s).2
    rw [P38.s43_nodeState, (hst s hs).2, hE.2.2 _ (R.act s hs)]
    show (S43.nodeState D c k (tau p q D c k s)).2 = (P38.nodeState D c k (tau p q D c k s)).2
    rw [P38.s43_nodeState]

end

/-- The tree of a pulled window which contains the pole. -/
theorem ae_pull (hF : S43.U6_1a) (hB : BoundaryComparison) (hr : ∀ n, rationalPoint n ≠ q)
    {D : Window} (hD : S43.BoundedDisk D) (h0 : q ∈ D) (c : ℝ) {U : Window} (hU : U = pull p q D)
    {S : Set Sph} (hS : S = M p q ⁻¹' onSphere D) :
    ∀ᵐ l ∂gffLaw U (fun _ => c), ∃ E : JordanHierarchy, E.tree.domain [] = S ∧
      RealizesHierarchy (diskHierarchy U c l) E ∧ TreeRegular E := by
  subst hU hS
  have P := punct p q hD h0 hr
  have hd := pull_dirichlet p q hD h0 hr
  obtain ⟨T, hT, hTk⟩ := P201.exists_inv P c
  have h1 := P201.pull_ae P hd hT hTk ((P1076.ae_disk_regular hF hB hD c).and
    ((P38.ae_point_child_at_every_node hF.1 hD c q).and (ae_ok (p := p) hF hr hD c)))
  filter_upwards [h1, (P201.inv_ae P hd hT hTk).1] with l ⟨⟨E, h2, h3, h4⟩, h5, h6⟩ hl
  have h7 := realize h3 hr h0 h2 h4 h5 h6
  rwa [show fl p q D (T l) = l from hl] at h7

/-- An unbounded side contains the pole. -/
theorem pole_side {W : S10.Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) {s : Side}
    (hu : ¬ IsBounded (points (sideWindow W s))) : pole ∈ W.side s := by
  have ho : IsOpen (connectedComponentIn W.loop.traceᶜ pole) :=
    (P209.isClosed_trace W.loop).isOpen_compl.connectedComponentIn
  have hm : pole ∈ connectedComponentIn W.loop.traceᶜ pole := mem_connectedComponentIn hp
  obtain ⟨n, hn⟩ := P209.exists_far ho hm
  obtain ⟨w, hw, hwn⟩ : ∃ w ∈ points (sideWindow W s), (n : ℝ) ≤ ‖w‖ := by
    by_contra hc
    push Not at hc
    exact hu ((Metric.isBounded_ball (x := (0 : ℂ)) (r := n)).subset fun w hw =>
      mem_ball_zero_iff.2 (hc w hw))
  rw [P209.points_sideWindow hW s] at hw
  exact P209.conn_side isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    (hn hwn) hw hm

end CriticalFK.P1121
