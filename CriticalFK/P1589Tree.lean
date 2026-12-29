import CriticalFK.P1589Rel

/-! P1589: the relation passes to all children, so the two trees are equal, node by node (missing nodes and point disks
included). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1589
open I01 S03 S08 S48 P656 P659

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y} {twist : Bool}
  {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)}

theorem face_direction {z : PeelState (ST1.representative x.1.1)} (hz : Located z.disk)
    {a : PeelEvent (ST1.representative x.1.1)} (ha : IsPeelEvent x z a)
    {s : F14.Side} {runs : List ℕ} (hs : a.step = .face s runs) :
    s = if physicalDirection x a.child.outerFlag then .right else .left := by
  rcases Nat.eq_zero_or_pos a.child.filling.1 with hp | hp
  · have hm := ha.2.2.2.2
    rw [hs] at hm
    cases hi : a.instruction with
    | bridge s j paired => rw [hi] at hm; cases hm
    | face s' degree replacement coincide =>
      rw [hi] at hm
      exact face_point_direction hz ha.1 (event_placed hz.toPlaced ha).2 hp hm.2.2.1
  · exact event_face_direction hz ha hs hp

theorem detached_dir (hc : Located c.disk) (hd : Located d.disk)
    {a : PeelEvent (ST1.representative x.1.1)} {b : PeelEvent (ST1.representative y.1.1)}
    (ha : a ∈ callerTrace x c) (hb : b ∈ callerTrace y d) (he : EventRel S twist a b) :
    callerDirection x (detachedCaller x c a) = callerDirection y (detachedCaller y d b) := by
  cases hs : a.step with
  | bridge s j =>
    simp only [detachedCaller, ← he.1, hs]
    split_ifs <;> rfl
  | face s runs =>
    obtain ⟨z, hz, hza⟩ := caller_event_located hc ha
    obtain ⟨z', hz', hzb⟩ := caller_event_located hd hb
    have h1 := face_direction hz hza hs
    have h2 := face_direction hz' hzb (he.1.symm.trans hs)
    have hdir : physicalDirection x a.child.outerFlag = physicalDirection y b.child.outerFlag := by
      cases h1' : physicalDirection x a.child.outerFlag <;>
        cases h2' : physicalDirection y b.child.outerFlag <;> simp_all
    simpa only [detachedCaller, ← he.1, hs, freshCaller, callerDirection, Bool.true_and] using hdir

theorem fresh_targetAt_zero {D : EmbeddedDisk (ST1.representative x.1.1)} (hp : D.filling.1 = 0) (pos : Bool) (j : ℕ) :
    (freshCaller x D pos).targetAt x j = none := by
  have hb : D.boundary = [] := List.length_eq_zero_iff.mp ((boundary_length D).trans hp)
  simp [FanCaller.targetAt, freshCaller, hb, cyclicSlot]

/-- Two fresh callers of the same disk. -/
theorem fresh_rel (hM : Marked S twist) {D : EmbeddedDisk (ST1.representative x.1.1)}
    {E : EmbeddedDisk (ST1.representative y.1.1)} (h : DiskRel S.rel D E) (hb : E.blue = (twist ^^ D.blue)) (pos : Bool)
    (hdir : callerDirection x (freshCaller x D pos) = callerDirection y (freshCaller y E pos)) :
    Rel S twist (freshCaller x D pos) (freshCaller y E pos) := by
  have hr := fresh_related hM h hb pos
  refine ⟨h, hb, hr.source, rfl, rfl, hdir, fun t => ?_, fun j => ?_, fun hp _ => (hM.seeds D E h hb hp).1⟩
  · rw [hr.eligible]; simp
  · rcases Nat.eq_zero_or_pos D.filling.1 with hp | hp
    · left
      rw [fresh_targetAt_zero hp, fresh_targetAt_zero (D := E) (hr.per.trans hp)]
      rfl
    · exact .inl (hr.targetAt hp j)

theorem filter_nil (h : Rel S twist c d) {D : EmbeddedDisk (ST1.representative x.1.1)}
    {E : EmbeddedDisk (ST1.representative y.1.1)} (hD : DiskRel S.rel D E) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ t, q (S.names t) ↔ p t) :
    (∀ t, S.names t ∈ d.eligible.filter (fun v => q v ∧ v ∈ E.boundary) ↔ t ∈ c.eligible.filter (fun v => p v ∧ v ∈ D.boundary)) ∧
    (d.eligible.filter (fun v => q v ∧ v ∈ E.boundary) = [] ↔ c.eligible.filter (fun v => p v ∧ v ∈ D.boundary) = []) := by
  have h1 : ∀ t, S.names t ∈ d.eligible.filter (fun v => q v ∧ v ∈ E.boundary) ↔
      t ∈ c.eligible.filter (fun v => p v ∧ v ∈ D.boundary) := by
    intro t
    rw [List.mem_filter, List.mem_filter, h.elig, hD.boundary S.number]
    simp [hpq]
  refine ⟨h1, ?_⟩
  rw [List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h2 t ht; exact h2 _ ((h1 t).2 ht)
  · intro h2 t ht
    obtain ⟨u, rfl⟩ := S.names.surjective t
    exact h2 u ((h1 u).1 ht)

theorem detached_rel (hM : Marked S twist) (h : Rel S twist c d) (hc : Good x c) (hd : Good y d)
    {a : PeelEvent (ST1.representative x.1.1)} {b : PeelEvent (ST1.representative y.1.1)}
    (ha : a ∈ callerTrace x c) (hb : b ∈ callerTrace y d) (he : EventRel S twist a b) :
    Rel S twist (detachedCaller x c a) (detachedCaller y d b) := by
  have hdir := detached_dir hc.2 hd.2 ha hb he
  cases hs : a.step with
  | face s runs =>
    simp only [detachedCaller, ← he.1, hs] at hdir ⊢
    exact fresh_rel hM he.2.1 he.2.2.2.1 true hdir
  | bridge s j =>
    obtain ⟨h1, h2⟩ := filter_nil h he.2.1 (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
    simp only [true_and] at h1 h2
    simp only [detachedCaller, ← he.1, hs, h2] at hdir ⊢
    split_ifs at hdir ⊢ with hz
    · exact fresh_rel hM he.2.1 he.2.2.2.1 false hdir
    · exact ⟨he.2.1, he.2.2.2.1, rfl, rfl, rfl, hdir, h1,
        fun j => (h.lab j).below (event_below ha).1 (event_below hb).1, fun _ hf => by cases hf⟩

theorem continuation_rel (h : Rel S twist c d) {D : EmbeddedDisk (ST1.representative x.1.1)}
    {E : EmbeddedDisk (ST1.representative y.1.1)} (hDE : DiskRel S.rel D E)
    (hb : E.blue = (twist ^^ D.blue)) (hD : Below D c.disk) (hE : Below E d.disk) (t u : ℕ) :
    Option.Rel (Rel S twist)
      (if c.eligible.filter (fun v => v ≠ t ∧ v ∈ D.boundary) = [] then none else
        some ⟨D, c.poolKey, c.originalRim, c.eligible.filter (fun v => v ≠ t ∧ v ∈ D.boundary),
          D.boundary.idxOf u, false, false⟩)
      (if d.eligible.filter (fun v => v ≠ S.names t ∧ v ∈ E.boundary) = [] then none else
        some ⟨E, d.poolKey, d.originalRim, d.eligible.filter (fun v => v ≠ S.names t ∧ v ∈ E.boundary),
          E.boundary.idxOf (S.names u), false, false⟩) := by
  obtain ⟨h1, h2⟩ := filter_nil h hDE (fun v => v ≠ t) (fun v => v ≠ S.names t) (fun v => by simp)
  by_cases hz : c.eligible.filter (fun v => v ≠ t ∧ v ∈ D.boundary) = []
  · rw [ite_eq_left hz, ite_eq_left (h2.2 hz)]; exact .none
  · rw [ite_eq_right hz, ite_eq_right (fun e => hz (h2.1 e))]
    refine .some ⟨hDE, hb, ?_, rfl, rfl, rfl, h1, fun j => (h.lab j).below hD hE, fun _ hf => by cases hf⟩
    dsimp only
    rw [hDE.boundary S.number, idxOf_map_perm]

theorem terminal_rel (h : Rel S twist c d) (hc : Good x c) (hd : Good y d) :
    Option.Rel (Rel S twist) (terminalCaller x c) (terminalCaller y d) := by
  have hlast := forall₂_last (h.trace hc hd)
  unfold terminalCaller
  rw [h.target hc.1 hd.1]
  cases ht : c.target x with
  | none => exact .none
  | some t =>
    have hp : 0 < c.disk.filling.1 := by have := target_perimeter hc.1 (by simp [ht]); omega
    simp only [Option.map_some, bind, Option.bind]
    cases hl : (callerTrace x c).getLast? with
    | none =>
      cases hl' : (callerTrace y d).getLast? with
      | none =>
        simp only [Option.map_none, Option.getD_none]
        rw [h.active hc.1 hp]
        exact continuation_rel h h.disks h.blue (.refl _) (.refl _) t c.active
      | some b => rw [hl, hl'] at hlast; cases hlast
    | some a =>
      cases hl' : (callerTrace y d).getLast? with
      | none => rw [hl, hl'] at hlast; cases hlast
      | some b =>
        rw [hl, hl'] at hlast
        cases hlast with
        | some he =>
          simp only [Option.map_some, Option.getD_some]
          have ha : b.after.frame.active = S.names a.after.frame.active := by rw [he.2.2.1.2]; rfl
          rw [ha]
          exact continuation_rel h he.2.2.1.1 he.2.2.2.2 (event_below (last_event hl)).2 (event_below (last_event hl')).2
            t a.after.frame.active

theorem children_rel (hM : Marked S twist) (h : Rel S twist c d) (hc : Good x c) (hd : Good y d) :
    List.Forall₂ (Rel S twist) (callerChildren x c) (callerChildren y d) := by
  have ht : List.Forall₂ (Rel S twist) ((callerTrace x c).map (detachedCaller x c))
      ((callerTrace y d).map (detachedCaller y d)) :=
    forall₂_map (forall₂_members (h.trace hc hd)) _ _ (fun _ _ he => detached_rel hM h hc hd he.1 he.2.1 he.2.2)
  apply forall₂_sort (forall₂_append ht (option_rel_list (terminal_rel h hc hd)))
  intro a b a' b' hab hab'
  simp only [hab.per, hab'.per]

theorem Good.child (hc : Good x c) {e : FanCaller (ST1.representative x.1.1)} (he : e ∈ callerChildren x c) : Good x e :=
  ⟨child_valid hc.1 he, child_located hc.2 he⟩

/-- Same caller, same tree. -/
theorem tree_eq (hM : Marked S twist) (h : Rel S twist c d) (hc : Good x c) (hd : Good y d) (a : List ℕ) (b : ℕ)
    (P unit : ℝ) : (descendCaller x c a).map (fun e => callerNode x e b P unit) =
      (descendCaller y d a).map (fun e => callerNode y e b P unit) := by
  induction a generalizing c d with
  | nil => simp only [descendCaller, Option.map_some, h.node hc hd]
  | cons i a ih =>
    have hr := forall₂_get (forall₂_members (children_rel hM h hc hd)) i
    simp only [descendCaller]
    cases h1 : (callerChildren x c)[i]? with
    | none =>
      cases h2 : (callerChildren y d)[i]? with
      | none => rfl
      | some f => rw [h1, h2] at hr; cases hr
    | some e =>
      cases h2 : (callerChildren y d)[i]? with
      | none => rw [h1, h2] at hr; cases hr
      | some f =>
        rw [h1, h2] at hr
        cases hr with
        | some hr => exact ih hr.2.2 (hc.child hr.1) (hd.child hr.2.1)

end CriticalFK.P1589
