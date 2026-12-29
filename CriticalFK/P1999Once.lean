import CriticalFK.P1999Faith
import CriticalFK.P1999Defs
import CriticalFK.P1589Tree

/-! P1999: below a cap, a caller never has two equal children (`once_cap`); so `P1948.Out` names one step. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open I01 S03 S08 P656 P659

variable {k : ℕ} {x : FiniteSample k}

/-- Two different disks: no common dart, and different points. -/
def Differ (C D : EmbeddedDisk (ST1.representative x.1.1)) : Prop :=
  Disjoint (P913.rg C) (P913.rg D) ∧ (C.filling.1 = 0 → D.filling.1 = 0 → C.point ≠ D.point)

theorem Differ.ne {C D : EmbeddedDisk (ST1.representative x.1.1)} (h : Differ C D) : C ≠ D := by
  rintro rfl
  rcases Nat.eq_zero_or_pos C.filling.1 with h0 | h0
  · exact h.2 h0 h0 rfl
  · obtain ⟨a, -⟩ := P487.bd_exists C.filling.2 h0 0
    exact disjoint_left.1 h.1 ⟨a, rfl⟩ ⟨a, rfl⟩

theorem trace_points (fuel : ℕ) {z : PeelState (ST1.representative x.1.1)} (hz : Faith z.disk) (hl : Located z.disk) :
    (∀ a ∈ peelTrace x fuel z, Faith a.child ∧ Faith a.after.disk ∧
      (a.child.filling.1 = 0 → ∃ d, a.child.point = sideOrigin _ (z.disk.dart d))) ∧
    (peelTrace x fuel z).Pairwise fun a b => a.child.filling.1 = 0 → b.child.filling.1 = 0 → a.child.point ≠ b.child.point := by
  induction fuel generalizing z with
  | zero => simp [peelTrace]
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn]
    | some b =>
      have hb := nextPeel_some hn
      have hs := event_sep hz hl hb
      obtain ⟨i1, i2⟩ := ih hs.rest (event_located hl hb).2
      obtain ⟨-, ⟨g, -, hg⟩⟩ := event_sub hb
      simp only [peelTrace, hn, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
      refine ⟨⟨⟨hs.child, hs.rest, hs.at_⟩, fun a ha => ⟨(i1 a ha).1, (i1 a ha).2.1, fun h0 => ?_⟩⟩, fun a ha h0 h1 he => ?_, i2⟩
      · obtain ⟨d, hd⟩ := (i1 a ha).2.2 h0
        exact ⟨_, by rw [hd, hg]⟩
      · obtain ⟨d, hd⟩ := (i1 a ha).2.2 h1
        exact hs.off h0 d (hd.symm.trans he.symm)

variable {c : FanCaller (ST1.representative x.1.1)}

theorem caller_points (hz : Faith c.disk) (hl : Located c.disk) :
    (∀ a ∈ callerTrace x c, Faith a.child ∧ Faith a.after.disk) ∧
    (callerTrace x c).Pairwise fun a b => a.child.filling.1 = 0 → b.child.filling.1 = 0 → a.child.point ≠ b.child.point := by
  unfold callerTrace
  cases c.target x with
  | none => simp
  | some t =>
    obtain ⟨h1, h2⟩ := trace_points (x := x) (6 * (k+1) + 1) (z := ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩) hz hl
    exact ⟨fun a ha => ⟨(h1 a ha).1, (h1 a ha).2.1⟩, h2⟩

theorem terminal_shape {e : FanCaller (ST1.representative x.1.1)} (he : terminalCaller x c = some e) :
    0 < e.disk.filling.1 ∧ (e.disk = c.disk ∨ ∃ a ∈ callerTrace x c, e.disk = a.after.disk) := by
  have pos : ∀ (D : EmbeddedDisk (ST1.representative x.1.1)) (p : ℕ → Prop) [DecidablePred p], ¬ c.eligible.filter (fun u => p u ∧ u ∈ D.boundary) = [] →
      0 < D.filling.1 := fun D p _ h => by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ h
    simp only [List.mem_filter, decide_eq_true_eq] at hu
    rw [← boundary_length D]
    exact List.length_pos_of_mem hu.2.2
  unfold terminalCaller at he
  cases ht : c.target x with
  | none => simp [ht] at he
  | some t =>
    simp only [ht, bind, Option.bind] at he
    cases hl : (callerTrace x c).getLast? with
    | none =>
      simp only [hl, Option.map_none, Option.getD_none] at he
      split_ifs at he with h0
      cases he
      exact ⟨pos _ _ h0, .inl rfl⟩
    | some a =>
      simp only [hl, Option.map_some, Option.getD_some] at he
      split_ifs at he with h0
      cases he
      exact ⟨pos _ _ h0, .inr ⟨a, last_event hl, rfl⟩⟩

theorem raw_perm : (callerChildren x c).Perm (rawChildren x c) := List.mergeSort_perm _ _

/-- The children of a caller are different. -/
theorem raw_differ (hz : Faith c.disk) (hl : Located c.disk) : (rawChildren x c).Pairwise fun u v => Differ u.disk v.disk := by
  have h1 : (rawChildren x c).Pairwise P913.Apart :=
    (raw_perm.pairwise_iff (fun h => Disjoint.symm h)).1 (P913.children_split c).1
  have h2 : (rawChildren x c).Pairwise fun u v => u.disk.filling.1 = 0 → v.disk.filling.1 = 0 → u.disk.point ≠ v.disk.point := by
    unfold rawChildren
    rw [List.pairwise_append]
    refine ⟨?_, ?_, fun u _ v hv _ h0 => ?_⟩
    · rw [List.pairwise_map]
      refine (caller_points hz hl).2.imp fun {a b} h => ?_
      rw [P505.detachedCaller_disk, P505.detachedCaller_disk]; exact h
    · cases terminalCaller x c <;> simp
    · have := (terminal_shape (Option.mem_toList.1 hv)).1
      omega
  exact h1.and h2

theorem raw_nodup (hz : Faith c.disk) (hl : Located c.disk) : (rawChildren x c).Nodup :=
  (raw_differ hz hl).imp fun h he => h.ne (by rw [he])

theorem child_faith (hz : Faith c.disk) (hl : Located c.disk) {e : FanCaller (ST1.representative x.1.1)} (he : e ∈ callerChildren x c) : Faith e.disk := by
  have he := raw_perm.mem_iff.1 he
  rcases List.mem_append.1 he with h | h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    rw [P505.detachedCaller_disk]; exact ((caller_points hz hl).1 a ha).1
  · rcases (terminal_shape (Option.mem_toList.1 h)).2 with h1 | ⟨a, ha, h1⟩
    · rw [h1]; exact hz
    · rw [h1]; exact ((caller_points hz hl).1 a ha).2

/-- **Different steps give different children.** -/
theorem once_of (hz : Faith c.disk) (hl : Located c.disk) : Once x c := by
  intro a
  induction a generalizing c with
  | nil => intro e he; cases he; exact raw_nodup hz hl
  | cons i a ih =>
    intro e he
    simp only [descendCaller, Option.bind_eq_some_iff] at he
    obtain ⟨d, hd, he⟩ := he
    have hm := List.mem_of_getElem? hd
    exact ih (child_faith hz hl hm) (child_located hl hm) e he

theorem once_cap {p : ℕ} {D : Disk p} {J : JoinedDisk p D} (h : J.Exact) (s : Seeds) : Once (J.sample,s) (capCaller J s) :=
  once_of (faith_cap h) (cap_located (D := ⟨p,D⟩) h)
end CriticalFK.P1999
