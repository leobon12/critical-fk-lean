import CriticalFK.P843
import CriticalFK.P799Boundary
import CriticalFK.P910Walk

/-! P1232: a boundary slot of the root which lies on the boundary of a caller below a child lies on the boundary of this child. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1232
open I01 S03 S48 P490 P656 P659 P799

variable {k : ℕ} {x : FiniteSample k}

/-- The old slots of `E` are slots of `D`, and they are on the boundary of `E`. -/
def Keep (L : List ℕ) (D E : EmbeddedDisk (ST1.representative x.1.1)) : Prop :=
  OldBoundary L E ∧ ∀ t ∈ L, t ∈ E.boundary → t ∈ D.boundary

theorem mem_of_slot {D : EmbeddedDisk (ST1.representative x.1.1)} {a : DiskDart D.filling.2} (h : Slot D.filling.2 a) :
    sideNumber (D.dart a) ∈ D.boundary := by
  obtain ⟨m, hm⟩ := h
  have hp : 0 < D.filling.1 := P490.pos_of_dart a
  rw [boundary_mem]
  refine ⟨m % D.filling.1, Nat.mod_lt _ hp, a, ?_, rfl⟩
  rw [← hm]
  exact P160.boundary_mod _ _

theorem old_self (c : FanCaller (ST1.representative x.1.1)) (hc : Function.Injective c.disk.dart) : OldBoundary c.disk.boundary c.disk := by
  intro a ha
  obtain ⟨i, -, d, hd, he⟩ := (boundary_mem _).1 ha
  exact ⟨i, by rw [hd]; exact congrArg some (hc (sideNumber_injective he))⟩

theorem keep_sub {L : List ℕ} {D E C : EmbeddedDisk (ST1.representative x.1.1)} (h : Keep L D E)
    {f : DiskDart C.filling.2 → DiskDart E.filling.2} (hf : Sub E.filling ⟨C.filling, f⟩) (he : ∀ a, C.dart a = E.dart (f a)) :
    Keep L D C := by
  refine ⟨oldBoundary_sub h.1 hf he, fun t ht hb => h.2 t ht ?_⟩
  obtain ⟨i, -, d, -, rfl⟩ := (boundary_mem _).1 hb
  rw [he] at ht ⊢
  exact mem_of_slot (h.1 _ ht)

theorem keep_trace {L : List ℕ} {D : EmbeddedDisk (ST1.representative x.1.1)} : ∀ (fuel : ℕ) {z : PeelState (ST1.representative x.1.1)} {a},
    Keep L D z.disk → a ∈ peelTrace x fuel z → Keep L D a.child ∧ Keep L D a.after.disk := by
  intro fuel
  induction fuel with
  | zero => intro z a _ ha; simp [peelTrace] at ha
  | succ fuel ih =>
    intro z a h ha
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at ha
    | some b =>
      obtain ⟨⟨f, hf, e⟩, ⟨g, hg, e'⟩⟩ := event_sub (nextPeel_some hn)
      simp only [peelTrace, hn, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨keep_sub h hf e, keep_sub h hg e'⟩
      · exact ih (keep_sub h hg e') ha

theorem keep_caller {L : List ℕ} {D : EmbeddedDisk (ST1.representative x.1.1)} {c : FanCaller (ST1.representative x.1.1)} {a}
    (h : Keep L D c.disk) (ha : a ∈ callerTrace x c) : Keep L D a.child ∧ Keep L D a.after.disk := by
  unfold callerTrace at ha
  cases ht : c.target x with
  | none => simp [ht] at ha
  | some t => rw [ht] at ha; exact keep_trace _ h ha

theorem keep_child {L : List ℕ} {D : EmbeddedDisk (ST1.representative x.1.1)} {c e : FanCaller (ST1.representative x.1.1)}
    (h : Keep L D c.disk) (he : e ∈ callerChildren x c) : Keep L D e.disk := by
  simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map, Option.mem_toList] at he
  rcases he with ⟨a, ha, rfl⟩ | he
  · rw [P910.detached_disk]; exact (keep_caller h ha).1
  · unfold terminalCaller at he
    cases ht : c.target x with
    | none => simp [ht] at he
    | some t =>
      simp only [ht, bind, Option.bind] at he
      cases hl : (callerTrace x c).getLast? with
      | none =>
        simp only [hl, Option.map_none, Option.getD_none] at he
        split_ifs at he; cases he; exact h
      | some a =>
        simp only [hl, Option.map_some, Option.getD_some] at he
        split_ifs at he; cases he
        exact (keep_caller h (List.mem_of_getLast? hl)).2

theorem keep_descend {L : List ℕ} {D : EmbeddedDisk (ST1.representative x.1.1)} : ∀ (b : List ℕ) {c e : FanCaller (ST1.representative x.1.1)},
    Keep L D c.disk → descendCaller x c b = some e → Keep L D e.disk
  | [], _, _, h, he => by cases he; exact h
  | i :: b, c, e, h, he => by
    simp only [descendCaller, Option.bind_eq_some_iff] at he
    obtain ⟨d, hd, he⟩ := he
    exact keep_descend b (keep_child h (List.mem_of_getElem? hd)) he

/-- **Old slots below a child.** -/
theorem old_below {c e : FanCaller (ST1.representative x.1.1)} (hc : Function.Injective c.disk.dart) {ev} (hev : ev ∈ callerTrace x c)
    {b : List ℕ} (he : descendCaller x (detachedCaller x c ev) b = some e) {t : ℕ} (ht : t ∈ c.disk.boundary) (hb : t ∈ e.disk.boundary) :
    t ∈ ev.child.boundary := by
  have h1 : Keep c.disk.boundary c.disk c.disk := ⟨old_self c hc, fun _ h _ => h⟩
  have h2 : Keep c.disk.boundary ev.child (detachedCaller x c ev).disk := by
    rw [P910.detached_disk]; exact ⟨(keep_caller h1 hev).1.1, fun _ _ h => h⟩
  exact (keep_descend b h2 he).2 t ht hb

end CriticalFK.P1232
#print axioms CriticalFK.P1232.old_below
