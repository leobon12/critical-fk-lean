import CriticalFK.P656Trace
import CriticalFK.P656Slots
import CriticalFK.P656Boundary
import CriticalFK.P656Callers
import CriticalFK.P656Initial

/-! P956: the pieces cut off by one trace have disjoint boundaries and miss the active
slot and the target; the trace reads only the signs of the loops. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P956
open I01 S03 P656

def nums {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) : Set ℕ :=
  range fun a => sideNumber (D.dart a)

theorem boundary_nums {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} {v : ℕ}
    (h : v ∈ D.boundary) : v ∈ nums D := by
  obtain ⟨_, _, d, _, h⟩ := (boundary_mem D).1 h
  exact ⟨d, h⟩

variable {k : ℕ} {x : FiniteSample k}

theorem sep_of {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} (hz : Function.Injective z.disk.dart)
    {α : Type} (e : α ≃ DiskDart z.disk.filling.2) (root : α)
    (hr : sideNumber (z.disk.dart (e root)) = z.frame.active) {C D : EmbeddedDisk M}
    (f : DiskDart C.filling.2 → α) (g : DiskDart D.filling.2 → α)
    (hf : ∀ a, C.dart a = z.disk.dart (e (f a))) (hg : ∀ a, D.dart a = z.disk.dart (e (g a)))
    (h1 : ∀ a b, f a ≠ g b) (h2 : ∀ a, f a ≠ root) (h3 : ∀ a, g a ≠ root) :
    (∀ v ∈ nums C, v ∈ nums z.disk ∧ v ∉ nums D ∧ v ≠ z.frame.active) ∧
      ∀ v ∈ nums D, v ∈ nums z.disk ∧ v ≠ z.frame.active := by
  have hi : ∀ a b, sideNumber (z.disk.dart (e a)) = sideNumber (z.disk.dart (e b)) → a = b :=
    fun a b h => e.injective (hz (sideNumber_injective h))
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    simp only [hf]
    refine ⟨⟨_, rfl⟩, ?_, fun h => h2 a (hi _ _ (h.trans hr.symm))⟩
    rintro ⟨b, hb⟩
    simp only [hg] at hb
    exact h1 a b (hi _ _ hb.symm)
  · rintro _ ⟨a, rfl⟩
    simp only [hg]
    exact ⟨⟨_, rfl⟩, fun h => h3 a (hi _ _ (h.trans hr.symm))⟩

theorem event_sep {z : PeelState (ST1.representative x.1.1)}
    {a : PeelEvent (ST1.representative x.1.1)} (h : IsPeelEvent x z a) :
    (∀ v ∈ nums a.child, v ∈ nums z.disk ∧ v ∉ nums a.after.disk ∧ v ≠ z.frame.active) ∧
      ∀ v ∈ nums a.after.disk, v ∈ nums z.disk ∧ v ≠ z.frame.active := by
  obtain ⟨hz, _, _, _, h⟩ := h
  rcases a with ⟨s, ins, C, E⟩
  rcases s with ⟨s, j⟩ | ⟨s, runs⟩ <;> cases ins <;> try contradiction
  · obtain ⟨_, _, _, hB, _⟩ := h
    cases s
    · obtain ⟨e, hm, hC, hE, _⟩ := hB
      exact sep_of hz.1 e _ hm.2.2.2 (fun a => .inl (.inl a)) (fun a => .inl (.inr a)) hC hE
        (by simp) (by simp) (by simp)
    · obtain ⟨e, hm, hE, hC, _⟩ := hB
      exact sep_of hz.1 e _ hm.2.2.2 (fun a => .inl (.inr a)) (fun a => .inl (.inl a)) hC hE
        (by simp) (by simp) (by simp)
  · obtain ⟨_, _, hF, _⟩ := h
    obtain ⟨_, _, _, e, hm, hC, hE, _⟩ := hF
    exact sep_of hz.1 e _ hm.2.2.2 (fun a => .inl (.inl (.inl a))) (fun a => .inl (.inl (.inr a)))
      hC hE (by simp) (by simp) (by simp)

theorem target_mem {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} (h : z.Valid) :
    z.frame.target ∈ nums z.disk := by
  obtain ⟨_, _, i, hi⟩ := h
  have hm : z.frame.target ∈ z.frame.slots.reverse := by simp [S08.SlotFrame.slots]
  rw [hi, List.mem_rotate] at hm
  exact boundary_nums hm

theorem trace_sep (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)) :
    (∀ (i : ℕ) ev, (peelTrace x fuel z)[i]? = some ev → ∀ v ∈ nums ev.child,
      v ∈ nums z.disk ∧ v ≠ z.frame.active ∧ v ≠ z.frame.target) ∧
    ∀ (i j : ℕ) ev ev', i < j → (peelTrace x fuel z)[i]? = some ev →
      (peelTrace x fuel z)[j]? = some ev' → ∀ v ∈ nums ev.child, v ∉ nums ev'.child := by
  induction fuel generalizing z with
  | zero => simp [peelTrace]
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn]
    | some b =>
      have hb := nextPeel_some hn
      obtain ⟨h1, h2⟩ := event_sep hb
      have ht : b.after.frame.target = z.frame.target := applySlot_target hb.2.2.1
      have htm : z.frame.target ∈ nums b.after.disk := ht ▸ target_mem hb.2.1
      obtain ⟨i1, i2⟩ := ih b.after
      simp only [peelTrace, hn]
      refine ⟨?_, ?_⟩
      · intro i ev he v hv
        cases i with
        | zero =>
          cases he
          exact ⟨(h1 v hv).1, (h1 v hv).2.2, fun h => (h1 v hv).2.1 (h ▸ htm)⟩
        | succ i =>
          obtain ⟨j1, _, j3⟩ := i1 i ev (by simpa using he) v hv
          exact ⟨(h2 v j1).1, (h2 v j1).2, ht ▸ j3⟩
      · intro i j ev ev' hij he he' v hv hv'
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        cases i with
        | zero =>
          cases he
          exact (h1 v hv).2.1 (i1 j ev' (by simpa using he') v hv').1
        | succ i =>
          exact i2 i j ev ev' (by omega) (by simpa using he) (by simpa using he') v hv hv'

theorem caller_sep (c : FanCaller (ST1.representative x.1.1)) (hc : CallerValid c) :
    (∀ (i : ℕ) ev, (callerTrace x c)[i]? = some ev → ∀ v ∈ ev.child.boundary,
      v ≠ c.active ∧ c.target x ≠ some v) ∧
    ∀ (i j : ℕ) ev ev', i ≠ j → (callerTrace x c)[i]? = some ev →
      (callerTrace x c)[j]? = some ev' → ∀ v ∈ ev.child.boundary, v ∉ ev'.child.boundary := by
  cases ht : c.target x with
  | none => simp [callerTrace, ht]
  | some t =>
    have hp := target_perimeter hc (by simp [ht])
    have hm := hc.2.1 t (target_spec ht).1
    have hs : c.sourceIndex < c.disk.boundary.length := by
      rw [boundary_length]; rcases hc.2.2 with h | h <;> omega
    have hl := List.idxOf_lt_length_of_mem hm
    obtain ⟨h1, h2⟩ := trace_sep (x := x) (6 * (k + 1) + 1)
      ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩
    have he : callerTrace x c = peelTrace x (6 * (k + 1) + 1)
      ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩ := by
      simp only [callerTrace, ht, routeTrace]
    rw [he]
    dsimp only at h1
    rw [frameAt_active _ hs, frameAt_target _ hl, List.getElem?_eq_getElem hl,
      List.getElem_idxOf, Option.getD_some] at h1
    refine ⟨fun i ev hi v hv => ?_, fun i j ev ev' hij hi hj v hv hv' => ?_⟩
    · obtain ⟨-, h3, h4⟩ := h1 i ev hi v (boundary_nums hv)
      exact ⟨h3, fun h => h4 (Option.some.inj h).symm⟩
    · rcases lt_or_gt_of_ne hij with h | h
      · exact h2 i j ev ev' h hi hj v (boundary_nums hv) (boundary_nums hv')
      · exact h2 j i ev' ev h hj hi v (boundary_nums hv') (boundary_nums hv)

/-- Only the signs of the loops enter a step. -/
theorem event_congr {s : ST1.Sample (ST4.size k)} {u u' : Seeds}
    (h : ∀ l, u (0, [], l) = u' (0, [], l)) (z : PeelState (ST1.representative s.1))
    (a : PeelEvent (ST1.representative s.1)) :
    IsPeelEvent (k := k) (s, u) z a = IsPeelEvent (k := k) (s, u') z a := by
  have hd : ∀ t, physicalDirection (k := k) (s, u) t = physicalDirection (k := k) (s, u') t := by
    intro t; simp only [physicalDirection, loopSign, h]
  have hF : ∀ z s' runs D E, EmbeddedFace (k := k) (s, u) z s' runs D E =
      EmbeddedFace (k := k) (s, u') z s' runs D E := by
    intro z s' runs D E
    simp only [EmbeddedFace, hd]
  unfold IsPeelEvent
  simp only [hF]

def choice {α : Type} (P : α → Prop) : Option α := if h : ∃ a, P a then some h.choose else none

theorem route_congr {s : ST1.Sample (ST4.size k)} {u u' : Seeds}
    (h : ∀ l, u (0, [], l) = u' (0, [], l)) (D : EmbeddedDisk (ST1.representative s.1)) (i j : ℕ) :
    routeTrace (k := k) (s, u) D i j = routeTrace (k := k) (s, u') D i j := by
  have hn : ∀ z, nextPeel (k := k) (s, u) z = nextPeel (k := k) (s, u') z := fun z =>
    congrArg choice (funext fun a => event_congr h z a)
  have hp : ∀ fuel z, peelTrace (k := k) (s, u) fuel z = peelTrace (k := k) (s, u') fuel z := by
    intro fuel
    induction fuel with
    | zero => intro z; rfl
    | succ fuel ih =>
      intro z
      simp only [peelTrace, hn, ih]
      cases nextPeel (k := k) (s, u') z <;> rfl
  exact hp _ _

end CriticalFK.P956

#print axioms CriticalFK.P956.caller_sep
#print axioms CriticalFK.P956.route_congr
