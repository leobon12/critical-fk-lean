import CriticalFK.P1879List
import CriticalFK.P1665Stop
import CriticalFK.P913Disjoint

/-! P1879, one map: the slots of an old rim R on a caller which is stopped at a step. The state shows R in one piece; a disk cut off
later has its old slots on the stopped disk, a disk cut off before has none; near the target the slots stay. -/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace CriticalFK.P1879
open I01 S03 S08 S48 P656 P1291
open P1825 (Arc core Whole whole_step arc_bridge)

variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)}

/-- The old rim is one piece of the boundary, read from the source. -/
def Lined (c : FanCaller (ST1.representative x.1.1)) : Prop := Arc c.originalRim (c.disk.boundary.rotate c.sourceIndex)

theorem lined_fresh (D : EmbeddedDisk (ST1.representative x.1.1)) (b : Bool) : Lined (x := x) (freshCaller x D b) := Arc.refl _

/-- A state after some steps is the start or comes after one event. -/
theorem before_cases {z₀ z : PeelState (ST1.representative x.1.1)} {tr l} (hz : P872.before z₀ tr l = some z) :
    (l = 0 ∧ z = z₀) ∨ ∃ n a, l = n + 1 ∧ tr[n]? = some a ∧ z = a.after := by
  unfold P872.before at hz
  split_ifs at hz with h0
  · exact .inl ⟨h0, (Option.some.inj hz).symm⟩
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hz
    exact .inr ⟨l - 1, a, by omega, ha, rfl⟩

section route
variable {t : ℕ} (hc : CallerValid c) (ht : c.target x = some t)
include hc ht

theorem start_eq : P872.start x c = ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩ := by
  simp [P872.start, ht]

theorem trace_eq : callerTrace x c = peelTrace x (6 * (k + 1) + 1) (P872.start x c) := by
  simp [callerTrace, ht, routeTrace, P872.start]

theorem start_valid : (P872.start x c).Valid := by rw [start_eq hc ht]; exact caller_initial hc ht

theorem source_lt : c.sourceIndex < c.disk.boundary.length := by
  have := target_perimeter hc (by simp [ht])
  rw [boundary_length]; exact hc.2.2.resolve_right (by omega)

/-- The boundary, read from the source. -/
theorem start_rim : frameRim (P872.start x c).frame = c.disk.boundary.rotate c.sourceIndex := by
  have hs := source_lt hc ht
  have hn := boundary_nodup c.disk hc.1
  obtain ⟨i, hi⟩ := valid_frameRim (start_valid hc ht)
  have hd : (P872.start x c).disk = c.disk := rfl
  rw [hd] at hi
  have hp : 0 < c.disk.boundary.length := by omega
  have h0 : (c.disk.boundary.rotate i)[0]? = some (c.disk.boundary[c.sourceIndex]?.getD 0) := by
    rw [hi]
    change some (P872.start x c).frame.active = _
    exact congrArg some (frameAt_active _ hs)
  rw [List.getElem?_rotate hp, Nat.zero_add, List.getElem?_eq_getElem (Nat.mod_lt _ hp), List.getElem?_eq_getElem hs, Option.getD_some] at h0
  have h1 := (hn.getElem_inj_iff).1 (Option.some.inj h0)
  rw [← hi, ← List.rotate_mod, h1]

theorem start_target_frame : (P872.start x c).frame.target = t := by
  have hm := hc.2.1 t (target_spec ht).1
  rw [start_eq hc ht]
  change (frameAt _ _ _).target = t
  rw [frameAt_target _ (List.idxOf_lt_length_iff.2 hm), List.getElem?_idxOf hm]; rfl

variable (hC : P964.Clear x c) (hL : Lined (x := x) c)
include hC hL

theorem start_whole : Whole (x := x) c.originalRim (P872.start x c) := by
  refine ⟨hC.rim, ?_⟩
  rw [P1825.core_eq, start_rim hc ht]
  exact hL.drop 1

/-- What is kept by every step holds at each state of the route. -/
theorem state_keep {Q : PeelState (ST1.representative x.1.1) → Prop} (step : ∀ z a, Q z → IsPeelEvent x z a → Q a.after)
    (h0 : Q (P872.start x c)) {l z} (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) : Q z := by
  rcases before_cases hz with ⟨-, rfl⟩ | ⟨n, a, -, ha, rfl⟩
  · exact h0
  · obtain ⟨y, hy, hya⟩ := P1825.trace_keep step _ _ h0 a (trace_eq hc ht ▸ List.mem_of_getElem? ha)
    exact step y a hy hya

theorem state_whole {l z} (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) : Whole (x := x) c.originalRim z :=
  state_keep hc ht hC hL whole_step (start_whole hc ht hC hL) hz

theorem state_valid {l z} (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) : z.Valid :=
  state_keep hc ht hC hL (Q := PeelState.Valid) (fun _ _ _ h => h.2.1) (start_valid hc ht) hz

/-- **A child which goes on with the list** shows the old rim in one piece, from slot 0. -/
theorem child_lined {e} (he : e ∈ callerTrace x c) (hf : (detachedCaller x c e).fresh = false) :
    Lined (x := x) (detachedCaller x c e) ∧ (detachedCaller x c e).sourceIndex = 0 ∧ (detachedCaller x c e).poolKey = c.poolKey ∧
      (detachedCaller x c e).originalRim = c.originalRim := by
  obtain ⟨y, hy, hya⟩ := P1825.trace_keep whole_step _ _ (start_whole hc ht hC hL) e (trace_eq hc ht ▸ he)
  have h1 : Arc c.originalRim e.child.boundary := by
    cases hst : e.step with
    | face s runs => simp [detachedCaller, hst, freshCaller] at hf
    | bridge s j =>
      rw [P799.bridgeBoundaries_of _ x y e hya s j hst]
      exact arc_bridge hy.2 s j
  rcases P957.detached_shape x c e with ⟨pos, h⟩ | ⟨-, h⟩
  · rw [h] at hf; simp [freshCaller] at hf
  · rw [h]
    refine ⟨?_, rfl, rfl, rfl⟩
    unfold Lined
    dsimp only
    rw [List.rotate_zero]; exact h1

end route

/-- The stopped disk is read from the frame. -/
theorem pointed_rim {z : PeelState (ST1.representative x.1.1)} (hv : z.Valid) : z.pointedDisk.boundary = z.frame.active :: core z.frame ∧
    (∀ u, u ∈ z.pointedDisk.boundary ↔ u ∈ z.disk.boundary) ∧ z.pointedDisk.boundary.Nodup := by
  obtain ⟨E, r, hE, hr⟩ := pointed_root hv
  have h1 : z.pointedDisk.boundary = frameRim z.frame := by rw [hE]; exact hr.rim hv
  obtain ⟨i, hi⟩ := valid_frameRim hv
  refine ⟨h1, fun u => ?_, ?_⟩
  · rw [h1, ← hi, List.mem_rotate]
  · rw [h1, ← hi, List.nodup_rotate]; exact boundary_nodup _ hv.1

theorem mem_rg {D : EmbeddedDisk (ST1.representative x.1.1)} {u : ℕ} (h : u ∈ D.boundary) : ∃ d ∈ P913.rg D, sideNumber d = u := by
  obtain ⟨d, hd⟩ := boundary_dart h
  exact ⟨_, ⟨d, rfl⟩, hd⟩

/-- An old slot of a part of a disk is on the boundary of the disk. -/
theorem old_up {R : List ℕ} {D E : EmbeddedDisk (ST1.representative x.1.1)} (hR : P964.Rimmed (x := x) R D) (hs : P913.rg E ⊆ P913.rg D)
    {u : ℕ} (hu : u ∈ R) (h : u ∈ E.boundary) : u ∈ D.boundary := by
  obtain ⟨d, hd, rfl⟩ := mem_rg h
  obtain ⟨d', rfl⟩ := hs hd
  exact P964.slot_boundary (hR _ hu)

/-- Along a route: the disks after a later step are parts of the disk after an earlier step. -/
theorem trace_parts (fuel : ℕ) : ∀ (z : PeelState (ST1.representative x.1.1)) (n : ℕ) (a), (peelTrace x fuel z)[n]? = some a →
    P913.rg a.child ⊆ P913.rg z.disk ∧ P913.rg a.after.disk ⊆ P913.rg z.disk ∧
      (∀ i < n, ∀ b, (peelTrace x fuel z)[i]? = some b → Disjoint (P913.rg b.child) (P913.rg a.after.disk)) ∧
      ∀ u ∈ P913.rg a.child, sideNumber u = z.frame.active → n = 0 := by
  induction fuel with
  | zero => intro z n a h; simp [peelTrace] at h
  | succ fuel ih =>
    intro z n a h
    cases hp : nextPeel x z with
    | none => simp [peelTrace, hp] at h
    | some b =>
      have hb := nextPeel_some hp
      obtain ⟨h1, h2, h3⟩ := P913.event_split hb
      simp only [peelTrace, hp] at h ⊢
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨h1, h2, fun i hi => by omega, fun _ _ _ => rfl⟩
      | succ n =>
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨i1, i2, i3, -⟩ := ih b.after n a h
        refine ⟨i1.trans h2, i2.trans h2, fun i hi b' hb' => ?_, fun u hu hs => ?_⟩
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hb'
            subst hb'
            exact h3.mono_right i2
          | succ i =>
            simp only [List.getElem?_cons_succ] at hb'
            exact i3 i (by omega) b' hb'
        · obtain ⟨d, rfl⟩ := i1 hu
          exact absurd hs ((event_range hb).2 d)

section stop
variable {t : ℕ} (hc : CallerValid c) (ht : c.target x = some t) (hC : P964.Clear x c) (hL : Lined (x := x) c)
  {l : ℕ} {z : PeelState (ST1.representative x.1.1)} (hz : P872.before (P872.start x c) (callerTrace x c) l = some z)
include hc ht hC hL hz

/-- The rest of the route. -/
theorem rest_eq : ∃ fuel, (callerTrace x c).drop l = peelTrace x fuel z := by
  have htr := trace_eq hc ht
  rcases before_cases hz with ⟨rfl, rfl⟩ | ⟨n, a, rfl, ha, rfl⟩
  · exact ⟨_, htr⟩
  · rw [htr] at ha ⊢
    exact ⟨_, (trace_state _ _ _ _ ha).2.2.2.2.1⟩

/-- An old slot on the stopped disk is on the disk of the caller. -/
theorem stop_up {u : ℕ} (hu : u ∈ c.originalRim) (h : u ∈ z.pointedDisk.boundary) : u ∈ c.disk.boundary := by
  have h := ((pointed_rim (state_valid hc ht hC hL hz)).2.1 u).1 h
  rcases before_cases hz with ⟨rfl, rfl⟩ | ⟨n, a, rfl, ha, rfl⟩
  · exact h
  · rw [trace_eq hc ht] at ha
    exact old_up hC.rim (trace_parts _ _ _ _ ha).2.1 hu h

/-- **A disk cut off before the stop** has no slot on the stopped disk. -/
theorem stop_before {i : ℕ} {e} (he : (callerTrace x c)[i]? = some e) (hi : i < l) {u : ℕ} (h1 : u ∈ e.child.boundary)
    (h2 : u ∈ z.pointedDisk.boundary) : False := by
  have h2 := ((pointed_rim (state_valid hc ht hC hL hz)).2.1 u).1 h2
  obtain ⟨d, hd, e1⟩ := mem_rg h1
  obtain ⟨d', hd', e2⟩ := mem_rg h2
  obtain rfl := sideNumber_injective (e1.trans e2.symm)
  rcases before_cases hz with ⟨rfl, rfl⟩ | ⟨n, a, rfl, ha, rfl⟩
  · omega
  · rw [trace_eq hc ht] at ha he
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact Set.disjoint_left.1 ((trace_parts _ _ _ _ ha).2.2.1 i h e he) hd hd'
    · obtain rfl := Option.some.inj (ha.symm.trans he)
      obtain ⟨y, -, hy⟩ := P1825.trace_keep (Q := fun _ => True) (fun _ _ _ _ => trivial) _ _ trivial a (List.mem_of_getElem? ha)
      exact Set.disjoint_left.1 (P913.event_split hy).2.2 hd hd'

/-- **A disk cut off after the stop**, which goes on with the list, has its old slots on the stopped disk, not at its active slot. -/
theorem stop_after {i : ℕ} {e} (he : (callerTrace x c)[i]? = some e) (hi : l ≤ i) (hf : (detachedCaller x c e).fresh = false)
    {u : ℕ} (hu : u ∈ c.originalRim) (h1 : u ∈ e.child.boundary) : u ∈ core z.frame := by
  have hv := state_valid hc ht hC hL hz
  have hw := state_whole hc ht hC hL hz
  obtain ⟨r1, r2, r3⟩ := pointed_rim hv
  obtain ⟨fuel, hr⟩ := rest_eq hc ht hC hL hz
  have he' : (peelTrace x fuel z)[i - l]? = some e := by
    rw [← hr, List.getElem?_drop, Nat.add_sub_cancel' hi]; exact he
  obtain ⟨p1, -, -, p4⟩ := trace_parts _ _ _ _ he'
  have h2 := (r2 u).2 (old_up hw.1 p1 hu h1)
  rw [r1] at h2 r3
  rcases List.mem_cons.1 h2 with h3 | h3
  · exfalso
    obtain ⟨d, hd, e1⟩ := mem_rg h1
    have h0 := p4 d hd (e1.trans h3)
    rw [h0] at he'
    cases fuel with
    | zero => simp [peelTrace] at he'
    | succ fuel =>
      cases hp : nextPeel x z with
      | none => simp [peelTrace, hp] at he'
      | some b =>
        simp only [peelTrace, hp, List.getElem?_cons_zero, Option.some.injEq] at he'
        subst he'
        have hb := nextPeel_some hp
        cases hst : b.step with
        | face s runs => simp [detachedCaller, hst, freshCaller] at hf
        | bridge s j =>
          rw [P799.bridgeBoundaries_of _ x z b hb s j hst] at h1
          refine (List.nodup_cons.1 r3).1 (h3 ▸ ?_)
          cases s <;> simp only [P799.bridgeList, SlotFrame.sideList] at h1 <;> unfold core
          · exact List.mem_append_left _ (List.mem_reverse.2 (List.mem_of_mem_drop (List.mem_reverse.1 h1)))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_mem_drop h1))
  · exact h3

end stop

end CriticalFK.P1879
