import CriticalFK.P1879Rim
import CriticalFK.P1291Firm

/-! P1879, one map: while both sides of a route are longer than m, the m slots next to the target on each side stay. -/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace CriticalFK.P1879
open I01 S03 S08 S48 P656 P1291
open P1825 (Arc core)

theorem take_dropLast {l : List ℕ} {m : ℕ} (h : m ≤ l.dropLast.length) : l.dropLast.take m = l.take m := by
  rw [List.length_dropLast] at h
  rw [List.dropLast_eq_take, List.take_take, min_eq_left h]

/-- One slot instruction. -/
theorem slot_near {f f' : SlotFrame} {inst : SlotInstruction} (h : applySlot f inst = some f') {m : ℕ}
    (h1 : ∀ s, m ≤ (f.sideList s).length) (h2 : ∀ s, m ≤ (f'.sideList s).length) (s : F14.Side) :
    (f'.sideList s).take m = (f.sideList s).take m := by
  have key : ∀ (s' : F14.Side) (L : List ℕ) (a : ℕ), f' = f.replace s' L a → (m ≤ L.length → L.take m = (f.sideList s').take m) →
      (f'.sideList s).take m = (f.sideList s).take m := by
    rintro s' L a rfl hL
    have h2 := h2 s'
    cases s <;> cases s' <;> simp only [SlotFrame.replace, SlotFrame.sideList] at hL h2 ⊢ <;> exact hL h2
  cases inst with
  | bridge s' j p =>
    change bridgeSlots f s' j p = some f' at h
    rw [P160.bridge_eq] at h
    split_ifs at h with q1 q2
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨d, -, a, -, h⟩ := h
    split_ifs at h
    refine key s' _ a (Option.some.inj h).symm fun hL => ?_
    rw [List.length_take] at hL
    rw [List.take_take, min_eq_left (hL.trans (min_le_left _ _))]
  | face s' j xs co =>
    change faceSlots f s' j xs co = some f' at h
    rw [P160.face_eq] at h
    split_ifs at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a, -, h⟩ := h
      split_ifs at h
      exact key s' _ a (Option.some.inj h).symm take_dropLast
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a, -, h⟩ := h
      exact key s' _ a (Option.some.inj h).symm fun _ => List.take_append_of_le_length (h1 s')

variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {t : ℕ}

/-- The step after a state. -/
theorem step_event (hc : CallerValid c) (ht : c.target x = some t) {l : ℕ} {z a}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) (ha : (callerTrace x c)[l]? = some a) : IsPeelEvent x z a := by
  have hr : ∃ fuel, (callerTrace x c).drop l = peelTrace x fuel z := by
    have htr := trace_eq hc ht
    rcases before_cases hz with ⟨rfl, rfl⟩ | ⟨n, a, rfl, ha, rfl⟩
    · exact ⟨_, htr⟩
    · rw [htr] at ha ⊢
      exact ⟨_, (trace_state _ _ _ _ ha).2.2.2.2.1⟩
  obtain ⟨fuel, hr⟩ := hr
  have h0 : (peelTrace x fuel z)[0]? = some a := by rw [← hr, List.getElem?_drop]; exact ha
  cases fuel with
  | zero => simp [peelTrace] at h0
  | succ fuel =>
    cases hp : nextPeel x z with
    | none => simp [peelTrace, hp] at h0
    | some b =>
      simp only [peelTrace, hp, List.getElem?_cons_zero, Option.some.injEq] at h0
      exact h0 ▸ nextPeel_some hp

theorem frame_near (hc : CallerValid c) (ht : c.target x = some t) {m : ℕ} (l : ℕ) :
    ∀ {z}, P872.before (P872.start x c) (callerTrace x c) l = some z → (∀ n ≤ l, ∀ s, m ≤ (P661.callerSides x c n).get s) →
      ∀ s, (z.frame.sideList s).take m = ((P872.start x c).frame.sideList s).take m := by
  have len : ∀ n z, P872.before (P872.start x c) (callerTrace x c) n = some z → ∀ s, (P661.callerSides x c n).get s = (z.frame.sideList s).length := by
    intro n z hz s
    rw [← lengths_side]
    rcases before_cases hz with ⟨rfl, rfl⟩ | ⟨n, a, rfl, ha, rfl⟩
    · rw [sides_zero]
      simp [callerSplit, ht, P872.start]
    · rw [sides_succ c ha]
  induction l with
  | zero =>
    intro z hz _ s
    rcases before_cases hz with ⟨-, rfl⟩ | ⟨n, a, h, -⟩
    · rfl
    · omega
  | succ l ih =>
    intro z hz hm s
    rcases before_cases hz with ⟨h, -⟩ | ⟨n, a, h, ha, rfl⟩
    · omega
    obtain rfl : l = n := by omega
    obtain ⟨y, hy⟩ : ∃ y, P872.before (P872.start x c) (callerTrace x c) l = some y := by
      unfold P872.before
      split_ifs with h0
      · exact ⟨_, rfl⟩
      · have := (List.getElem?_eq_some_iff.1 ha).1
        rw [List.getElem?_eq_getElem (by omega)]
        exact ⟨_, rfl⟩
    rw [← ih hy (fun n hn => hm n (by omega)) s]
    refine slot_near (step_event hc ht hy ha).2.2.1 (fun s => ?_) (fun s => ?_) s
    · rw [← len l y hy]; exact hm l (by omega) s
    · rw [← len (l + 1) _ hz]; exact hm (l + 1) le_rfl s

/-- **Near the target the slots stay.** -/
theorem stop_near (hc : CallerValid c) (ht : c.target x = some t) {m l : ℕ} {z}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) (hm : ∀ n ≤ l, ∀ s, m ≤ (P661.callerSides x c n).get s) {u : ℕ}
    (hu : u ∈ core (P872.start x c).frame) (h1 : (core (P872.start x c).frame).idxOf t ≤ (core (P872.start x c).frame).idxOf u + m)
    (h2 : (core (P872.start x c).frame).idxOf u ≤ (core (P872.start x c).frame).idxOf t + m) : u ∈ core z.frame := by
  have hn := frame_near hc ht l hz hm
  have htz : z.frame.target = t := by
    rcases before_cases hz with ⟨-, rfl⟩ | ⟨n, a, -, ha, rfl⟩
    · exact start_target_frame hc ht
    · rw [trace_eq hc ht] at ha
      exact (trace_state _ _ _ _ ha).2.1.trans (start_target_frame hc ht)
  have hf := start_target_frame hc ht
  have hv : (core (P872.start x c).frame).Nodup := by
    rw [P1825.core_eq, start_rim hc ht]
    exact (List.nodup_rotate.2 (boundary_nodup _ hc.1)).sublist (List.drop_sublist _ _)
  have hL := hn .left
  have hR := hn .right
  simp only [SlotFrame.sideList] at hL hR
  generalize (P872.start x c).frame = f at *
  unfold core at hu h1 h2 hv ⊢
  rw [hf] at hu h1 h2 hv
  have d1 := (List.nodup_append.1 hv).2.2
  have ht' : t ∉ f.left.reverse := fun h => d1 t h t (by simp) rfl
  rw [List.idxOf_append_of_notMem ht', List.idxOf_cons_self, List.length_reverse] at h1 h2
  rcases List.mem_append.1 hu with h | h
  · rw [List.idxOf_append_of_mem h] at h1
    have h3 := List.idxOf_lt_length_iff.2 h
    have h4 := List.getElem?_idxOf h
    rw [List.length_reverse] at h3
    rw [List.getElem?_reverse h3] at h4
    have h5 : u ∈ f.left.take m := List.mem_of_getElem? (i := f.left.length - 1 - f.left.reverse.idxOf u) (by
      rw [List.getElem?_take_of_lt (by omega)]; exact h4)
    rw [← hL] at h5
    exact List.mem_append_left _ (List.mem_reverse.2 (List.mem_of_mem_take h5))
  · have hu' : u ∉ f.left.reverse := fun h' => d1 u h' u h rfl
    rw [List.idxOf_append_of_notMem hu', List.length_reverse] at h2
    rcases List.mem_cons.1 h with rfl | h
    · rw [htz]; simp
    · have hne : t ≠ u := by
        rintro rfl
        exact (List.nodup_cons.1 (List.nodup_append.1 hv).2.1).1 h
      rw [List.idxOf_cons_ne _ hne] at h2
      have h4 := List.getElem?_idxOf h
      have h5 : u ∈ f.right.take m := List.mem_of_getElem? (i := f.right.idxOf u) (by
        rw [List.getElem?_take_of_lt (by omega)]; exact h4)
      rw [← hR] at h5
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_mem_take h5))

end CriticalFK.P1879
