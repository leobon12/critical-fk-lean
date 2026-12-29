import CriticalFK.P1665Stop
import CriticalFK.P873Node
import CriticalFK.P866Heights
import CriticalFK.P876Bridge

/-! P1665: descents from a stopped caller. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1665
open I01 S03 S08 S48 P656 P1291

section general
variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)}

theorem children_congr {c d : FanCaller (ST1.representative x.1.1)} (h1 : callerTrace x d = callerTrace x c)
    (h2 : ∀ e ∈ callerTrace x c, detachedCaller x d e = detachedCaller x c e)
    (h3 : terminalCaller x d = terminalCaller x c) : callerChildren x d = callerChildren x c := by
  unfold callerChildren
  rw [h1, h3, List.map_congr_left h2]

theorem no_children (h : c.target x = none) : callerChildren x c = [] := by
  simp [callerChildren, callerTrace, terminalCaller, h]

/-- Without a step the survivor is the disk itself; both survivors are again a caller and its stopped copy. -/
theorem terminal_start (hc : CallerValid c) {t : ℕ} (ht : c.target x = some t) (h0 : callerTrace x c = [])
    (h0' : callerTrace x (stopped c (P872.start x c)) = []) :
    terminalCaller x (stopped c (P872.start x c)) =
      (terminalCaller x c).map fun d => stopped d (P872.start x d) := by
  have hp : 0 < c.disk.filling.1 := by have := target_perimeter hc (by simp [ht]); omega
  obtain ⟨h1, h2, h3, h4⟩ := start_disk hc hp
  have ht' := (start_target hc).trans ht
  have he : (c.eligible.filter fun u => u ≠ t ∧ u ∈ (P872.start x c).pointedDisk.boundary) =
      c.eligible.filter fun u => u ≠ t ∧ u ∈ c.disk.boundary :=
    List.filter_congr fun u _ => by simp only [h2]
  have hi : (P872.start x c).pointedDisk.boundary.idxOf c.active = 0 := by
    obtain ⟨h, h'⟩ := List.getElem?_eq_some_iff.1 h3
    cases hL : (P872.start x c).pointedDisk.boundary with
    | nil => rw [hL] at h; simp at h
    | cons a L => simp only [hL, List.getElem_cons_zero] at h'; rw [h', List.idxOf_cons_self]
  unfold terminalCaller
  simp only [ht, ht', h0, h0', List.getLast?_nil, Option.map_none, Option.getD_none, start_eligible hc,
    start_active hc hp, Option.bind_eq_bind, Option.bind_some]
  change (if (c.eligible.filter fun u => u ≠ t ∧ u ∈ (P872.start x c).pointedDisk.boundary) = [] then none else
    some (FanCaller.mk (P872.start x c).pointedDisk c.poolKey c.originalRim
      (c.eligible.filter fun u => u ≠ t ∧ u ∈ (P872.start x c).pointedDisk.boundary)
      ((P872.start x c).pointedDisk.boundary.idxOf c.active) false false)) = _
  rw [he, hi]
  split_ifs with h
  · rfl
  · rw [Option.map_some]
    have hv : CallerValid (x := x) ⟨c.disk, c.poolKey, c.originalRim, c.eligible.filter fun u => u ≠ t ∧ u ∈ c.disk.boundary,
        c.disk.boundary.idxOf c.active, false, false⟩ :=
      ⟨hc.1, fun u hu => (of_decide_eq_true (List.mem_filter.1 hu).2).2,
        .inl (by rw [← boundary_length]; exact List.idxOf_lt_length_iff.2 h4)⟩
    have ha : FanCaller.active (⟨c.disk, c.poolKey, c.originalRim, c.eligible.filter fun u => u ≠ t ∧ u ∈ c.disk.boundary,
        c.disk.boundary.idxOf c.active, false, false⟩ : FanCaller (ST1.representative x.1.1)) = c.active := by
      change (c.disk.boundary[c.disk.boundary.idxOf c.active]?).getD 0 = _
      rw [List.getElem?_idxOf h4, Option.getD_some]
    have hd := (start_disk hv hp).1
    rw [ha] at hd
    congr 1
    refine FanCaller.mk.injEq .. |>.mpr ⟨h1.trans hd.symm, rfl, rfl, (start_eligible hv).symm, rfl, rfl, rfl⟩

/-- **A caller stopped before its first step has the paths of the caller**, at every address. -/
theorem start_tree (P : ℝ) (a : List ℕ) : ∀ {c : FanCaller (ST1.representative x.1.1)}, CallerValid c → ∀ {d},
    descendCaller x (stopped c (P872.start x c)) a = some d →
      ∃ d', descendCaller x c a = some d' ∧ callerPath x d P = callerPath x d' P := by
  induction a with
  | nil => intro c hc d hd; cases hd; exact ⟨c, rfl, start_path hc P⟩
  | cons i a ih =>
    intro c hc d hd
    obtain ⟨b, hb, hd⟩ := Option.bind_eq_some_iff.1 hd
    cases ht : c.target x with
    | none => rw [no_children ((start_target hc).trans ht)] at hb; simp at hb
    | some t =>
      have ht' := (start_target hc).trans ht
      have htr : callerTrace x (stopped c (P872.start x c)) = callerTrace x c := by
        rw [(stopped_trace hc start_before ht').1, List.drop_zero]
      have hp : 0 < c.disk.filling.1 := by have := target_perimeter hc (by simp [ht]); omega
      have hin : ∀ u ∈ c.eligible, u ∈ (P872.start x c).pointedDisk.boundary := fun u hu =>
        ((start_disk hc hp).2.1 u).2 (hc.2.1 u hu)
      by_cases h0 : callerTrace x c = []
      · have e1 : callerChildren x c = (terminalCaller x c).toList := by
          unfold callerChildren; rw [h0]; cases terminalCaller x c <;> simp
        have e2 : callerChildren x (stopped c (P872.start x c)) =
            ((terminalCaller x c).map fun d => stopped d (P872.start x d)).toList := by
          unfold callerChildren
          rw [htr, h0, terminal_start hc ht h0 (htr.trans h0)]
          cases terminalCaller x c <;> simp
        rw [e2] at hb
        cases hT : terminalCaller x c with
        | none => rw [hT] at hb; simp at hb
        | some T =>
          rw [hT] at hb
          obtain rfl : i = 0 := by
            by_contra h
            obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
            simp at hb
          simp only [Option.map_some, Option.toList_some, List.getElem?_cons_zero, Option.some.injEq] at hb
          subst hb
          obtain ⟨d', h1, h2⟩ := ih (terminal_valid hc hT) hd
          refine ⟨d', ?_, h2⟩
          simp only [descendCaller, e1, hT, Option.toList_some, List.getElem?_cons_zero, Option.bind_some, h1]
      · have hch : callerChildren x (stopped c (P872.start x c)) = callerChildren x c :=
          children_congr htr (fun e _ => detached_same e fun _ _ _ u hu _ => hin u hu)
            (terminal_same hc start_before ht' (List.length_pos_iff.2 h0) fun _ _ u hu _ => hin u hu)
        rw [hch] at hb
        exact ⟨d, by simp only [descendCaller, hb, Option.bind_some, hd], rfl⟩
end general

section mosaic
variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

/-- **The children of a stopped caller are children of the caller.** -/
theorem stopped_children (hn : mosaicCaller x n = some c) (hc : CallerValid (x := x.2.1) c) {l : ℕ} {z}
    (hz : mosaicState x n l = some z) (hl : l < (callerTrace x.2.1 c).length) :
    (∀ e ∈ callerTrace x.2.1 (stopped (x := x.2.1) c z), detachedCaller x.2.1 (stopped (x := x.2.1) c z) e = detachedCaller x.2.1 c e) ∧
    ∀ d ∈ callerChildren x.2.1 (stopped (x := x.2.1) c z), d ∈ callerChildren x.2.1 c := by
  have hz' : P872.before (P872.start x.2.1 c) (callerTrace x.2.1 c) l = some z := by
    rw [P874.requestState_eq hn, P874.requestTrace_eq hn] at hz; exact hz
  have htn := P874.requestTrace_eq hn
  cases hd : (stopped (x := x.2.1) c z).target x.2.1 with
  | none =>
    refine ⟨fun e he => ?_, fun d h => ?_⟩
    · simp [callerTrace, hd] at he
    · rw [no_children hd] at h; simp at h
  | some t =>
    obtain ⟨-, hv, -⟩ := stopped_target hc hz' hd
    obtain ⟨htr, -⟩ := stopped_trace hc hz' hd
    have hrim : ∀ u, u ∈ z.pointedDisk.boundary ↔ u ∈ z.disk.boundary := by
      obtain ⟨E, r, hE, ⟨i, hr⟩, -⟩ := pointed_root hv
      intro u
      rw [hE, atRoot_boundary _ hr, List.mem_rotate]
    have hst := P874.requestState_zero hn
    have later : ∀ e ∈ callerTrace x.2.1 (stopped (x := x.2.1) c z), ∃ i y, l ≤ i ∧ (mosaicTrace x n)[i]? = some e ∧
        mosaicState x n i = some y ∧ IsPeelEvent x.2.1 y e := by
      intro e he
      rw [htr] at he
      obtain ⟨i, hi⟩ := List.getElem?_of_mem he
      rw [List.getElem?_drop, ← htn] at hi
      obtain ⟨y, h1, h2⟩ := P874.request_event hn hi
      exact ⟨l + i, y, by omega, hi, h1, h2⟩
    have back : ∀ {i y u}, l ≤ i → mosaicState x n i = some y → u ∈ c.eligible → u ∈ y.disk.boundary →
        u ∈ z.pointedDisk.boundary := fun {i y u} hi hy hu h => (hrim u).2
      (P866.slot_between hn (Nat.zero_le l) hi hst hz hy (hc.2.1 u hu) h)
    have h1 : ∀ e ∈ callerTrace x.2.1 (stopped (x := x.2.1) c z), detachedCaller x.2.1 (stopped (x := x.2.1) c z) e = detachedCaller x.2.1 c e := by
      intro e he
      obtain ⟨i, y, h1, -, h3, h4⟩ := later e he
      refine detached_same e fun s j hs u hu hu' => back h1 h3 hu ?_
      obtain ⟨m, -, hm⟩ := (P876.child_mem h4 hs u).1 hu'
      refine (P866.slots_boundary h4.1 u).1 ?_
      have := List.mem_of_getElem? hm
      cases s <;> simp only [SlotFrame.sideList] at this <;> simp [SlotFrame.slots, this]
    have h2 : terminalCaller x.2.1 (stopped (x := x.2.1) c z) = terminalCaller x.2.1 c := by
      refine terminal_same hc hz' hd hl fun e he u hu hu' => ?_
      obtain ⟨i, y, h1, h2, -, -⟩ := later e he
      exact back (Nat.le_succ_of_le h1) (P874.requestState_succ hn h2) hu hu'
    refine ⟨h1, fun d h => ?_⟩
    rw [callerChildren, List.mem_mergeSort] at h ⊢
    rcases List.mem_append.1 h with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      refine List.mem_append_left _ (List.mem_map.2 ⟨e, ?_, (h1 e he).symm⟩)
      rw [htr] at he; exact List.mem_of_mem_drop he
    · rw [h2] at h; exact List.mem_append_right _ h

/-- The address `l` below `a`. -/
def under (a : S12.Address) (l : List ℕ) : S12.Address := l.foldl P873.child a

theorem finiteCaller_under (x : PalmSample) (l : List ℕ) : ∀ a, finiteCaller x (under a l) =
    (finiteCaller x a).bind fun d => descendCaller x.2.1 d l := by
  induction l with
  | nil => intro a; cases h : finiteCaller x a <;> simp [under, h, descendCaller]
  | cons i l ih =>
    intro a
    change finiteCaller x (under (P873.child a i) l) = _
    rw [ih, P873.finiteCaller_child, Option.bind_assoc]
    rfl
end mosaic

end CriticalFK.P1665
