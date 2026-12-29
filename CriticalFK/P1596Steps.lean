import CriticalFK.P1302Plan
import CriticalFK.P659Transport

/-! P1596: descent by step numbers and codes agree in two maps with corresponding darts. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1596
open I01 S03 S08 S48 P656 P659
open P1302 (stepCaller codeOf CallerCode targetIndex)

theorem reroot_filling {n n' : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated n'} (D : EmbeddedDisk M) (E : EmbeddedDisk N)
    (h : D.filling = E.filling) (i : ℕ) : (D.rerootAt i).filling = (E.rerootAt i).filling := by
  obtain ⟨F, f, t, b⟩ := D
  obtain ⟨G, g, u, c⟩ := E
  obtain rfl : F = G := h
  unfold EmbeddedDisk.rerootAt
  dsimp only
  split_ifs <;> rfl

/-- What a code reads of a caller and its exploration. -/
def assemble (size : ℕ) (fill : Filling) (fresh : Bool) (src : ℕ) (tg : Option (ℕ × ℕ × ℕ))
    (tr : List (F14.Step × Filling × Filling)) (E : List ℕ) (s t : Bool) : CallerCode :=
  { size := size
    source := if s = true ∧ fresh = true then some src else none
    target := if t = true then tg else none
    steps := tr.zipIdx.map fun q => (q.1.1, if q.2 ∈ E then ⟨0,S03.pointDisk⟩ else q.1.2.1)
    rest := (tr.getLast?.map (·.2.2)).getD fill
    entered := E }

def readEvent {k : ℕ} {x : FiniteSample k} (a : PeelEvent (ST1.representative x.1.1)) : F14.Step × Filling × Filling :=
  (a.step, a.child.filling, a.after.pointedDisk.filling)

def readTarget {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) : Option (ℕ × ℕ × ℕ) :=
  (targetIndex x d).map fun j => (d.originalRim.length, j, ((d.targetAt x j).map d.originalRim.idxOf).getD 0)

theorem codeOf_eq {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (L : ℕ) (E : List ℕ) (s t : Bool) :
    codeOf x d L E s t = assemble d.disk.filling.1 d.disk.filling d.fresh d.sourceIndex (readTarget x d)
      (((callerTrace x d).map (readEvent (x := x))).take L) E s t := by
  rw [← List.map_take]
  simp only [codeOf, assemble, readTarget, List.zipIdx_map, List.map_map, List.getLast?_map, Option.map_map]
  rfl

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y}
  {twist : Bool} {c : FanCaller (ST1.representative x.1.1)}
  {d : FanCaller (ST1.representative y.1.1)}

theorem event_read {a : PeelEvent (ST1.representative x.1.1)} {b : PeelEvent (ST1.representative y.1.1)}
    (h : EventRel S twist a b) : readEvent (x := x) a = readEvent (x := y) b := by
  obtain ⟨h1, h2, h3, -⟩ := h
  refine Prod.ext h1 (Prod.ext h2.choose ?_)
  have hi : b.after.disk.boundary.idxOf b.after.frame.active = a.after.disk.boundary.idxOf a.after.frame.active := by
    rw [h3.1.boundary S.number, h3.2]
    exact idxOf_map_perm S.names _ _
  change (a.after.disk.rerootAt _).filling = (b.after.disk.rerootAt _).filling
  rw [hi]
  exact reroot_filling _ _ h3.1.choose _

theorem target_read (h : CallerRel S twist c d) (hv : CallerValid c) (hv' : CallerValid d) :
    readTarget y d = readTarget x c := by
  have key : ∀ {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)}, CallerValid c →
      c.disk.filling.1 = 0 → readTarget x c = none := by
    intro k x c hv hp
    have hb : c.disk.boundary = [] := List.length_eq_zero_iff.mp ((boundary_length c.disk).trans hp)
    unfold readTarget targetIndex
    rw [dite_eq_right]
    · rfl
    · rintro ⟨j, t, ht, hm, hne⟩
      have := hv.2.1 t hm
      simp [hb] at this
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · rw [key hv hp, key hv' (h.per.trans hp)]
  have ha := h.active hv hp
  have he : (fun j => ∃ t, d.targetAt y j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active) =
      (fun j => ∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active) := by
    funext j
    rw [h.targetAt hp, h.eligible, ha]
    refine propext ⟨?_, ?_⟩
    · rintro ⟨t, ht, hm, hne⟩
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ht
      exact ⟨u, hu, by simpa using hm, fun hh => hne (congrArg S.names hh)⟩
    · rintro ⟨t, ht, hm, hne⟩
      exact ⟨S.names t, by simp [ht], List.mem_map.mpr ⟨t, hm, rfl⟩, fun hh => hne (S.names.injective hh)⟩
  have hi : targetIndex y d = targetIndex x c := by
    unfold targetIndex
    simp only [he]
  unfold readTarget
  rw [hi]
  congr 1
  funext j
  rw [h.rim, List.length_map, h.targetAt hp, Option.map_map]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  congr 2
  funext t
  exact idxOf_map_perm S.names _ _

/-- Corresponding callers have equal codes. -/
theorem code_related (h : CallerRel S twist c d) (hv : CallerValid c) (hv' : CallerValid d)
    (hc : Located c.disk) (hd : Located d.disk) (L : ℕ) (E : List ℕ) (s t : Bool) :
    codeOf y d L E s t = codeOf x c L E s t := by
  rw [codeOf_eq, codeOf_eq, target_read h hv hv', h.fresh, h.source,
    ← forall₂_map_eq (h.trace hv hv' hc hd) (readEvent (x := x)) (readEvent (x := y)) fun _ _ he => event_read he,
    ← h.disks.choose]

theorem detached_mem {a : PeelEvent (ST1.representative x.1.1)} (ha : a ∈ callerTrace x c) :
    detachedCaller x c a ∈ callerChildren x c := by
  simp only [callerChildren, List.mem_mergeSort, List.mem_append]
  exact .inl (List.mem_map.2 ⟨a, ha, rfl⟩)

/-- Descent by step numbers. -/
theorem step_related (hM : Marked S twist) (a : List ℕ) (h : CallerRel S twist c d) (hv : CallerValid c)
    (hv' : CallerValid d) (hc : Located c.disk) (hd : Located d.disk) {e} (he : stepCaller x c a = some e) :
    ∃ e', stepCaller y d a = some e' ∧ CallerRel S twist e e' ∧ CallerValid e ∧ CallerValid e' ∧
      Located e.disk ∧ Located e'.disk := by
  induction a generalizing c d with
  | nil => cases he; exact ⟨d, rfl, h, hv, hv', hc, hd⟩
  | cons i a ih =>
    obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.1 he
    have hp : 0 < c.disk.filling.1 := by
      by_contra h0
      rw [caller_trace_zero hv (by omega)] at hb
      simp at hb
    have hr := forall₂_get (h.trace hv hv' hc hd) i
    rw [hb] at hr
    generalize hb' : (callerTrace y d)[i]? = o at hr
    cases hr with
    | some hr =>
      rename_i b'
      have hm := detached_mem (List.mem_of_getElem? hb)
      have hm' := detached_mem (List.mem_of_getElem? hb')
      obtain ⟨e', h1, h2⟩ := ih (detached_related hM h hp hr) (child_valid hv hm) (child_valid hv' hm')
        (child_located hc hm) (child_located hd hm') he
      exact ⟨e', Option.bind_eq_some_iff.2 ⟨b', hb', h1⟩, h2⟩

theorem step_append {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (a b : List ℕ) :
    stepCaller x c (a ++ b) = (stepCaller x c a).bind fun d => stepCaller x d b := by
  induction a generalizing c with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append, stepCaller, Option.bind_assoc]
    exact Option.bind_congr fun e _ => ih _

end CriticalFK.P1596
