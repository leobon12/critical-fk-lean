import CriticalFK.I01DefsBlockReadouts
import CriticalFK.P1118Block
import CriticalFK.S03Witnesses

/-! P967: the disk with number `i` of a block is replaced by another one of the same perimeter. -/
noncomputable section
open Set
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P967
open I01

variable {c : FiniteChartCode} {b : Fin c.blocks}

/-- Put the disk `E` at the place `t`. -/
def put (a : BlockAtom c b) (t : Bool × ℕ × ℕ) (E : S13.TaggedDisk) : BlockAtom c b :=
  if t.1 then
    (((⟨a.1.1.1.1, fun i k => if i.val = t.2.1 ∧ k.val = t.2.2 then
        ((a.1.1.1.2 i k).1,((a.1.1.1.2 i k).2.1,E)) else a.1.1.1.2 i k⟩,a.1.1.2),a.1.2),a.2)
  else (a.1,fun i => if i.val = t.2.1 then E else a.2 i)

/-- The new entry of a word. -/
def putStep (a : BlockAtom c b) (r k : ℕ) (E : S13.TaggedDisk)
    (i : Fin (compiledLayout c b).sweeps.length) (q : Fin (a.1.1.1.1 i)) : S08.RawMove × StepDecoration :=
  if i.val = r ∧ q.val = k then ((a.1.1.1.2 i q).1,((a.1.1.1.2 i q).2.1,E)) else a.1.1.1.2 i q

theorem put_sweep (a : BlockAtom c b) (r k : ℕ) (E : S13.TaggedDisk) : put a (true,r,k) E =
    (((⟨a.1.1.1.1,putStep a r k E⟩,a.1.1.2),a.1.2),a.2) := rfl

theorem put_terminal (a : BlockAtom c b) (r k : ℕ) (E : S13.TaggedDisk) : put a (false,r,k) E =
    (a.1,fun i => if i.val = r then E else a.2 i) := rfl

def putDisk (t : Bool × ℕ × ℕ) (E : S13.TaggedDisk) (d : BlockDisk) : BlockDisk :=
  if d.2 = t then (E,t) else d

/-- The unsorted lists of the two kinds of disks. -/
def terminalList (a : BlockAtom c b) : List BlockDisk :=
  List.ofFn fun i : Fin (compiledLayout c b).terminals.length => (a.2 i,(false,i.val,0))
def sweepList (a : BlockAtom c b) : List BlockDisk :=
  (List.finRange (compiledLayout c b).sweeps.length).flatMap fun i =>
    List.ofFn fun k : Fin (a.1.1.1.1 i) => ((a.1.1.1.2 i k).2.2,(true,i.val,k.val))

theorem blockDisks_split (a : BlockAtom c b) : blockDisks a =
    terminalList a ++ (sweepList a).mergeSort (fun x y => x.1.1 ≥ y.1.1) := rfl

theorem terminal_put (a : BlockAtom c b) (t : Bool × ℕ × ℕ) (E : S13.TaggedDisk)
    (ht : t.1 = false → t.2.2 = 0) :
    terminalList (put a t E) = (terminalList a).map (putDisk t E) := by
  unfold terminalList
  rw [List.map_ofFn]
  congr 1
  funext i
  obtain ⟨f, r, k⟩ := t
  cases f with
  | true => simp [put, putDisk]
  | false =>
    obtain rfl : k = 0 := ht rfl
    by_cases h : i.val = r <;> simp [put, putDisk, h]

theorem sweep_put (a : BlockAtom c b) (t : Bool × ℕ × ℕ) (E : S13.TaggedDisk) :
    sweepList (put a t E) = (sweepList a).map (putDisk t E) := by
  obtain ⟨f, r, k⟩ := t
  cases f with
  | false =>
    have h : ∀ d ∈ sweepList a, putDisk (false,r,k) E d = d := by
      intro d hd
      simp only [sweepList, List.mem_flatMap, List.mem_ofFn] at hd
      obtain ⟨i, -, q, rfl⟩ := hd
      simp [putDisk]
    rw [List.map_congr_left h, List.map_id']
    simp [sweepList, put]
  | true =>
    unfold sweepList
    rw [List.map_flatMap, put_sweep]
    congr 1
    funext i
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun q => ?_)
    change ((putStep a r k E i q).2.2,(true,i.val,q.val)) =
      putDisk (true,r,k) E ((a.1.1.1.2 i q).2.2,(true,i.val,q.val))
    unfold putStep putDisk
    by_cases h : i.val = r ∧ q.val = k
    · simp [h.1, h.2]
    · simp only [Prod.mk.injEq, true_and, h, ite_false]

theorem blockDisks_put (a : BlockAtom c b) (t : Bool × ℕ × ℕ) (E : S13.TaggedDisk)
    (ht : t.1 = false → t.2.2 = 0) (hE : ∀ d ∈ blockDisks a, d.2 = t → d.1.1 = E.1) :
    blockDisks (put a t E) = (blockDisks a).map (putDisk t E) := by
  rw [blockDisks_split, blockDisks_split, List.map_append, terminal_put a t E ht, sweep_put,
    List.map_mergeSort]
  have h : ∀ d ∈ sweepList a, (putDisk t E d).1.1 = d.1.1 := fun d hd => by
    by_cases hdt : d.2 = t
    · have := hE d (by rw [blockDisks_split]; simp [hd]) hdt
      simp [putDisk, hdt, this]
    · simp [putDisk, hdt]
  intro x hx y hy
  rw [h x hx, h y hy]

/-- The place of the disk with number `i`. -/
def place (a : BlockAtom c b) (i : ℕ) : Bool × ℕ × ℕ := (blockDiskAt a i).2
def diskOf (a : BlockAtom c b) (i : ℕ) : S13.TaggedDisk := (blockDiskAt a i).1

/-- Exchange the disk with number `i`; nothing happens behind the end of the list. -/
def swap (a : BlockAtom c b) (i : ℕ) (E : S13.TaggedDisk) : BlockAtom c b :=
  if i < (blockDisks a).length then put a (place a i) E else a

theorem get_mem {a : BlockAtom c b} {i : ℕ} (hi : i < (blockDisks a).length) :
    (blockDisks a)[i]? = some (diskOf a i,place a i) := by
  simp [diskOf, place, blockDiskAt, List.getElem?_eq_getElem hi]

theorem place_shape {a : BlockAtom c b} {i : ℕ} (hi : i < (blockDisks a).length)
    (h : (place a i).1 = false) : (place a i).2.2 = 0 := by
  have h1 := List.mem_of_getElem? (get_mem hi)
  rw [blockDisks_split, List.mem_append] at h1
  rcases h1 with h1 | h1
  · simp only [terminalList, List.mem_ofFn] at h1
    obtain ⟨q, hq⟩ := h1
    rw [← (Prod.mk.inj hq).2]
  · simp only [sweepList, List.mem_mergeSort, List.mem_flatMap, List.mem_ofFn] at h1
    obtain ⟨r, -, q, hq⟩ := h1
    rw [← (Prod.mk.inj hq).2] at h
    simp at h

theorem same_perimeter {a : BlockAtom c b} {i : ℕ} (hi : i < (blockDisks a).length)
    {E : S13.TaggedDisk} (hE : E.1 = (diskOf a i).1) :
    ∀ d ∈ blockDisks a, d.2 = place a i → d.1.1 = E.1 := by
  intro d hd ht
  have h1 := List.mem_of_getElem? (get_mem hi)
  have h2 : d = (diskOf a i,place a i) :=
    List.inj_on_of_nodup_map (P1118.tags_nodup a) hd h1 ht
  rw [h2, hE]

theorem swap_disks {a : BlockAtom c b} {i : ℕ} (hi : i < (blockDisks a).length)
    {E : S13.TaggedDisk} (hE : E.1 = (diskOf a i).1) :
    blockDisks (swap a i E) = (blockDisks a).map (putDisk (place a i) E) := by
  unfold swap
  rw [ite_eq_left hi]
  exact blockDisks_put a _ E (place_shape hi) (same_perimeter hi hE)

theorem swap_at {a : BlockAtom c b} {i : ℕ} (hi : i < (blockDisks a).length)
    {E : S13.TaggedDisk} (hE : E.1 = (diskOf a i).1) :
    blockDiskAt (swap a i E) i = (E,place a i) := by
  unfold blockDiskAt
  rw [swap_disks hi hE, List.getElem?_map, get_mem hi]
  simp [putDisk]

theorem put_twice (a : BlockAtom c b) (t : Bool × ℕ × ℕ) (D E : S13.TaggedDisk) :
    put (put a t E) t D = put a t D := by
  obtain ⟨f, r, k⟩ := t
  cases f with
  | false =>
    rw [put_terminal, put_terminal, put_terminal]
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases hj : j.val = r <;> simp [hj]
  | true =>
    have key : putStep (put a (true,r,k) E) r k D = putStep a r k D := by
      funext j m
      change (if _ then ((putStep a r k E j m).1,((putStep a r k E j m).2.1,D))
        else putStep a r k E j m) = _
      unfold putStep
      by_cases hj : j.val = r ∧ m.val = k
      · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]
      · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj]
    rw [put_sweep, key]
    rfl

/-- The place `t` is in the block and contains `D`. -/
theorem put_same (a : BlockAtom c b) (t : Bool × ℕ × ℕ) (D : S13.TaggedDisk)
    (h : (D,t) ∈ blockDisks a) : put a t D = a := by
  obtain ⟨f, s, k⟩ := t
  rw [blockDisks_split, List.mem_append] at h
  rcases h with h | h
  · simp only [terminalList, List.mem_ofFn, Prod.mk.injEq] at h
    obtain ⟨q, hq, rfl, rfl, rfl⟩ := h
    rw [put_terminal]
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases hj : j.val = q.val
    · obtain rfl := Fin.ext hj
      simp [hq]
    · simp [hj]
  · simp only [sweepList, List.mem_mergeSort, List.mem_flatMap, List.mem_ofFn, Prod.mk.injEq] at h
    obtain ⟨p, -, q, hq, rfl, rfl, rfl⟩ := h
    have key : putStep a p.val q.val D = a.1.1.1.2 := by
      funext j m
      unfold putStep
      by_cases hj : j.val = p.val ∧ m.val = q.val
      · obtain ⟨h1, h2⟩ := hj
        cases Fin.ext h1
        cases Fin.ext h2
        simp only [and_self, ite_true]
        rw [← hq]
      · simp only [hj, ite_false]
    rw [put_sweep, key]

theorem swap_swap {a : BlockAtom c b} {i : ℕ} {E : S13.TaggedDisk}
    (hE : E.1 = (diskOf a i).1) : swap (swap a i E) i (diskOf a i) = a := by
  by_cases hi : i < (blockDisks a).length
  · have h1 : i < (blockDisks (swap a i E)).length := by
      rw [swap_disks hi hE, List.length_map]; exact hi
    have h2 : place (swap a i E) i = place a i := by unfold place; rw [swap_at hi hE]; rfl
    have h3 : swap (swap a i E) i (diskOf a i) =
        put (swap a i E) (place (swap a i E) i) (diskOf a i) := by
      conv_lhs => rw [swap]
      exact ite_eq_left h1
    have h4 : swap a i E = put a (place a i) E := by rw [swap]; exact ite_eq_left hi
    rw [h3, h2, h4]
    rw [put_twice]
    exact put_same a _ _ (List.mem_of_getElem? (get_mem hi))
  · simp [swap, hi]

/-- Behind the end of the list there is the point disk only. -/
theorem outside {a : BlockAtom c b} {i : ℕ} (hi : ¬ i < (blockDisks a).length)
    {E : S13.TaggedDisk} (hE : E.1 = (diskOf a i).1) : E = diskOf a i := by
  have h : diskOf a i = ⟨0,S03.pointDisk⟩ := by
    simp [diskOf, blockDiskAt, List.getElem?_eq_none (not_lt.1 hi)]
  rw [h] at hE ⊢
  obtain ⟨n, D⟩ := E
  obtain rfl : n = 0 := hE
  rw [S03.disk_zero_unique D]

theorem swap_disk {a : BlockAtom c b} {i : ℕ} {E : S13.TaggedDisk}
    (hE : E.1 = (diskOf a i).1) : diskOf (swap a i E) i = E := by
  by_cases hi : i < (blockDisks a).length
  · unfold diskOf; rw [swap_at hi hE]
  · rw [outside hi hE]; simp [swap, hi]

end CriticalFK.P967
