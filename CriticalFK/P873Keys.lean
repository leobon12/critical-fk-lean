import CriticalFK.P873Leaf

/-! P873: the explicit schedule of one caller, written from its list of cuts, and its mark keys.
`g 0 m` is the key of the clock cut number `m`, `g (m+1) i` that of the cut number `i` of the ring
at the cut number `m`. With an injective `g` one key cuts one axis at one place (`keyed_marks`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P873
open I01
open P872 (Cut)

/-- The `D + 1` cuts of a ring word: its ends and narrow neutral windows around `i / D`. -/
def ringCut (D i : ℕ) : MosaicTime :=
  if i = 0 then .start else if D ≤ i then .stop
  else .mark ((4 * i - 1 : ℚ) / (4 * D)) ((4 * i + 1 : ℚ) / (4 * D)) i

/-- The requests for one designated jump: one bridge, or `D` consecutive slices of the ring. -/
def jumpRequests (n : S12.Address) (κ : ℚ) (D : ℕ) (face : Bool) : MosaicRequests :=
  if face then (List.range D).map fun i => .chunk n κ (ringCut D i) (ringCut D (i + 1))
  else [.bridge n κ]

/-- The same requests with the mark keys `θ i` in place of `i`. -/
def jumpAt (θ : ℕ → ℕ) (n : S12.Address) (κ : ℚ) (D : ℕ) (face : Bool) : MosaicRequests :=
  (jumpRequests n κ D face).map (renReq id θ)

theorem jumpAt_plain (n κ D f) : jumpAt (fun i => i) n κ D f = jumpRequests n κ D f := by
  have ht : ∀ t, renTime id (fun i => i) t = t := fun t => by cases t <;> rfl
  have h : ∀ r, renReq id (fun i => i) r = r := fun r => by cases r <;> simp [renReq, ht]
  rw [jumpAt, funext h, List.map_id']

/-- The schedule of the caller `n`: a sweep up to each cut, the jumps, a terminal at the end.
`prev` is the end of the last operation, `o` the number of the next request, `m` that of the next cut. -/
def schedule (g : ℕ → ℕ → ℕ) (n : S12.Address) (κ : ℚ) (D : ℕ) :
    MosaicTime → ℕ → ℕ → List Cut → MosaicRequests
  | prev, _, _, [] => [.terminal n prev]
  | prev, o, m, .time lo hi :: cs =>
      .sweep n prev (.mark lo hi (g 0 m)) :: schedule g n κ D (.mark lo hi (g 0 m)) (o + 1) (m + 1) cs
  | prev, o, m, .jump f _ :: cs =>
      .sweep n prev (.beforeJump (o + 1)) :: (jumpAt (g (m + 1)) n κ D f ++
        schedule g n κ D (.afterJump (o + 1)) (o + 1 + (jumpAt (g (m + 1)) n κ D f).length) (m + 1) cs)

/-- The ranks which belong to `schedule`. -/
def ranks (D : ℕ) : List Cut → List ℕ
  | [] => [0]
  | .time _ _ :: cs => 0 :: ranks D cs
  | .jump f r :: cs => 0 :: (List.replicate (if f then D else 1) r ++ ranks D cs)

def keyedBlock (g : ℕ → ℕ → ℕ) (n : S12.Address) (κ : ℚ) (D : ℕ) (cuts : List Cut) : Block :=
  ⟨schedule g n κ D .start 0 0 cuts, ranks D cuts⟩

/-- The keys of the caller `n`. -/
def ownKeys (n : S12.Address) (a i : ℕ) : ℕ := Nat.pair (ownKey n) (Nat.pair a i)

theorem ownKeys_injective (n : S12.Address) {a i a' i' : ℕ} (h : ownKeys n a i = ownKeys n a' i') :
    a = a' ∧ i = i' := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2

/-- The block with the plain keys: the clock and the rings share their numbers, so this block alone does
not satisfy `Block.Marks`. Used by `P1154`, where one block is looked at. -/
def chartBlock (n : S12.Address) (κ : ℚ) (D : ℕ) (cuts : List Cut) : Block :=
  keyedBlock (fun _ i => i) n κ D cuts

/-- The labels of the children behind the designated jumps. -/
def cutLabel (κ' : ℚ) : Cut → Option ℕ
  | .time _ _ => none
  | .jump f r => some (Encodable.encode (f, κ', r))

def kidLabels (κ' : ℚ) (cuts : List Cut) : Finset ℕ := (cuts.filterMap (cutLabel κ')).toFinset

theorem jumpRequests_length (n κ D f) :
    (jumpRequests n κ D f).length = if f then D else 1 := by
  unfold jumpRequests
  split_ifs <;> simp

theorem jumpAt_length (θ n κ D f) : (jumpAt θ n κ D f).length = if f then D else 1 := by
  rw [jumpAt, List.length_map, jumpRequests_length]

theorem mem_jumpRequests {n κ D f r} (h : r ∈ jumpRequests n κ D f) :
    r.address = n ∧ r.isJump = true ∧ (∀ a, r ≠ .fresh a) ∧ ¬ IsCentral r := by
  unfold jumpRequests at h
  split_ifs at h
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    simp [MosaicRequest.address, MosaicRequest.isJump, IsCentral]
  · rw [List.mem_singleton] at h
    subst h
    simp [MosaicRequest.address, MosaicRequest.isJump, IsCentral]

/-- What stands in `jumpAt`. -/
theorem mem_jumpAt {θ n κ D f r} (h : r ∈ jumpAt θ n κ D f) :
    (f = true ∧ ∃ i < D, r = .chunk n κ (renTime id θ (ringCut D i)) (renTime id θ (ringCut D (i + 1)))) ∨
      (f = false ∧ r = .bridge n κ) := by
  unfold jumpAt jumpRequests at h
  cases f
  · simp only [Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, List.mem_singleton] at h
    exact Or.inr ⟨rfl, h⟩
  · simp only [ite_true, List.map_map, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact Or.inl ⟨rfl, i, hi, rfl⟩

theorem jumpAt_plainly {θ n κ D f r} (h : r ∈ jumpAt θ n κ D f) :
    r.address = n ∧ r.isJump = true ∧ (∀ a, r ≠ .fresh a) ∧ ¬ IsCentral r := by
  rcases mem_jumpAt h with ⟨-, i, -, rfl⟩ | ⟨-, rfl⟩ <;>
    simp [MosaicRequest.address, MosaicRequest.isJump, IsCentral]

theorem schedule_ranks (g n κ D) : ∀ (cs : List Cut) (prev o m),
    (ranks D cs).length = (schedule g n κ D prev o m cs).length ∧
    ∀ (i : ℕ) (r : MosaicRequest), (schedule g n κ D prev o m cs)[i]? = some r →
      (r.isJump = false → (ranks D cs)[i]? = some 0) ∧
      r.address = n ∧ (∀ a, r ≠ .fresh a) ∧ ¬ IsCentral r
  | [], prev, o, m => by
    refine ⟨rfl, fun i r h => ?_⟩
    rcases i with - | i
    · simp only [schedule, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [ranks, MosaicRequest.address, IsCentral]
    · simp [schedule] at h
  | .time lo hi :: cs, prev, o, m => by
    obtain ⟨h1, h2⟩ := schedule_ranks g n κ D cs (.mark lo hi (g 0 m)) (o + 1) (m + 1)
    refine ⟨by simp [ranks, schedule, h1], fun i r h => ?_⟩
    rcases i with - | i
    · simp only [schedule, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [ranks, MosaicRequest.address, IsCentral]
    · simp only [schedule, List.getElem?_cons_succ] at h
      simpa [ranks] using h2 i r h
  | .jump f k :: cs, prev, o, m => by
    obtain ⟨h1, h2⟩ := schedule_ranks g n κ D cs (.afterJump (o + 1))
      (o + 1 + (jumpAt (g (m + 1)) n κ D f).length) (m + 1)
    refine ⟨by simp [ranks, schedule, h1, jumpAt_length], fun i r h => ?_⟩
    rcases i with - | i
    · simp only [schedule, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [ranks, MosaicRequest.address, IsCentral]
    · simp only [schedule, List.getElem?_cons_succ] at h
      simp only [ranks, List.getElem?_cons_succ]
      rcases Nat.lt_or_ge i (jumpAt (g (m + 1)) n κ D f).length with hi | hi
      · rw [List.getElem?_append_left hi] at h
        obtain ⟨h3, h4, h5, h6⟩ := jumpAt_plainly (List.mem_of_getElem? h)
        exact ⟨fun h7 => by simp [h4] at h7, h3, h5, h6⟩
      · rw [List.getElem?_append_right hi] at h
        rw [List.getElem?_append_right
          (by rw [List.length_replicate, ← jumpAt_length (g (m + 1)) n κ D f]; exact hi),
          List.length_replicate, ← jumpAt_length (g (m + 1)) n κ D f]
        exact h2 _ r h

theorem keyed_named (g n κ D cuts) : (keyedBlock g n κ D cuts).Named n := by
  obtain ⟨h1, h2⟩ := schedule_ranks g n κ D cuts .start 0 0
  refine ⟨⟨h1, fun i r hi => (h2 i r hi).1, fun r hr => ?_⟩, fun r hr => ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    exact (h2 i r hi).2.2.1
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    exact ⟨(h2 i r hi).2.1, (h2 i r hi).2.2.2⟩

theorem chartBlock_named (n κ D cuts) : (chartBlock n κ D cuts).Named n := keyed_named _ n κ D cuts

/-- The mark `lo hi k` cuts the axis `A`: it is a time cut on the clock, or a cut of one ring. -/
def Source (g : ℕ → ℕ → ℕ) (n : S12.Address) (κ : ℚ) (D : ℕ) (cuts : List Cut)
    (A : ℕ × S12.Address × ℚ × ℕ) (lo hi : ℚ) (k : ℕ) : Prop :=
  (∃ m, cuts[m]? = some (.time lo hi) ∧ k = g 0 m ∧ A = (0, n, 0, 0)) ∨
    ∃ m ρ i : ℕ, cuts[m]? = some (.jump true ρ) ∧ k = g (m + 1) i ∧ A = (1, n, κ, ρ) ∧
      lo = (4 * i - 1 : ℚ) / (4 * D) ∧ hi = (4 * i + 1 : ℚ) / (4 * D)

theorem ringCut_mark {θ : ℕ → ℕ} {D i k : ℕ} {lo hi : ℚ}
    (h : MosaicTime.mark lo hi k = renTime id θ (ringCut D i)) :
    k = θ i ∧ lo = (4 * i - 1 : ℚ) / (4 * D) ∧ hi = (4 * i + 1 : ℚ) / (4 * D) := by
  unfold ringCut at h
  split_ifs at h
  · cases h
  · cases h
  · simp only [renTime, MosaicTime.mark.injEq] at h
    exact ⟨h.2.2, h.1, h.2.1⟩

theorem schedule_source {g n κ D} {cuts : List Cut} : ∀ (cs : List Cut) (prev : MosaicTime) (o m : ℕ),
    (∀ (k : ℕ) (c : Cut), cs[k]? = some c → cuts[m + k]? = some c) →
    (∀ lo hi k, prev = .mark lo hi k → Source g n κ D cuts (0, n, 0, 0) lo hi k) →
    ∀ (i : ℕ) (r : MosaicRequest), (schedule g n κ D prev o m cs)[i]? = some r →
      ∀ lo hi k, MosaicTime.mark lo hi k ∈ r.times →
        Source g n κ D cuts (markAxis ((ranks D cs)[i]?.getD 0) r) lo hi k
  | [], prev, o, m, _, hp, i, r, h, lo, hi, k, hk => by
    rcases i with - | i
    · simp only [schedule, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [MosaicRequest.times, List.mem_singleton] at hk
      exact hp lo hi k hk.symm
    · simp [schedule] at h
  | .time lo' hi' :: cs, prev, o, m, hc, hp, i, r, h, lo, hi, k, hk => by
    have hn : ∀ lo hi k, MosaicTime.mark lo' hi' (g 0 m) = .mark lo hi k →
        Source g n κ D cuts (0, n, 0, 0) lo hi k := by
      intro lo hi k h
      simp only [MosaicTime.mark.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Or.inl ⟨m, hc 0 _ rfl, rfl, rfl⟩
    rcases i with - | i
    · simp only [schedule, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with hk | hk
      · exact hp lo hi k hk.symm
      · exact hn lo hi k hk.symm
    · simp only [schedule, List.getElem?_cons_succ] at h
      simp only [ranks, List.getElem?_cons_succ]
      refine schedule_source cs _ (o + 1) (m + 1) (fun k c h => ?_) hn i r h lo hi k hk
      rw [show m + 1 + k = m + (k + 1) by omega]
      exact hc (k + 1) c h
  | .jump f ρ :: cs, prev, o, m, hc, hp, i, r, h, lo, hi, k, hk => by
    rcases i with - | i
    · simp only [schedule, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hk
      exact hp lo hi k hk.symm
    · simp only [schedule, List.getElem?_cons_succ] at h
      simp only [ranks, List.getElem?_cons_succ]
      have hl := jumpAt_length (g (m + 1)) n κ D f
      rcases Nat.lt_or_ge i (jumpAt (g (m + 1)) n κ D f).length with hi' | hi'
      · rw [List.getElem?_append_left hi'] at h
        rw [List.getElem?_append_left (by rw [List.length_replicate, ← hl]; exact hi'),
          List.getElem?_replicate, if_pos (by rw [← hl]; exact hi'), Option.getD_some]
        rcases mem_jumpAt (List.mem_of_getElem? h) with ⟨rfl, j, -, rfl⟩ | ⟨-, rfl⟩
        · simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with hk | hk
          · exact Or.inr ⟨m, ρ, j, hc 0 _ rfl, (ringCut_mark hk).1, rfl, (ringCut_mark hk).2⟩
          · exact Or.inr ⟨m, ρ, j + 1, hc 0 _ rfl, (ringCut_mark hk).1, rfl, (ringCut_mark hk).2⟩
        · simp [MosaicRequest.times] at hk
      · rw [List.getElem?_append_right hi'] at h
        rw [List.getElem?_append_right (by rw [List.length_replicate, ← hl]; exact hi'),
          List.length_replicate, ← hl]
        refine schedule_source cs _ _ (m + 1) (fun k c h => ?_) (fun _ _ _ h => by cases h) _ r h lo hi k hk
        rw [show m + 1 + k = m + (k + 1) by omega]
        exact hc (k + 1) c h

/-- **One key cuts one axis at one place**, and all keys belong to the caller. -/
theorem keyed_marks (n κ D cuts) : (keyedBlock (ownKeys n) n κ D cuts).Marks (ownKey n) := by
  have H := schedule_source (g := ownKeys n) (n := n) (κ := κ) (D := D) (cuts := cuts) cuts .start 0 0
    (fun k c h => by rwa [Nat.zero_add]) (fun _ _ _ h => by cases h)
  refine ⟨fun i j a b hi hj lo hi' lo' hi'' k h h' => ?_, fun r hr lo hi k h => ?_⟩
  · rcases H i a hi _ _ _ h with ⟨m, h1, h2, h3⟩ | ⟨m, ρ, s, h1, h2, h3, h4, h5⟩ <;>
      rcases H j b hj _ _ _ h' with ⟨m', k1, k2, k3⟩ | ⟨m', ρ', s', k1, k2, k3, k4, k5⟩ <;>
      obtain ⟨e1, e2⟩ := ownKeys_injective n (h2.symm.trans k2)
    · subst e2
      have h6 := Option.some.inj (h1.symm.trans k1)
      simp only [P872.Cut.time.injEq] at h6
      exact ⟨h6.1, h6.2, h3.trans k3.symm⟩
    · omega
    · omega
    · obtain rfl : m = m' := by omega
      subst e2
      have h6 := Option.some.inj (h1.symm.trans k1)
      simp only [P872.Cut.jump.injEq, true_and] at h6
      subst h6
      exact ⟨h4.trans k4.symm, h5.trans k5.symm, h3.trans k3.symm⟩
  · obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hr
    rcases H i r hi' _ _ _ h with ⟨m, -, rfl, -⟩ | ⟨m, ρ, s, -, rfl, -⟩ <;> simp [ownKeys]

end CriticalFK.P873
