import CriticalFK.P1925Defs

/-! P2019. Transport values of an interface against a list of slots which grows by one slot at its end. All lists are lists of slots with the
place of each slot (`zipIdx`); an interface `I` is sorted by its numbers and names each slot once. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2019
open I01
open P1925 (Step)

/-- Sorted by the numbers, each slot at most once. -/
structure Neat (I : List (ℕ × ℕ)) : Prop where
  up : I.Pairwise fun a b => a.2 < b.2
  once : (I.map Prod.fst).Nodup

theorem Neat.nil : Neat [] := ⟨.nil, .nil⟩

theorem neat_zip {L : List ℕ} (h : L.Nodup) (p : ℕ × ℕ → Bool) : Neat (L.zipIdx.filter p) := by
  constructor
  · refine List.Pairwise.filter _ ?_
    rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]
    exact List.pairwise_lt_range'
  · refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
    rw [List.zipIdx_map_fst]; exact h

variable {I : List (ℕ × ℕ)}

theorem Neat.fst (h : Neat I) {l i j : ℕ} (h1 : (l, i) ∈ I) (h2 : (l, j) ∈ I) : i = j :=
  congrArg Prod.snd (List.inj_on_of_nodup_map h.once h1 h2 rfl)

theorem Neat.snd (h : Neat I) {l l' i : ℕ} (h1 : (l, i) ∈ I) (h2 : (l', i) ∈ I) : l = l' := by
  have : (I.map Prod.snd).Nodup := by
    have := (List.pairwise_map (f := Prod.snd) (R := (· < ·))).2 h.up
    exact this.imp fun h => h.ne
  exact congrArg Prod.fst (List.inj_on_of_nodup_map this h1 h2 rfl)

/-- Two slots with neighbouring numbers are neighbours. -/
theorem split_two : ∀ {I : List (ℕ × ℕ)}, I.Pairwise (fun a b => a.2 < b.2) → ∀ {a b i}, (a, i) ∈ I → (b, i + 1) ∈ I →
    ∃ I1 I2, I = I1 ++ (a, i) :: (b, i + 1) :: I2 := by
  intro I
  induction I with
  | nil => intro _ a b i h; simp at h
  | cons c I ih =>
    intro hp a b i h1 h2
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 h1 with rfl | h1
    · have h2 : (b, i + 1) ∈ I := (List.mem_cons.1 h2).resolve_left fun h => by simp at h
      cases I with
      | nil => simp at h2
      | cons d I =>
        rcases List.mem_cons.1 h2 with rfl | h3
        · exact ⟨[], I, rfl⟩
        · have q1 := p1 d (by simp)
          have q2 := (List.pairwise_cons.1 p2).1 _ h3
          simp only at q1 q2; omega
    · have h2 : (b, i + 1) ∈ I := (List.mem_cons.1 h2).resolve_left fun h => by
        have := p1 _ h1
        rw [← h] at this; simp only at this; omega
      obtain ⟨I1, I2, rfl⟩ := ih p2 h1 h2
      exact ⟨c :: I1, I2, rfl⟩

/-- The sign of the direction. -/
def sg (r : Bool) : ℤ := if r then -1 else 1

/-- Values against a list of slots. -/
def vals (I : List (ℕ × ℕ)) (L : List ℕ) (r : Bool) : List ℤ :=
  (I.filter fun a => a.1 ∈ L).map fun a => (L.idxOf a.1 : ℤ) - sg r * a.2

theorem filter_zip {L : List ℕ} (hL : L.Nodup) (l : ℕ) : L.zipIdx.filter (fun b => b.1 = l) = if l ∈ L then [(l, L.idxOf l)] else [] := by
  have key : ∀ (L : List ℕ) (k : ℕ), L.Nodup → (L.zipIdx k).filter (fun b => b.1 = l) = if l ∈ L then [(l, k + L.idxOf l)] else [] := by
    intro L
    induction L with
    | nil => intro k _; simp
    | cons a L ih =>
      intro k h
      obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
      rw [List.zipIdx_cons, List.filter_cons, ih _ h2]
      by_cases e : a = l
      · subst e; simp [h1]
      · have e' : ¬ l = a := fun h => e h.symm
        simp only [e, decide_false, Bool.false_eq_true, ite_false, List.mem_cons, e', false_or, List.idxOf_cons_ne _ e]
        split_ifs
        · congr 2; omega
        · rfl
  simpa using key L 0 hL

theorem values_eq {L : List ℕ} (hL : L.Nodup) (r : Bool) : transportValues I L.zipIdx r = (vals I L r).dedup := by
  unfold transportValues vals
  congr 1
  induction I with
  | nil => rfl
  | cons a I ih =>
    rw [List.flatMap_cons, ih, List.filter_cons, filter_zip hL]
    by_cases h : a.1 ∈ L <;> simp [h, sg]

theorem dedup_two (A B : List ℤ) (t : ℤ) : (A ++ t :: t :: B).dedup = (A ++ t :: B).dedup := by
  have h : (t :: t :: B).dedup = (t :: B).dedup := List.dedup_cons_of_mem (by simp)
  rw [List.dedup_append, h, ← List.dedup_append]

section grow
variable {L : List ℕ} {u v : ℕ}

theorem vals_miss (h : ∀ i, (v, i) ∉ I) (r : Bool) : vals I (L ++ [v]) r = vals I L r := by
  have e : (I.filter fun a => a.1 ∈ L ++ [v]) = I.filter fun a => a.1 ∈ L := by
    refine List.filter_congr fun a ha => ?_
    have : a.1 ≠ v := fun e => h a.2 (e ▸ ha)
    simp [this]
  unfold vals
  rw [e]
  refine List.map_congr_left fun a ha => ?_
  rw [List.idxOf_append_of_mem (by simpa using (List.mem_filter.1 ha).2)]

/-- The new slot has the value of the last one, in the right direction. -/
theorem vals_grow (hI : Neat I) (hL : (L ++ [u, v]).Nodup) {up : Bool} (h : Step up I u v) :
    (vals I (L ++ [u, v]) (!up)).dedup = (vals I (L ++ [u]) (!up)).dedup := by
  have e0 : L ++ [u, v] = (L ++ [u]) ++ [v] := by simp
  rcases h with h | ⟨i, h⟩
  · rw [e0, vals_miss fun i => (h i).2]
  have hn := List.nodup_append.1 hL
  have huL : u ∉ L := fun h => hn.2.2 u h u (by simp) rfl
  have hvL : v ∉ L := fun h => hn.2.2 v h v (by simp) rfl
  have huv : u ≠ v := by have := hn.2.1; simp at this; exact this
  have iu : (L ++ [u]).idxOf u = L.length := by rw [List.idxOf_append_of_notMem huL]; simp
  have iu' : (L ++ [u, v]).idxOf u = L.length := by rw [List.idxOf_append_of_notMem huL]; simp
  have iv' : (L ++ [u, v]).idxOf v = L.length + 1 := by rw [List.idxOf_append_of_notMem hvL, List.idxOf_cons_ne _ huv]; simp
  -- away from v nothing changes
  have away : ∀ J : List (ℕ × ℕ), (∀ a ∈ J, a.1 ≠ v) → ∀ r, vals J (L ++ [u, v]) r = vals J (L ++ [u]) r := fun J hJ r => by
    rw [e0]; exact vals_miss (fun i hi => hJ _ hi rfl) r
  have app : ∀ (J K : List (ℕ × ℕ)) (M : List ℕ) r, vals (J ++ K) M r = vals J M r ++ vals K M r := fun J K M r => by simp [vals]
  have two : ∀ (I1 I2 : List (ℕ × ℕ)) (a b : ℕ × ℕ), I = I1 ++ a :: b :: I2 → (∀ c ∈ I1, c.1 ≠ a.1 ∧ c.1 ≠ b.1) ∧ ∀ c ∈ I2, c.1 ≠ a.1 ∧ c.1 ≠ b.1 := by
    rintro I1 I2 a b rfl
    have h := hI.once
    simp only [List.map_append, List.map_cons] at h
    obtain ⟨-, h2, h3⟩ := List.nodup_append.1 h
    obtain ⟨h4, h5⟩ := List.nodup_cons.1 h2
    obtain ⟨h6, -⟩ := List.nodup_cons.1 h5
    refine ⟨fun c hc => ⟨h3 _ (List.mem_map_of_mem hc) _ (by simp), h3 _ (List.mem_map_of_mem hc) _ (by simp)⟩, fun c hc => ⟨fun e => ?_, fun e => ?_⟩⟩
    · exact h4 (List.mem_cons_of_mem _ (e ▸ List.mem_map_of_mem hc))
    · exact h6 (e ▸ List.mem_map_of_mem hc)
  cases up with
  | true =>
    obtain ⟨h1, h2⟩ : (u, i) ∈ I ∧ (v, i + 1) ∈ I := by simpa using h
    obtain ⟨I1, I2, rfl⟩ := split_two hI.up h1 h2
    obtain ⟨t1, t2⟩ := two _ _ _ _ rfl
    have e1 : vals ((u, i) :: (v, i + 1) :: I2) (L ++ [u, v]) (!true) = ((L.length : ℤ) - i) :: ((L.length : ℤ) - i) :: vals I2 (L ++ [u]) (!true) := by
      rw [← away I2 (fun a ha => (t2 a ha).2)]
      simp [vals, iu', iv', sg]
    have e2 : vals ((u, i) :: (v, i + 1) :: I2) (L ++ [u]) (!true) = ((L.length : ℤ) - i) :: vals I2 (L ++ [u]) (!true) := by
      simp [vals, iu, sg, hvL, huv.symm]
    rw [app, app, e1, e2, away I1 fun a ha => (t1 a ha).2, dedup_two]
  | false =>
    obtain ⟨h1, h2⟩ : (u, i + 1) ∈ I ∧ (v, i) ∈ I := by simpa using h
    obtain ⟨I1, I2, rfl⟩ := split_two hI.up h2 h1
    obtain ⟨t1, t2⟩ := two _ _ _ _ rfl
    have e1 : vals ((v, i) :: (u, i + 1) :: I2) (L ++ [u, v]) (!false) = ((L.length : ℤ) + 1 + i) :: ((L.length : ℤ) + 1 + i) :: vals I2 (L ++ [u]) (!false) := by
      rw [← away I2 (fun a ha => (t2 a ha).1)]
      simp [vals, iu', iv', sg]; ring
    have e2 : vals ((v, i) :: (u, i + 1) :: I2) (L ++ [u]) (!false) = ((L.length : ℤ) + 1 + i) :: vals I2 (L ++ [u]) (!false) := by
      simp [vals, iu, sg, hvL, huv.symm]; ring
    rw [app, app, e1, e2, away I1 fun a ha => (t1 a ha).1, dedup_two]
end grow

end CriticalFK.P2019
