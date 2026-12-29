import CriticalFK.P2019Choice
import CriticalFK.P2019Ports

/-! P2019. One step of a target on the rim B from the place T to T + 1, for lists only: the two lists of a disk which is kept whole, and an interface
which meets the rim near T in one direction. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2019
open I01
open P1925 (Step)

/-- The two lists of a disk which is kept whole, target at the place T. -/
def near (B : List ℕ) (T : ℕ) : List ℕ := B.take (T + 1)
def far (B : List ℕ) (T : ℕ) : List ℕ := at' B 0 :: (B.drop (T + 1)).reverse

section lists
variable {B : List ℕ} {T : ℕ}

theorem drop_at {p : ℕ} (h : p < B.length) : B.drop p = at' B p :: B.drop (p + 1) := by
  rw [List.drop_eq_getElem_cons h]; simp [at', h]

theorem take_at {p : ℕ} (h : p < B.length) : B.take (p + 1) = B.take p ++ [at' B p] := by
  rw [List.take_add_one]; simp [at', h]

theorem near_eq (h : T < B.length) : near B T = B.take T ++ [at' B T] := take_at h
theorem near_succ (h : T + 1 < B.length) : near B (T + 1) = B.take T ++ [at' B T, at' B (T + 1)] := by
  unfold near; rw [take_at h, take_at (by omega)]; simp
theorem far_succ (h : T + 2 < B.length) : far B (T + 1) = far B (T + 2) ++ [at' B (T + 2)] := by
  unfold far; rw [drop_at (p := T + 1 + 1) h]; simp
theorem far_eq (h : T + 2 < B.length) : far B T = far B (T + 2) ++ [at' B (T + 2), at' B (T + 1)] := by
  unfold far; rw [drop_at (p := T + 1) (by omega), drop_at (p := T + 1 + 1) h]; simp

theorem near_nodup (hB : B.Nodup) : (near B T).Nodup := hB.sublist (List.take_sublist _ _)

theorem far_nodup (hB : B.Nodup) (h : T < B.length) : (far B T).Nodup := by
  have h0 : B = at' B 0 :: B.drop 1 := by have := drop_at (B := B) (p := 0) (by omega); simpa using this
  have hB' := hB
  rw [h0] at hB'
  obtain ⟨h1, h2⟩ := List.nodup_cons.1 hB'
  refine List.nodup_cons.2 ⟨fun h => h1 ?_, List.nodup_reverse.2 (hB.sublist (List.drop_sublist _ _))⟩
  have h := List.mem_reverse.1 h
  rw [show T + 1 = 1 + T by omega, ← List.drop_drop] at h
  exact List.mem_of_mem_drop h

theorem far_length (h : T < B.length) : (far B T).length = B.length - T := by simp [far]; omega

theorem near_at {p : ℕ} (hp : p ≤ T) : at' (near B T) p = at' B p := by
  unfold at' near; rw [List.getElem?_take, ite_eq_left (by omega)]

theorem far_at {p : ℕ} (h1 : 1 ≤ p) (h2 : p < B.length - T) : at' (far B T) p = at' B (B.length - p) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have h3 : p < (B.drop (T + 1)).length := by rw [List.length_drop]; omega
  unfold far
  simp only [at', List.getElem?_cons_succ]
  rw [List.getElem?_reverse h3, List.getElem?_drop, List.length_drop]
  congr 2; omega

theorem mem_near {z : ℕ} (h : z ∈ near B T) : z ∈ B := List.mem_of_mem_take h
theorem mem_far (h0 : 0 < B.length) {z : ℕ} (h : z ∈ far B T) : z ∈ B := by
  rcases List.mem_cons.1 h with rfl | h
  · exact at_mem h0
  · exact List.mem_of_mem_drop (List.mem_reverse.1 h)
end lists

/-- The interface I runs in the direction up along the rim B near T, and has at most C wrong steps on B. -/
structure Runs (I : List (ℕ × ℕ)) (B : List ℕ) (T C : ℕ) (up : Bool) : Prop where
  near : ∀ p, T ≤ p + (C + 3) → p ≤ T + (C + 4) → Step up I (at' B p) (at' B (p + 1))
  bad : (bad I up B).ncard ≤ C

section transport
variable {I : List (ℕ × ℕ)} {B : List ℕ} {T C : ℕ} {up : Bool}

theorem near_transport (hI : Neat I) (hB : B.Nodup) (h1 : C + 10 ≤ T) (h2 : T + (C + 10) < B.length) (H : Runs I B T C up) :
    transportReversed I (near B (T + 1)).zipIdx = transportReversed I (near B T).zipIdx ∧
      transportValues I (near B (T + 1)).zipIdx (transportReversed I (near B T).zipIdx) =
        transportValues I (near B T).zipIdx (transportReversed I (near B T).zipIdx) := by
  have hn := near_nodup (T := T + 1) hB
  have hl : (near B (T + 1)).length = T + 2 := by unfold near; rw [List.length_take]; omega
  have hb : bad I up (near B (T + 1)) ⊆ bad I up B := by
    rintro p ⟨g1, g2⟩
    rw [hl] at g1
    rw [near_at (by omega), near_at (by omega)] at g2
    exact ⟨by omega, g2⟩
  have hb := (Set.ncard_le_ncard hb (bad_fin up)).trans H.bad
  have hs : ∀ p, T - (C + 2) ≤ p → p ≤ T - (C + 2) + (C + 2) → Step up I (at' (near B (T + 1)) p) (at' (near B (T + 1)) (p + 1)) := by
    intro p g1 g2
    rw [near_at (by omega), near_at (by omega)]
    exact H.near p (by omega) (by omega)
  rw [near_succ (by omega)] at hn hb hs ⊢
  rw [near_eq (by omega)]
  exact grow hI hn (n := C + 2) (s := T - (C + 2)) (by rw [List.length_take]; omega) hs (by omega)

theorem far_transport (hI : Neat I) (hB : B.Nodup) (h1 : C + 10 ≤ T) (h2 : T + (C + 10) < B.length) (H : Runs I B T C up) :
    transportReversed I (far B (T + 1)).zipIdx = transportReversed I (far B T).zipIdx ∧
      transportValues I (far B (T + 1)).zipIdx (transportReversed I (far B T).zipIdx) =
        transportValues I (far B T).zipIdx (transportReversed I (far B T).zipIdx) := by
  have hn := far_nodup (T := T) hB (by omega)
  have hl : (far B T).length = B.length - T := far_length (by omega)
  have flip : ∀ p, 1 ≤ p → p + 1 < B.length - T → Step up I (at' B (B.length - p - 1)) (at' B (B.length - p - 1 + 1)) →
      Step (!up) I (at' (far B T) p) (at' (far B T) (p + 1)) := by
    intro p g1 g2 g3
    rw [far_at g1 (by omega), far_at (by omega) g2]
    rw [show B.length - p - 1 + 1 = B.length - p by omega] at g3
    exact step_flip g3
  have hb : bad I (!up) (far B T) ⊆ insert 0 ((fun p => B.length - p - 1) '' bad I up B) := by
    rintro p ⟨g1, g2⟩
    rw [hl] at g1
    rcases Nat.eq_zero_or_pos p with rfl | g3
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨B.length - p - 1, ⟨by omega, fun g => g2 (flip p g3 g1 g)⟩, by dsimp only; omega⟩
  have hb : (bad I (!up) (far B T)).ncard ≤ C + 1 := by
    refine (Set.ncard_le_ncard hb (((bad_fin up).image _).insert 0)).trans ((Set.ncard_insert_le _ _).trans ?_)
    exact Nat.add_le_add_right ((Set.ncard_image_le (bad_fin up)).trans H.bad) 1
  have hs : ∀ p, B.length - T - 2 - (C + 2) ≤ p → p ≤ B.length - T - 2 - (C + 2) + (C + 2) →
      Step (!up) I (at' (far B T) p) (at' (far B T) (p + 1)) := by
    intro p g1 g2
    exact flip p (by omega) (by omega) (H.near _ (by omega) (by omega))
  have hl2 := far_length (B := B) (T := T + 2) (by omega)
  rw [far_succ (T := T) (by omega), far_eq (T := T) (by omega)]
  rw [far_eq (T := T) (by omega)] at hn hb hs
  obtain ⟨k1, k2⟩ := grow hI hn (n := C + 2) (s := B.length - T - 2 - (C + 2)) (by rw [hl2]; omega) hs (by omega)
  rw [k1]
  exact ⟨rfl, k2.symm⟩
end transport

/-! ## The ports -/

theorem split_next {I1 I2 : List (ℕ × ℕ)} {b c j : ℕ} (h : (I1 ++ (b, j) :: I2).Pairwise fun a b => a.2 < b.2) (hc : (c, j + 1) ∈ I1 ++ (b, j) :: I2) :
    ∃ I3, I2 = (c, j + 1) :: I3 := by
  obtain ⟨-, h2, h3⟩ := List.pairwise_append.1 h
  obtain ⟨h4, h5⟩ := List.pairwise_cons.1 h2
  rcases List.mem_append.1 hc with hc | hc
  · have := h3 _ hc (b, j) (by simp); simp only at this; omega
  have hc : (c, j + 1) ∈ I2 := (List.mem_cons.1 hc).resolve_left fun h => by simp at h
  cases I2 with
  | nil => simp at hc
  | cons d I3 =>
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨I3, rfl⟩
    · have a1 := h4 d (by simp)
      have a2 := (List.pairwise_cons.1 h5).1 _ hc
      simp only at a1 a2; omega

/-- Five slots in a row. -/
theorem split_five {I : List (ℕ × ℕ)} (h : I.Pairwise fun a b => a.2 < b.2) {a b c d e j : ℕ} (h1 : (a, j) ∈ I) (h2 : (b, j + 1) ∈ I)
    (h3 : (c, j + 2) ∈ I) (h4 : (d, j + 3) ∈ I) (h5 : (e, j + 4) ∈ I) :
    ∃ I1 I2, I = (I1 ++ [(a, j)]) ++ (b, j + 1) :: (c, j + 2) :: (d, j + 3) :: (e, j + 4) :: I2 := by
  obtain ⟨I1, I2, rfl⟩ := split_two h h1 h2
  have r1 : I1 ++ (a, j) :: (b, j + 1) :: I2 = (I1 ++ [(a, j)]) ++ (b, j + 1) :: I2 := by simp
  rw [r1] at h h3 h4 h5
  obtain ⟨I3, rfl⟩ := split_next h h3
  have r2 : (I1 ++ [(a, j)]) ++ (b, j + 1) :: (c, j + 1 + 1) :: I3 = ((I1 ++ [(a, j)]) ++ [(b, j + 1)]) ++ (c, j + 2) :: I3 := by simp
  rw [r2] at h h4 h5
  obtain ⟨I4, rfl⟩ := split_next h h4
  have r3 : ((I1 ++ [(a, j)]) ++ [(b, j + 1)]) ++ (c, j + 2) :: (d, j + 2 + 1) :: I4 = (((I1 ++ [(a, j)]) ++ [(b, j + 1)]) ++ [(c, j + 2)]) ++ (d, j + 3) :: I4 := by simp
  rw [r3] at h h5
  obtain ⟨I5, rfl⟩ := split_next h h5
  exact ⟨I1, I5, by simp⟩

/-- An interface which runs along the rim near T has no end there. -/
theorem firm_move {I : List (ℕ × ℕ)} (hI : Neat I) {B : List ℕ} {T : ℕ} {up : Bool}
    (h : ∀ p, T ≤ p + 1 → p ≤ T + 2 → Step up I (at' B p) (at' B (p + 1))) (hT : 1 ≤ T) :
    Move (at' B T) (at' B (T + 1)) (at' B (T + 2)) (I.map Prod.fst) (I.map Prod.fst) := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le' hT
  have s0 := h T (by omega) (by omega)
  have s1 := h (T + 1) (by omega) (by omega)
  have s2 := h (T + 2) (by omega) (by omega)
  have s3 := h (T + 3) (by omega) (by omega)
  by_cases hm : ∃ i, (at' B T, i) ∈ I
  · obtain ⟨i, hi⟩ := hm
    have m1 := (step_mem s0).1 ⟨i, hi⟩
    have m2 := (step_mem s1).1 m1
    have m3 := (step_mem s2).1 m2
    have go : ∀ {t t'}, Step up I t t' → (∃ i, (t, i) ∈ I) → ∃ i, if up then (t, i) ∈ I ∧ (t', i + 1) ∈ I else (t, i + 1) ∈ I ∧ (t', i) ∈ I :=
      fun h ⟨i, hi⟩ => h.resolve_left fun h => (h i).1 hi
    obtain ⟨j0, g0⟩ := go s0 ⟨i, hi⟩
    obtain ⟨j1, g1⟩ := go s1 m1
    obtain ⟨j2, g2⟩ := go s2 m2
    obtain ⟨j3, g3⟩ := go s3 m3
    have hn := hI.once
    cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false] at g0 g1 g2 g3
    · obtain rfl : j0 = j1 + 1 := hI.fst g0.2 g1.1
      obtain rfl : j1 = j2 + 1 := hI.fst g1.2 g2.1
      obtain rfl : j2 = j3 + 1 := hI.fst g2.2 g3.1
      obtain ⟨I1, I2, e⟩ := split_five hI.up g3.2 g3.1 g2.1 g1.1 g0.1
      rw [e] at hn ⊢
      simp only [List.map_append, List.map_cons, List.map_nil] at hn ⊢
      exact .down hn (by simp) (by simp)
    · obtain rfl : j0 + 1 = j1 := hI.fst g0.2 g1.1
      obtain rfl : j0 + 1 + 1 = j2 := hI.fst g1.2 g2.1
      obtain rfl : j0 + 1 + 1 + 1 = j3 := hI.fst g2.2 g3.1
      obtain ⟨I1, I2, e⟩ := split_five hI.up g0.1 g0.2 g1.2 g2.2 g3.2
      rw [e] at hn ⊢
      simp only [List.map_append, List.map_cons, List.map_nil] at hn ⊢
      exact .up hn (by simp) (by simp)
  · have m1 := mt (step_mem s0).2 hm
    have m2 := mt (step_mem s1).2 m1
    have m3 := mt (step_mem s2).2 m2
    have no : ∀ {t}, (¬ ∃ i, (t, i) ∈ I) → t ∉ I.map Prod.fst := fun h h' => by
      obtain ⟨⟨a, i⟩, h1, rfl⟩ := List.mem_map.1 h'
      exact h ⟨i, h1⟩
    exact .off (no m1) (no m2) (no m3)

/-- An interface without numbers has no slot near T. -/
theorem zero_move {I : List (ℕ × ℕ)} (hI : ∀ a ∈ I, a.2 = 0) {B : List ℕ} {T : ℕ}
    (h : ∀ p, T ≤ p → p ≤ T + 2 → ∃ up, Step up I (at' B p) (at' B (p + 1))) :
    Move (at' B T) (at' B (T + 1)) (at' B (T + 2)) (I.map Prod.fst) (I.map Prod.fst) := by
  have no : ∀ p, T ≤ p → p ≤ T + 2 → at' B p ∉ I.map Prod.fst := by
    intro p h1 h2 h'
    obtain ⟨⟨a, i⟩, h3, h4⟩ := List.mem_map.1 h'
    simp only at h4; subst h4
    obtain ⟨up, h5 | ⟨j, h5⟩⟩ := h p h1 h2
    · exact (h5 i).1 h3
    · cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h5
      · have := hI _ h5.1; simp at this
      · have := hI _ h5.2; simp at this
  exact .off (no _ le_rfl (by omega)) (no _ (by omega) (by omega)) (no _ (by omega) le_rfl)

theorem near_move {B : List ℕ} (hB : B.Nodup) {T : ℕ} (hT : 1 ≤ T) (h : T + 2 < B.length) :
    Move (at' B T) (at' B (T + 1)) (at' B (T + 2)) (near B T) (near B (T + 1)) := by
  rw [near_eq (by omega), near_succ (by omega)]
  refine .here ?_ fun e => ?_
  · have := near_nodup (T := T + 2) hB
    unfold near at this
    rw [take_at h, take_at (by omega), take_at (by omega)] at this
    simpa using this
  · have := congrArg List.length e; simp at this; rcases this with h | h
    · omega
    · subst h; simp at *

theorem far_move {B : List ℕ} (hB : B.Nodup) {T : ℕ} (hT : 1 ≤ T) (h : T + 2 < B.length) :
    Move (at' B T) (at' B (T + 1)) (at' B (T + 2)) (far B T) (far B (T + 1)) := by
  rw [far_eq h, far_succ h]
  refine .there ?_ (by simp [far])
  obtain ⟨S, rfl⟩ := Nat.exists_eq_add_of_le' hT
  have := far_nodup (T := S) hB (by omega)
  unfold far at this
  rw [drop_at (p := S + 1) (by omega), drop_at (p := S + 1 + 1) (by omega), drop_at (p := S + 1 + 1 + 1) h] at this
  simpa [far] using this

end CriticalFK.P2019
