import CriticalFK.P2019Lists

/-! P2019. The choice of the direction (`transportReversed`): the right direction has few values, the wrong one a new value at every slot. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2019
open I01
open P1925 (Step)

variable {I : List (ℕ × ℕ)} {L : List ℕ}

/-- The slot number p. -/
def at' (L : List ℕ) (p : ℕ) : ℕ := L[p]?.getD 0

theorem at_mem {p : ℕ} (h : p < L.length) : at' L p ∈ L := by
  unfold at'; rw [List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem at_idx (hL : L.Nodup) {p : ℕ} (h : p < L.length) : L.idxOf (at' L p) = p := by
  unfold at'; rw [List.getElem?_eq_getElem h]; exact hL.idxOf_getElem p h

theorem idx_at {l : ℕ} (h : l ∈ L) : at' L (L.idxOf l) = l := by
  unfold at'; rw [List.getElem?_idxOf h]; rfl

theorem at_inj (hL : L.Nodup) {p q : ℕ} (h : p < L.length) (h' : q < L.length) (e : at' L p = at' L q) : p = q := by
  rw [← at_idx hL h, e, at_idx hL h']

/-- Steps in the wrong direction. -/
def bad (I : List (ℕ × ℕ)) (up : Bool) (L : List ℕ) : Set ℕ := {p | p + 1 < L.length ∧ ¬ Step up I (at' L p) (at' L (p + 1))}

theorem bad_fin (up : Bool) : (bad I up L).Finite := (finite_Iio L.length).subset fun p hp => by have := hp.1; simp only [mem_Iio]; omega

theorem step_mem {up : Bool} {t t' : ℕ} (h : Step up I t t') : (∃ i, (t, i) ∈ I) ↔ ∃ i, (t', i) ∈ I := by
  rcases h with h | ⟨i, h⟩
  · exact ⟨fun ⟨i, hi⟩ => ((h i).1 hi).elim, fun ⟨i, hi⟩ => ((h i).2 hi).elim⟩
  · cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;> exact ⟨fun _ => ⟨_, h.2⟩, fun _ => ⟨_, h.1⟩⟩

theorem step_flip {up : Bool} {t t' : ℕ} (h : Step up I t t') : Step (!up) I t' t := by
  rcases h with h | ⟨i, h⟩
  · exact .inl fun i => (h i).symm
  · refine .inr ⟨i, ?_⟩
    cases up <;> simpa using h.symm

/-- The number of a slot. -/
def ix (I : List (ℕ × ℕ)) (l : ℕ) : ℕ := if h : ∃ i, (l, i) ∈ I then h.choose else 0

theorem ix_eq (hI : Neat I) {l i : ℕ} (h : (l, i) ∈ I) : ix I l = i := by
  have h' : ∃ i, (l, i) ∈ I := ⟨i, h⟩
  unfold ix; rw [dite_eq_left h']; exact hI.fst h'.choose_spec h

def val (I : List (ℕ × ℕ)) (L : List ℕ) (r : Bool) (p : ℕ) : ℤ := (p : ℤ) - sg r * ix I (at' L p)

theorem mem_vals (hI : Neat I) (hL : L.Nodup) {r : Bool} {t : ℤ} : t ∈ vals I L r ↔
    ∃ p < L.length, (∃ i, (at' L p, i) ∈ I) ∧ val I L r p = t := by
  unfold vals val
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨l, i⟩, ⟨h1, h2⟩, rfl⟩
    refine ⟨L.idxOf l, List.idxOf_lt_length_iff.2 h2, ?_, ?_⟩ <;> rw [idx_at h2]
    · exact ⟨i, h1⟩
    · rw [ix_eq hI h1]
  · rintro ⟨p, hp, ⟨i, hi⟩, rfl⟩
    exact ⟨_, ⟨hi, at_mem hp⟩, by rw [at_idx hL hp, ix_eq hI hi]⟩

theorem val_right (hI : Neat I) {up : Bool} {p : ℕ} (h : Step up I (at' L p) (at' L (p + 1))) (h' : ∃ i, (at' L p, i) ∈ I) :
    val I L (!up) (p + 1) = val I L (!up) p := by
  obtain ⟨j, hj⟩ := h'
  rcases h with h | ⟨i, h⟩
  · exact ((h j).1 hj).elim
  · unfold val
    cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;> rw [ix_eq hI h.1, ix_eq hI h.2] <;> simp [sg] <;> ring

theorem val_wrong (hI : Neat I) {up : Bool} {p : ℕ} (h : Step up I (at' L p) (at' L (p + 1))) (h' : ∃ i, (at' L p, i) ∈ I) :
    val I L up (p + 1) = val I L up p + 2 := by
  obtain ⟨j, hj⟩ := h'
  rcases h with h | ⟨i, h⟩
  · exact ((h j).1 hj).elim
  · unfold val
    cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;> rw [ix_eq hI h.1, ix_eq hI h.2] <;> simp [sg] <;> ring

/-- The right direction has few values. -/
theorem few (hI : Neat I) (hL : L.Nodup) (up : Bool) : (vals I L (!up)).dedup.length ≤ (bad I up L).ncard + 1 := by
  have key : ∀ k p, p + k + 1 = L.length → (∃ i, (at' L p, i) ∈ I) → ∃ q, (q ∈ bad I up L ∨ q = L.length - 1) ∧ val I L (!up) q = val I L (!up) p := by
    intro k
    induction k with
    | zero => intro p hp _; exact ⟨p, .inr (by omega), rfl⟩
    | succ k ih =>
      intro p hp hi
      by_cases hs : Step up I (at' L p) (at' L (p + 1))
      · obtain ⟨q, h1, h2⟩ := ih (p + 1) (by omega) ((step_mem hs).1 hi)
        exact ⟨q, h1, h2.trans (val_right hI hs hi)⟩
      · exact ⟨p, .inl ⟨by omega, hs⟩, rfl⟩
  have hsub : (vals I L (!up)).toFinset ⊆ (insert (L.length - 1) (bad_fin (I := I) (L := L) up).toFinset).image (val I L (!up)) := by
    intro t ht
    obtain ⟨p, hp, hi, rfl⟩ := (mem_vals hI hL).1 (List.mem_toFinset.1 ht)
    obtain ⟨q, h1, h2⟩ := key (L.length - 1 - p) p (by omega) hi
    refine Finset.mem_image.2 ⟨q, ?_, h2⟩
    rw [Finset.mem_insert, Finite.mem_toFinset]; tauto
  calc (vals I L (!up)).dedup.length = (vals I L (!up)).toFinset.card := (List.card_toFinset _).symm
    _ ≤ _ := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_insert_le _ _))
    _ = _ := by rw [Set.ncard_eq_toFinset_card _ (bad_fin up)]

/-- The wrong direction has many. -/
theorem many (hI : Neat I) (hL : L.Nodup) {up : Bool} {n s : ℕ} (hs : s + n < L.length)
    (h : ∀ p, s ≤ p → p < s + n → Step up I (at' L p) (at' L (p + 1))) (hi : ∃ i, (at' L s, i) ∈ I) :
    n + 1 ≤ (vals I L up).dedup.length := by
  have key : ∀ k ≤ n, (∃ i, (at' L (s + k), i) ∈ I) ∧ val I L up (s + k) = val I L up s + 2 * k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hi, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := h (s + k) (by omega) (by omega)
      refine ⟨(step_mem h3).1 h1, ?_⟩
      rw [← add_assoc, val_wrong hI h3 h1, h2]; push_cast; ring
  have hsub : (Finset.range (n + 1)).image (fun k : ℕ => val I L up s + 2 * k) ⊆ (vals I L up).toFinset := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    have hk := Finset.mem_range.1 hk
    obtain ⟨h1, h2⟩ := key k (by omega)
    exact List.mem_toFinset.2 ((mem_vals hI hL).2 ⟨s + k, by omega, h1, h2⟩)
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ fun a b h => by have h : val I L up s + 2 * (a : ℤ) = val I L up s + 2 * (b : ℤ) := h; omega, Finset.card_range, List.card_toFinset] at this
  exact this

/-- **The choice.** -/
theorem choice (hI : Neat I) (hL : L.Nodup) {up : Bool} {n s : ℕ} (hs : s + n < L.length)
    (h : ∀ p, s ≤ p → p < s + n → Step up I (at' L p) (at' L (p + 1))) (hi : ∃ i, (at' L s, i) ∈ I) (hb : (bad I up L).ncard + 1 ≤ n) :
    transportReversed I L.zipIdx = !up := by
  have h1 := few hI hL up
  have h2 := many hI hL hs h hi
  unfold transportReversed
  rw [values_eq hL, values_eq hL]
  cases up
  · simp only [Bool.not_false] at h1 ⊢; exact decide_eq_true (by omega)
  · simp only [Bool.not_true] at h1 ⊢; exact decide_eq_false (by omega)

/-- **One more slot at the end of the list** changes neither the choice nor the values. -/
theorem grow (hI : Neat I) {u v : ℕ} (hL : (L ++ [u, v]).Nodup) {up : Bool} {n s : ℕ} (hs : s + n = L.length)
    (h : ∀ p, s ≤ p → p ≤ s + n → Step up I (at' (L ++ [u, v]) p) (at' (L ++ [u, v]) (p + 1))) (hb : (bad I up (L ++ [u, v])).ncard + 1 ≤ n) :
    transportReversed I (L ++ [u, v]).zipIdx = transportReversed I (L ++ [u]).zipIdx ∧
      transportValues I (L ++ [u, v]).zipIdx (transportReversed I (L ++ [u]).zipIdx) =
        transportValues I (L ++ [u]).zipIdx (transportReversed I (L ++ [u]).zipIdx) := by
  have e0 : L ++ [u, v] = (L ++ [u]) ++ [v] := by simp
  have hL' : (L ++ [u]).Nodup := by rw [e0] at hL; exact (List.nodup_append.1 hL).1
  have au : at' (L ++ [u, v]) L.length = u := by simp [at']
  have av : at' (L ++ [u, v]) (L.length + 1) = v := by simp [at']
  have as : ∀ p ≤ L.length, at' (L ++ [u, v]) p = at' (L ++ [u]) p := fun p hp => by
    unfold at'; rw [e0, List.getElem?_append_left (by simp; omega)]
  by_cases hv : ∃ i, (v, i) ∈ I
  · have back : ∀ k ≤ n + 1, ∃ i, (at' (L ++ [u, v]) (s + (n + 1 - k)), i) ∈ I := by
      intro k
      induction k with
      | zero => intro _; rw [show s + (n + 1 - 0) = L.length + 1 by omega, av]; exact hv
      | succ k ih =>
        intro hk
        have h1 := h (s + (n + 1 - (k + 1))) (by omega) (by omega)
        rw [show s + (n + 1 - (k + 1)) + 1 = s + (n + 1 - k) by omega] at h1
        exact (step_mem h1).2 (ih (by omega))
    have hi := back (n + 1) le_rfl
    rw [Nat.sub_self, add_zero] at hi
    have c1 := choice hI hL (n := n) (s := s) (by simp; omega) (fun p h1 h2 => h p h1 h2.le) hi hb
    have hsub : bad I up (L ++ [u]) ⊆ bad I up (L ++ [u, v]) := by
      rintro p ⟨h1, h2⟩
      simp only [List.length_append, List.length_singleton] at h1
      exact ⟨by simp; omega, by rwa [as p (by omega), as (p + 1) (by omega)]⟩
    have c2 := choice hI hL' (n := n) (s := s) (up := up) (by simp; omega)
      (fun p h1 h2 => by rw [← as p (by omega), ← as (p + 1) (by omega)]; exact h p h1 h2.le) (by rwa [← as s (by omega)])
      ((Nat.add_le_add_right (Set.ncard_le_ncard hsub (bad_fin up)) 1).trans hb)
    refine ⟨c1.trans c2.symm, ?_⟩
    rw [c2, values_eq hL, values_eq hL']
    have h1 := h L.length (by omega) (by omega)
    rw [au, av] at h1
    exact vals_grow hI hL h1
  · push Not at hv
    have e : ∀ r, transportValues I (L ++ [u, v]).zipIdx r = transportValues I (L ++ [u]).zipIdx r := fun r => by
      rw [values_eq hL, values_eq hL', e0, vals_miss hv]
    exact ⟨by unfold transportReversed; rw [e, e], e _⟩

/-- Along a stretch where each step has some direction, the direction is one and the same. -/
theorem direct (hI : Neat I) (hL : L.Nodup) {up : Bool} {n s : ℕ} (hs : s + n < L.length)
    (h : ∀ p, s ≤ p → p < s + n → ∃ up', Step up' I (at' L p) (at' L (p + 1))) (hb : (bad I up L).ncard < n) :
    ∀ p, s ≤ p → p < s + n → Step up I (at' L p) (at' L (p + 1)) := by
  -- a step of the stretch which is not bad
  obtain ⟨p0, h1, h2, h3⟩ : ∃ p0, s ≤ p0 ∧ p0 < s + n ∧ Step up I (at' L p0) (at' L (p0 + 1)) := by
    by_contra hno
    push Not at hno
    have : (Finset.Ico s (s + n) : Set ℕ) ⊆ bad I up L := fun p hp => by
      simp only [Finset.coe_Ico, mem_Ico] at hp
      exact ⟨by omega, hno p hp.1 hp.2⟩
    have := Set.ncard_le_ncard this (bad_fin up)
    rw [Set.ncard_coe_finset, Nat.card_Ico] at this
    omega
  have turn : ∀ {p}, p + 2 < L.length → (∃ up', Step up' I (at' L p) (at' L (p + 1))) → (∃ up', Step up' I (at' L (p + 1)) (at' L (p + 2))) →
      (Step up I (at' L p) (at' L (p + 1)) ↔ Step up I (at' L (p + 1)) (at' L (p + 2))) := by
    rintro p hp ⟨a, ha⟩ ⟨b, hb⟩
    by_cases hm : ∃ i, (at' L (p + 1), i) ∈ I
    · have hne : at' L p ≠ at' L (p + 2) := fun e => by have := at_inj hL (by omega) hp e; omega
      obtain ⟨i, hi⟩ := hm
      have g1 : ∀ {c}, Step c I (at' L p) (at' L (p + 1)) → ∃ j, if c then j + 1 = i ∧ (at' L p, j) ∈ I else j = i ∧ (at' L p, j + 1) ∈ I := by
        rintro c (h | ⟨j, h⟩)
        · exact ((h i).2 hi).elim
        · refine ⟨j, ?_⟩
          cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> exact ⟨hI.fst h.2 hi, h.1⟩
      have g2 : ∀ {c}, Step c I (at' L (p + 1)) (at' L (p + 2)) → ∃ j, if c then j = i ∧ (at' L (p + 2), j + 1) ∈ I else j + 1 = i ∧ (at' L (p + 2), j) ∈ I := by
        rintro c (h | ⟨j, h⟩)
        · exact ((h i).1 hi).elim
        · refine ⟨j, ?_⟩
          cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> exact ⟨hI.fst h.1 hi, h.2⟩
      have hab : a = b := by
        obtain ⟨j, h1⟩ := g1 ha
        obtain ⟨j', h2⟩ := g2 hb
        cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h1 h2 ⊢
        · obtain ⟨rfl, h1⟩ := h1; obtain ⟨rfl, h2⟩ := h2; exact (hne (hI.snd h1 h2)).elim
        · obtain ⟨h0, h1⟩ := h1; obtain ⟨h0', h2⟩ := h2
          obtain rfl : j = j' := by omega
          exact (hne (hI.snd h1 h2)).elim
      subst hab
      constructor
      · intro h
        obtain ⟨j, h1⟩ := g1 h
        obtain ⟨j', h2⟩ := g1 ha
        have : a = up := by
          cases a <;> cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h1 h2 ⊢
          · have := hI.fst h1.2 h2.2; omega
          · have := hI.fst h1.2 h2.2; omega
        exact this ▸ hb
      · intro h
        obtain ⟨j, h1⟩ := g2 h
        obtain ⟨j', h2⟩ := g2 hb
        have : a = up := by
          cases a <;> cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h1 h2 ⊢
          · have := hI.fst h1.2 h2.2; omega
          · have := hI.fst h1.2 h2.2; omega
        exact this ▸ ha
    · have h1 := mt (step_mem ha).1 hm
      have h2 := mt (step_mem hb).2 hm
      push Not at hm h1 h2
      exact ⟨fun _ => .inl fun i => ⟨hm i, h2 i⟩, fun _ => .inl fun i => ⟨h1 i, hm i⟩⟩
  have fwd : ∀ k, p0 + k < s + n → Step up I (at' L (p0 + k)) (at' L (p0 + k + 1)) := by
    intro k
    induction k with
    | zero => intro _; exact h3
    | succ k ih => intro hk; exact (turn (by omega) (h (p0 + k) (by omega) (by omega)) (h (p0 + k + 1) (by omega) (by omega))).1 (ih (by omega))
  have bwd : ∀ k, s + k ≤ p0 → Step up I (at' L (p0 - k)) (at' L (p0 - k + 1)) := by
    intro k
    induction k with
    | zero => intro _; exact h3
    | succ k ih =>
      intro hk
      have e : p0 - k = p0 - (k + 1) + 1 := by omega
      have h4 := ih (by omega)
      have h5 := h (p0 - k) (by omega) (by omega)
      rw [e] at h4 h5
      exact (turn (by omega) (h (p0 - (k + 1)) (by omega) (by omega)) h5).2 h4
  intro p g1 g2
  rcases le_total p0 p with g | g
  · have := fwd (p - p0) (by omega); rwa [show p0 + (p - p0) = p by omega] at this
  · have := bwd (p0 - p) (by omega); rwa [show p0 - (p0 - p) = p by omega] at this

end CriticalFK.P2019
