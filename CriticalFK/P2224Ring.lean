import CriticalFK.P2132Join
import CriticalFK.P2129Slice

/-! P2224: ways along a ring. The triangles of a ring stand in a cyclic word (`P2129.Ringed`); L steps of the loop change the number of the triangle by at most L modulo the length
of the word (`way`, `near`). Places on one side of a slice are numbered in the order of the word, without gaps between positions (`pos_gap`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2224
open I01 S03 P2129

section ring
variable {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {φ : Fin r.length → Bool → ST1.Flag n}

theorem next_cases {m : ℕ} (i : Fin m) : ((cyclicNext i).val = i.val + 1) ∨ ((cyclicNext i).val = 0 ∧ i.val + 1 = m) := by
  have := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) m with h | h
  · exact .inl (Nat.mod_eq_of_lt h)
  · have h : i.val + 1 = m := by omega
    refine .inr ⟨?_, h⟩
    simp only [cyclicNext, h, Nat.mod_self]

theorem prev_cases {m : ℕ} (i : Fin m) : ((cyclicPrev i).val + 1 = i.val) ∨ (i.val = 0 ∧ (cyclicPrev i).val + 1 = m) := by
  have := i.isLt
  simp only [cyclicPrev]
  rcases Nat.eq_zero_or_pos i.val with h | h
  · refine .inr ⟨h, ?_⟩
    rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · refine .inl ?_
    rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

theorem adj_seam (t : ST1.Flag n) : (ST1.interfaceGraph M.1.val M.2).Adj t (seam M t) := ⟨(P70.seam_ne M t).symm, Or.inl (Or.inr rfl)⟩
theorem adj_link (t : ST1.Flag n) : (ST1.interfaceGraph M.1.val M.2).Adj t (ST1.across M.1.val 1 t) := ⟨(P70.across_ne _ _ _).symm, Or.inl (Or.inl rfl)⟩

/-- One step of the loop goes over the seam or over the link. -/
theorem step_cases {t u : ST1.Flag n} (h : (ST1.interfaceGraph M.1.val M.2).Adj t u) : u = ST1.across M.1.val 1 t ∨ u = seam M t := by
  rcases h.2 with (h | h) | (h | h)
  · exact .inl h.symm
  · exact .inr h.symm
  · exact .inl (by rw [← h, P70.across_involutive])
  · exact .inr (by rw [show t = seam M u from h.symm, P70.seam_involutive])

theorem ring_step (R : Ringed r φ) {i b u} (h : (ST1.interfaceGraph M.1.val M.2).Adj (φ i b) u) :
    ∃ j c, ∃ k : ℤ, u = φ j c ∧ |(j.val : ℤ) - i.val + k * r.length| ≤ 1 := by
  rcases step_cases h with rfl | rfl
  · cases b
    · refine ⟨cyclicPrev i, true, ?_⟩
      rcases prev_cases i with h | ⟨h, h'⟩
      · exact ⟨0, R.prev i, by rw [abs_le]; omega⟩
      · exact ⟨-1, R.prev i, by rw [abs_le]; omega⟩
    · refine ⟨cyclicNext i, false, ?_⟩
      rcases next_cases i with h | ⟨h, h'⟩
      · exact ⟨0, R.next i, by rw [abs_le]; omega⟩
      · exact ⟨1, R.next i, by rw [abs_le]; omega⟩
  · exact ⟨i, !b, 0, (R.half i b).symm, by simp⟩

/-- **A way of L steps** from a triangle of the ring stays in the ring and changes the number by at most L, modulo the length of the ring. -/
theorem way (R : Ringed r φ) {t u : ST1.Flag n} (w : (ST1.interfaceGraph M.1.val M.2).Walk t u) : ∀ i b, t = φ i b →
    ∃ j c, ∃ k : ℤ, u = φ j c ∧ |(j.val : ℤ) - i.val + k * r.length| ≤ w.length := by
  induction w with
  | nil => rintro i b rfl; exact ⟨i, b, 0, rfl, by simp⟩
  | cons h w ih =>
    rintro i b rfl
    obtain ⟨j, c, k, rfl, h1⟩ := ring_step R h
    obtain ⟨j', c', k', h2, h3⟩ := ih j c rfl
    refine ⟨j', c', k + k', h2, ?_⟩
    rw [SimpleGraph.Walk.length_cons, add_mul]
    push_cast
    rw [abs_le] at *
    omega

/-- **The lemma on the ring**: L steps between the triangles number i and j. -/
theorem near (R : Ringed r φ) {i j : Fin r.length} {b c L} (w : (ST1.interfaceGraph M.1.val M.2).Walk (φ i b) (φ j c)) (hL : w.length ≤ L) :
    j.val ≤ i.val + L ∨ r.length + i.val ≤ j.val + L := by
  obtain ⟨j', c', k, h1, h2⟩ := way R w i b rfl
  obtain ⟨rfl, -⟩ := R.inj _ _ _ _ h1
  have hj := j.isLt
  rw [abs_le] at h2
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · right
    have : k * (r.length : ℤ) ≤ -1 * r.length := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · left; omega
  · left
    have : 1 * (r.length : ℤ) ≤ k * r.length := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

/-- A ring is one loop. -/
theorem one_loop (R : Ringed r φ) (i j b c) : (ST1.interfaceGraph M.1.val M.2).Reachable (φ i b) (φ j c) := by
  have hs : ∀ i b c, (ST1.interfaceGraph M.1.val M.2).Reachable (φ i b) (φ i c) := fun i b c => by
    rcases Bool.eq_or_eq_not c b with rfl | rfl
    · exact .refl _
    · rw [R.half]; exact (adj_seam _).reachable
  have key : ∀ m, ∀ i j : Fin r.length, i.val + m = j.val → (ST1.interfaceGraph M.1.val M.2).Reachable (φ i true) (φ j true) := by
    intro m
    induction m with
    | zero => intro i j h; rw [show i = j from Fin.ext (by omega)]
    | succ m ih =>
      intro i j h
      have h1 := next_cases i
      have := j.isLt
      have h2 : (cyclicNext i).val = i.val + 1 := by omega
      refine SimpleGraph.Reachable.trans ?_ (ih (cyclicNext i) j (by omega))
      refine SimpleGraph.Reachable.trans ?_ (hs _ false true)
      rw [← R.next i]; exact (adj_link _).reachable
  refine (hs i b true).trans (.trans ?_ (hs j true c))
  rcases Nat.le_total i.val j.val with h | h
  · exact key (j.val - i.val) i j (by omega)
  · exact (key (i.val - j.val) j i (by omega)).symm

/-! ### Positions -/

/-- The triangles of one side of a slice, in the order of the word. -/
def places (r : RingPanel M) (lo hi : ℕ) (o : Bool) : List (Fin r.length) :=
  (List.finRange r.length).filter fun i => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi ∧ r.outerBase i = o

theorem places_sorted (lo hi : ℕ) (o : Bool) : (places r lo hi o).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _

theorem mem_places {lo hi : ℕ} {o : Bool} {p : ℕ} {i : Fin r.length} (h : (places r lo hi o)[p]? = some i) : lo ≤ r.baseIndex i ∧ r.baseIndex i < hi := by
  have := (List.mem_filter.1 (List.mem_of_getElem? h)).2
  simp only [decide_eq_true_eq] at this
  exact ⟨this.1, this.2.1⟩

theorem pos_gap {N : ℕ} {l : List (Fin N)} (hl : l.Pairwise (· < ·)) {p p' : ℕ} {i j} (h : l[p]? = some i) (h' : l[p']? = some j) (hp : p ≤ p') : i.val + (p' - p) ≤ j.val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left]
  clear hp
  induction d generalizing j with
  | zero => obtain rfl := Option.some.inj (h.symm.trans h'); rfl
  | succ d ih =>
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 h'
    have h2 := ih (List.getElem?_eq_getElem (show p + d < l.length by omega))
    have h3 : l[p + d] < l[p + (d + 1)] := List.pairwise_iff_getElem.1 hl _ _ _ _ (by omega)
    have := Fin.lt_def.1 h3
    omega

theorem pos_le {N : ℕ} {l : List (Fin N)} (hl : l.Pairwise (· < ·)) {p : ℕ} {i} (h : l[p]? = some i) : p ≤ i.val := by
  obtain ⟨h1, -⟩ := List.getElem?_eq_some_iff.1 h
  have := pos_gap hl (List.getElem?_eq_getElem (show 0 < l.length by omega)) h (Nat.zero_le p)
  omega

/-- What the list of a side of a slice says about a flag. -/
theorem read_place (R : Ringed r φ) {lo hi : ℕ} {o : Bool} {t : ST1.Flag n} {p : ℕ} (h : (sideNumber (bs M t),p) ∈ r.interface lo hi o) :
    ∃ i b, t = φ i b ∧ (places r lo hi o)[p]? = some i := by
  have hl : r.label = fun i => some (sideNumber (bs M (φ i true))) := funext fun i => R.label i true
  have h1 := List.mem_zipIdx_iff_getElem?.1 h
  change ((places r lo hi o).filterMap r.label)[p]? = some (sideNumber (bs M t)) at h1
  rw [hl, show (fun i => some (sideNumber (bs M (φ i true)))) = some ∘ fun i => sideNumber (bs M (φ i true)) from rfl, List.filterMap_eq_map, List.getElem?_map] at h1
  obtain ⟨i, h2, h3⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨b, hb⟩ := R.twin (P872.triangle_pair (Sum.inr.inj (P656.sideNumber_injective h3)))
  exact ⟨i, b, hb, h2⟩

/-- An interval of base numbers is an interval of the word: a triangle outside of it stands before all its triangles or after all of them. -/
theorem outside (R : Ringed r φ) {lo hi : ℕ} {j : Fin r.length} (hj : r.baseIndex j < lo ∨ hi ≤ r.baseIndex j) :
    (∀ i, lo ≤ r.baseIndex i ∧ r.baseIndex i < hi → j < i) ∨ ∀ i, lo ≤ r.baseIndex i ∧ r.baseIndex i < hi → i < j := by
  rcases R.mono with m | m <;> rcases hj with hj | hj
  · left; intro i h; by_contra hc; have := m i j (not_lt.1 hc); omega
  · right; intro i h; by_contra hc; have := m j i (not_lt.1 hc); omega
  · right; intro i h; by_contra hc; have := m j i (not_lt.1 hc); omega
  · left; intro i h; by_contra hc; have := m i j (not_lt.1 hc); omega

/-- **Out of a slice** one comes in L steps only over an end. -/
theorem leave (R : Ringed r φ) {lo hi : ℕ} {o : Bool} {p : ℕ} {i j : Fin r.length} {b c L} (h : (places r lo hi o)[p]? = some i) (hj : r.baseIndex j < lo ∨ hi ≤ r.baseIndex j)
    (w : (ST1.interfaceGraph M.1.val M.2).Walk (φ i b) (φ j c)) (hL : w.length ≤ L) :
    p ≤ L ∨ ∀ (p₀ : ℕ) (i₀ : Fin r.length), (places r lo hi o)[p₀]? = some i₀ → p₀ ≤ p + L := by
  have s := places_sorted (r := r) lo hi o
  have hm := mem_places h
  have a1 := pos_le s h
  obtain ⟨g1, -⟩ := List.getElem?_eq_some_iff.1 h
  have g0 : (places r lo hi o)[0]? = some _ := List.getElem?_eq_getElem (show 0 < (places r lo hi o).length by omega)
  have a0 := pos_gap s g0 h (Nat.zero_le p)
  have far : ∀ m : ℕ, (∀ (p₀ : ℕ) (i₀ : Fin r.length), (places r lo hi o)[p₀]? = some i₀ → i₀.val ≤ i.val + m) → ∀ (p₀ : ℕ) (i₀ : Fin r.length), (places r lo hi o)[p₀]? = some i₀ → p₀ ≤ p + m := fun m hm p₀ i₀ h₀ => by
    rcases Nat.le_total p₀ p with h' | h'
    · omega
    · have := pos_gap s h h₀ h'; have := hm _ _ h₀; omega
  rcases outside R hj with o | o
  · have b1 := Fin.lt_def.1 (o _ hm)
    have b2 := Fin.lt_def.1 (o _ (mem_places g0))
    rcases near R w.reverse (by simpa using hL) with e | e
    · left; omega
    · right; refine far L fun p₀ i₀ _ => ?_
      have := i₀.isLt; omega
  · have b1 := Fin.lt_def.1 (o _ hm)
    rcases near R w hL with e | e
    · right; refine far L fun p₀ i₀ h₀ => ?_
      have := Fin.lt_def.1 (o _ (mem_places h₀)); omega
    · left; have := j.isLt; omega
end ring

end CriticalFK.P2224
