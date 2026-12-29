import CriticalFK.P2129Ring
import CriticalFK.P1646
import CriticalFK.P2129Slice

/-! P2225: ways along the loop of a ring. A way of L steps between the triangles number i and j of a ring with N triangles has |i - j| ≤ L or N - |i - j| ≤ L (`walk`);
all flags of a ring are on one loop (`joined`); ranks of the outer bases grow at most as fast as the numbers of the triangles (`rank_gap`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2225
open I01 S03 P2129

/-- Distance at most L in the cycle with N places. -/
def Cyc (N i j L : ℕ) : Prop := (i ≤ j + L ∧ j ≤ i + L) ∨ N + i ≤ j + L ∨ N + j ≤ i + L

theorem cyc_next {N : ℕ} (i : Fin N) : Cyc N i (cyclicNext i) 1 := by
  have h := i.isLt
  unfold Cyc cyclicNext
  dsimp only
  rcases Nat.lt_or_ge (i.val + 1) N with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]; omega
  · rw [show i.val + 1 = N by omega, Nat.mod_self]; omega

theorem cyc_prev {N : ℕ} (i : Fin N) : Cyc N i (cyclicPrev i) 1 := by
  have h := i.isLt
  unfold Cyc cyclicPrev
  dsimp only
  rcases Nat.eq_zero_or_pos i.val with h1 | h1
  · rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show i.val + N - 1 = (i.val - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

section ring
variable {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {φ : Fin r.length → Bool → ST1.Flag n}

abbrev loops (M : ST1.Decorated n) := ST1.interfaceGraph M.1.val M.2

theorem across_twice (t : ST1.Flag n) : ST1.across M.1.val 1 (ST1.across M.1.val 1 t) = t :=
  Sum.inl_injective (P70.tutteFlip_involutive M (.inl t))

theorem adj_cases {t u : ST1.Flag n} (h : (loops M).Adj t u) : u = ST1.across M.1.val 1 t ∨ u = seam M t := by
  obtain ⟨-, (h | h) | (h | h)⟩ := h
  · exact .inl h.symm
  · exact .inr h.symm
  · exact .inl (by rw [← h, across_twice])
  · exact .inr (by
      have h' : seam M u = t := h
      rw [← h', P70.seam_involutive])

theorem reach_of {t u : ST1.Flag n} (h : ST1.across M.1.val 1 t = u ∨ seam M t = u) : (loops M).Reachable t u := by
  by_cases e : t = u
  · rw [e]
  · exact SimpleGraph.Adj.reachable ⟨e, .inl h⟩

theorem step (R : Ringed r φ) {i b u} (h : (loops M).Adj (φ i b) u) : ∃ j c, u = φ j c ∧ Cyc r.length i j 1 := by
  rcases adj_cases h with h | h
  · cases b
    · exact ⟨_, _, h.trans (R.prev i), cyc_prev i⟩
    · exact ⟨_, _, h.trans (R.next i), cyc_next i⟩
  · exact ⟨i, !b, h.trans (R.half i b).symm, .inl ⟨by omega, by omega⟩⟩

/-- **A way along a ring.** -/
theorem walk (R : Ringed r φ) {t u : ST1.Flag n} (w : (loops M).Walk t u) : ∀ {i b}, t = φ i b → ∃ j c, u = φ j c ∧ Cyc r.length i j w.length := by
  induction w with
  | nil => intro i b h; exact ⟨i, b, h, .inl ⟨by omega, by omega⟩⟩
  | cons h w ih =>
    rintro i b rfl
    obtain ⟨j, c, h1, h2⟩ := step R h
    obtain ⟨k, d, h3, h4⟩ := ih h1
    refine ⟨k, d, h3, ?_⟩
    have := i.isLt; have := j.isLt; have := k.isLt
    rw [SimpleGraph.Walk.length_cons]
    unfold Cyc at *
    omega

theorem joined (R : Ringed r φ) (i j : Fin r.length) (b c : Bool) : (loops M).Reachable (φ i b) (φ j c) := by
  have h1 : ∀ i b c, (loops M).Reachable (φ i b) (φ i c) := fun i b c => by
    rcases Bool.eq_or_eq_not c b with rfl | rfl
    · rfl
    · exact reach_of (.inr (R.half i b).symm)
  have h2 : ∀ (m : ℕ) (hm : m < r.length), (loops M).Reachable (φ ⟨0, by omega⟩ true) (φ ⟨m, hm⟩ true) := by
    intro m
    induction m with
    | zero => intro hm; rfl
    | succ m ih =>
      intro hm
      have h3 := reach_of (.inl (R.next ⟨m, by omega⟩))
      rw [show cyclicNext (⟨m, by omega⟩ : Fin r.length) = ⟨m+1, hm⟩ from Fin.ext (Nat.mod_eq_of_lt hm)] at h3
      exact ((ih (by omega)).trans h3).trans (h1 _ _ _)
  exact ((h1 i b true).trans (h2 i.val i.isLt).symm).trans ((h2 j.val j.isLt).trans (h1 j true c))

/-- Flags with the label of a triangle of the ring. -/
theorem on_ring (R : Ringed r φ) {j v t} (h : r.label j = some v) (ht : sideNumber (M := M) (.inr (triangleOf M t)) = v) : ∃ c, t = φ j c := by
  have h1 := Option.some.inj ((R.label j true).symm.trans h)
  have h2 : triangleOf M (φ j true) = triangleOf M t := Sum.inr_injective (P656.sideNumber_injective (h1.trans ht.symm))
  exact R.twin ((P70.triangleOf_eq_iff M _ _).1 h2)
end ring

theorem rank_gap {N : ℕ} {w : Fin N → Bool} {b : Bool} {R : Fin N → ℕ} {T : ℕ} (H : P1646.Ranks w b R T) {i : Fin N} (hi : w i = b) :
    ∀ (d : ℕ) (j : Fin N), w j = b → R j = R i + d → i.val + d ≤ j.val := by
  intro d
  induction d with
  | zero => intro j hj h; rw [P1343.ranks_inj H hj hi h]; omega
  | succ d ih =>
    intro j hj h
    obtain ⟨k, hk, h1⟩ := H.surj (R i + d) (by have := H.lt j hj; omega)
    have h2 := ih k hk h1
    have h3 : k < j := by
      rcases lt_trichotomy k j with h | rfl | h
      · exact h
      · omega
      · have := H.mono j k hj hk h; omega
    have : k.val < j.val := h3
    omega
end CriticalFK.P2225
