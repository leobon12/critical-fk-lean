import CriticalFK.P1884Step

/-! P1884: from the start of a caller to all its operations (`ops_of`). No step is left out (`Gapless`), so every operation begins where another one ends, in both
realizations the same one. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1884
open I01 S08 P866 P1649 P872 P873 P1514 P1801
open P965 (allEnds endOf sideLen low)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump)

variable {c : FiniteChartCode} {A B : Smp c} {v v' w w' e e' δ k : ℕ} {n : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort}

theorem op_lt (A : Smp c) (h : Op c n i r) : A.T i < A.U i := P1803.moves_lt A.adm h
theorem op_apart (A : Smp c) (h : Op c n i r) (h' : Op c n j r') (hij : i ≠ j) :
    A.U i ≤ A.T j ∨ A.U j ≤ A.T i ∨ A.T i = A.T j ∧ r.isJump = true ∧ r'.isJump = true := P1803.moves_apart A.adm h h' hij

theorem last_le (A : Smp c) (hj : Op c n j r') (h : Work c A.x i r n) (hlt : A.T j < A.T i) : A.U j ≤ A.T i := by
  have hne : j ≠ i := by rintro rfl; omega
  rcases P1803.moves_cases h.2.2.1 with h1 | h1 | ⟨b, t, rfl⟩
  · have := op_apart A hj ⟨h.1, h.2.1, .inl h1⟩ hne
    have := op_lt A ⟨h.1, h.2.1, .inl h1⟩; omega
  · have := op_apart A hj ⟨h.1, h.2.1, .inr h1⟩ hne
    have := op_lt A ⟨h.1, h.2.1, .inr h1⟩; omega
  · obtain ⟨hi, rfl, -, -⟩ := h
    obtain ⟨h1, h2, h3⟩ := hj
    have hs := A.adm.separate j r' i _ h1 hi hne
    rw [show A.T i = _ from firstAt_eq hi, show A.U j = _ from lastAt_eq h1]
    unfold MosaicPiece.Separate at hs
    rw [request_eq, request_eq] at hs
    cases r' <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump, MosaicRequest.address]

/-- An operation over a given step. -/
theorem op_over (hS : Steady c) (A : Smp c) (h : Work c A.x i r n) {l : ℕ} (hl : l < A.T i) : ∃ j rj, Op c n j rj ∧ A.T j ≤ l ∧ l < A.U j := by
  obtain ⟨j, rj, hj, hm, ha, h1, h2⟩ := hS.2 A.x A.P A.m A.hx i r h.1 h.2.2.1 l (by rw [P1803.firstStep_eq h.1]; exact hl)
  rw [P1803.firstStep_eq hj] at h1
  rw [P1803.lastStep_eq hj] at h2
  refine ⟨j, rj, ⟨hj, ha.trans h.2.1, ?_⟩, h1, h2⟩
  rcases P1803.moves_cases hm with h | h | ⟨b, t, rfl⟩
  · exact .inl h
  · exact .inr h
  · rw [firstAt_eq hj] at h1; rw [lastAt_eq hj] at h2
    exact absurd (h1.trans_lt h2) (lt_irrefl _)

theorem time_lt (hS : Steady c) (h : Work c A.x i r n) (h' : Work c A.x j r' n) : A.T i < A.T j ↔ B.T i < B.T j := by
  have h1 := time_eq (A := A) (B := B) hS h.1 h'.1 h.2.1 h'.2.1 h.2.2.1 h'.2.2.1
  have h2 := time_le (A := A) (B := B) hS h.1 h'.1 h.2.1 h'.2.1 h.2.2.1 h'.2.2.1
  omega

theorem zero_time (hS : Steady c) (h : Work c A.x i r n) (h0 : A.T i = 0) (B : Smp c) : B.T i = 0 := by
  by_contra hne
  have hB := work_pass hS h B
  obtain ⟨j, rj, hj, h1, h2⟩ := op_over hS B hB (Nat.pos_of_ne_zero hne)
  have := (time_lt (A := A) (B := B) hS hj.work h).2 (by omega)
  omega

/-- The operation before, the same in both realizations. -/
theorem before (hS : Steady c) (h : Work c A.x i r n) (hpos : 0 < A.T i) (B : Smp c) : ∃ j rj, Op c n j rj ∧ A.T j < A.T i ∧ A.U j = A.T i ∧ B.U j = B.T i := by
  obtain ⟨j, rj, hj, h1, h2⟩ := op_over hS A h (l := A.T i - 1) (by omega)
  have hlt : A.T j < A.T i := by omega
  have hU : A.U j = A.T i := by have := last_le A hj h hlt; omega
  refine ⟨j, rj, hj, hlt, hU, ?_⟩
  have hB := work_pass hS h B
  have hlt' := (time_lt (A := A) (B := B) hS hj.work h).1 hlt
  have hle' := last_le B hj hB hlt'
  by_contra hne
  obtain ⟨j2, rj2, hj2, h3, h4⟩ := op_over hS B hB (l := B.T i - 1) (by omega)
  have hlt2 : B.T j2 < B.T i := by omega
  have hU2 := last_le B hj2 hB hlt2
  have hjj : j ≠ j2 := by rintro rfl; omega
  have hlt3 := (time_lt (A := A) (B := B) hS hj2.work h).2 hlt2
  have a1 := op_lt A hj2
  have a2 := op_lt B hj
  have a3 := op_lt A hj
  have o1 := time_lt (A := A) (B := B) hS hj2.work hj.work
  have o3 := time_eq (A := A) (B := B) hS hj.1 hj2.1 hj.2.1 hj2.2.1 hj.moves hj2.moves
  rcases op_apart A hj hj2 hjj with g | g | ⟨g, g1, g2⟩
  · omega
  · have := o1.1 (by omega)
    rcases op_apart B hj hj2 hjj with g' | g' | g'
    · omega
    · omega
    · have := g'.1; omega
  · have := o3.1 g
    have := jump_U B hj g1; have := jump_U B hj2 g2
    omega

/-- **All operations.** -/
theorem ops_of (hS : Steady c) (hC : Cover c) (S : Sm A B n 0 0) (S' : Sm B A n 0 0) (h : Work c A.x i r n) :
    Sm A B n (A.T i) (B.T i) ∧ Sm B A n (B.T i) (A.T i) := by
  induction hN : A.T i using Nat.strong_induction_on generalizing i r with
  | _ N ih =>
  subst hN
  rcases Nat.eq_zero_or_pos (A.T i) with h0 | h0
  · rw [zero_time hS h h0 B, h0]; exact ⟨S, S'⟩
  · obtain ⟨j, rj, hj, h1, h2, h3⟩ := before hS h h0 B
    obtain ⟨S1, S2⟩ := ih _ h1 hj.work rfl
    rw [← h2, ← h3]
    refine ⟨step hS hC hj S1 S2 ?_, step hS hC hj S2 S1 ?_⟩
    · rw [h2, h3]; exact act_tw hS hC h B
    · rw [h2, h3]; exact act_tw hS hC (work_pass hS h B) A

end CriticalFK.P1884
