import CriticalFK.P1502Sizes

/-! The path of a trace which begins with the main word whose tail contains a large bridge. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1504
open CriticalFK.I01 CriticalFK.P578 CriticalFK.P1502

/-- `P1502.cuts` with the gaps only: the tail may have any length. -/
theorem cuts {e : PassageCase} {r P : ℝ} {R : PassageRecord} {A Gm Gp Z : List Move}
    (hw : GapsFit e r P R Gm Gp) (hA : Stays A ((slack e : ℝ) * P))
    (hZ : Stays Z ((slack e : ℝ) * P)) :
    Cuts e P R A.length R.before.moves.length (innerCut e r) R.after.moves.length Z.length
      (fun s a => wsum ((mainWord R A Gm Gp Z).take s) a) := by
  obtain ⟨⟨m1,m2,m3⟩,p1,p2,p3⟩ := hw
  set B := blockWord R.before with hB
  set C := blockWord R.after with hC
  have lB : B.length = R.before.moves.length := block_length _
  have lC : C.length = R.after.moves.length := block_length _
  rw [← lB, ← lC, ← m1]
  have q0 : mainWord R A Gm Gp Z = [] ++ (A ++ (B ++ (Gm ++ (Gp ++ (C ++ Z))))) := rfl
  have q1 : mainWord R A Gm Gp Z = A ++ (B ++ (Gm ++ (Gp ++ (C ++ Z)))) := rfl
  have q2 : mainWord R A Gm Gp Z = (A ++ B) ++ (Gm ++ (Gp ++ (C ++ Z))) := by simp [q1]
  have q3 : mainWord R A Gm Gp Z = (A ++ B ++ Gm) ++ (Gp ++ (C ++ Z)) := by simp [q1]
  have q4 : mainWord R A Gm Gp Z = (A ++ B ++ Gm ++ Gp) ++ (C ++ Z) := by simp [q1]
  have q5 : mainWord R A Gm Gp Z = (A ++ B ++ Gm ++ Gp ++ C) ++ (Z ++ []) := by simp [q1]
  generalize mainWord R A Gm Gp Z = W at *
  have x0 : ∀ s ≤ A.length, ∀ a, wsum (W.take s) a = wsum (A.take s) a := fun s hs a => by
    simpa [wsum_nil] using seg q0 hs a
  have x1 : ∀ k ≤ B.length, ∀ a, wsum (W.take (A.length + k)) a = wsum A a + wsum (B.take k) a :=
    fun k hk a => seg q1 hk a
  have x2 : ∀ k ≤ Gm.length, ∀ a, wsum (W.take (A.length + B.length + k)) a =
      wsum A a + wsum B a + wsum (Gm.take k) a := fun k hk a => by
    simpa [wsum_append] using seg q2 hk a
  have x3 : ∀ k ≤ Gp.length, ∀ a, wsum (W.take (A.length + B.length + Gm.length + k)) a =
      wsum A a + wsum B a + wsum Gm a + wsum (Gp.take k) a := fun k hk a => by
    simpa [wsum_append, add_assoc] using seg q3 hk a
  have x4 : ∀ k ≤ C.length, ∀ a,
      wsum (W.take (A.length + B.length + Gm.length + Gp.length + k)) a =
      wsum A a + wsum B a + wsum Gm a + wsum Gp a + wsum (C.take k) a := fun k hk a => by
    simpa [wsum_append, add_assoc] using seg q4 hk a
  have x5 : ∀ k ≤ Z.length, ∀ a,
      wsum (W.take (A.length + B.length + Gm.length + Gp.length + C.length + k)) a =
      wsum A a + wsum B a + wsum Gm a + wsum Gp a + wsum C a + wsum (Z.take k) a := fun k hk a => by
    simpa [wsum_append, add_assoc] using seg q5 hk a
  have xt : ∀ a, wsum (W.take (A.length + B.length + Gm.length)) a =
      wsum A a + wsum B a - R.mainOffsets 0 a := fun a => by
    rw [x2 _ le_rfl, List.take_length, m2]; ring
  have hG : Gp.length = Gm.length := p1.trans m1.symm
  rw [hG] at x4 x5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs a
    try dsimp only
    rw [x0 s hs]; exact hA s hs a
  · intro k hk a
    try dsimp only
    rw [xt, x1 _ (Nat.sub_le _ _)]
    simp only [cutValue, Bool.false_eq_true, ite_false]
    rw [block_drop, ← lB, ← hB, wsum_split B (B.length - k) a]; ring
  · intro k hk a
    try dsimp only
    rw [xt, x2 k hk]
    have := m3 k hk a
    push_cast
    convert this using 2; ring
  · intro a
    have := x2 0 (Nat.zero_le _) a
    simp only [add_zero, List.take_zero, wsum_nil] at this
    try dsimp only
    rw [xt, this]; ring
  · intro k hk a
    try dsimp only
    rw [xt, x3 k (hG ▸ hk), m2]
    have := p3 k (hG ▸ hk) a
    push_cast
    convert this using 2; ring
  · intro a
    try dsimp only
    rw [xt, x3 _ hG.ge, ← hG, List.take_length, m2, p2]; ring
  · intro k hk a
    try dsimp only
    rw [xt, x4 k hk, m2, p2]
    simp only [cutValue, ite_true]
    rw [block_take, ← hC]; ring
  · intro k hk a
    try dsimp only
    have h0 := x5 0 (Nat.zero_le _) a
    simp only [add_zero, List.take_zero, wsum_nil] at h0
    rw [h0, x5 k hk]
    have := hZ k hk a
    push_cast
    convert this using 2; ring

/-- The word before the bridge, and the bridge with what follows. -/
theorem main_split (R : PassageRecord) (A Gm Gp Z₀ Z₁ : List Move) (b : Move) :
    mainWord R A Gm Gp (Z₀ ++ b :: Z₁) = mainWord R A Gm Gp Z₀ ++ b :: Z₁ := by
  simp [mainWord]

theorem wsum_cons (m : Move) (w : List Move) (a : Fin 2) :
    wsum (m :: w) a = wsum [m] a + wsum w a := by
  rw [← wsum_append]; rfl

theorem wsum_bridge (a₀ a : Fin 2) (j : ℕ) (J : S08.Filling) :
    wsum [(F14.Step.bridge (sideOf a₀) j, J)] a = if a = a₀ then -((j : ℤ) + 2) else 0 := by
  fin_cases a₀ <;> fin_cases a <;>
    simp [wsum, sideOf, S08.forgetStep, F14.Step.side, F14.Step.increment] <;> ring

end CriticalFK.P1504
