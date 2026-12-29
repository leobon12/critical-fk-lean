import CriticalFK.P578Assemble

/-! The path of a trace which begins with the main word, at all its cuts. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1502
open CriticalFK.I01 CriticalFK.P578

/-- Reading inside the second part of a word. -/
theorem seg {W U V Q : List Move} (h : W = U ++ (V ++ Q)) {k : ℕ} (hk : k ≤ V.length) (a : Fin 2) :
    wsum (W.take (U.length + k)) a = wsum U a + wsum (V.take k) a := by
  rw [h, List.take_length_add_append, List.take_append_of_le_length hk, wsum_append]

theorem movesSum_eq (l : List (S20.RetainedMove S20.DiskPayload)) (a : Fin 2) :
    movesSum l a = wsum (l.map fun m => (m.step, m.filling)) a := by
  unfold movesSum wsum
  rw [List.map_map]; rfl

theorem block_take (B : S20.RawBlock S20.DiskPayload) (k : ℕ) (a : Fin 2) :
    movesSum (B.moves.take k) a = wsum ((blockWord B).take k) a := by
  rw [movesSum_eq, blockWord, List.map_take]

theorem block_drop (B : S20.RawBlock S20.DiskPayload) (k : ℕ) (a : Fin 2) :
    movesSum (B.moves.drop k) a = wsum ((blockWord B).drop k) a := by
  rw [movesSum_eq, blockWord, List.map_drop]

theorem wsum_split (l : List Move) (k : ℕ) (a : Fin 2) :
    wsum l a = wsum (l.take k) a + wsum (l.drop k) a := by
  rw [← wsum_append, List.take_append_drop]

theorem trace_path {T : SegmentTrace} {W : List Move} (h : W <+: T.steps) {s : ℕ}
    (hs : s ≤ W.length) (a : Fin 2) : T.path (s : ℤ) a = wsum (W.take s) a := by
  obtain ⟨Q,hQ⟩ := h
  have : T.path (s : ℤ) a = wsum (T.steps.take s) a := by
    unfold SegmentTrace.path wsum; rw [Int.toNat_natCast]
  rw [this, ← hQ, List.take_append_of_le_length hs]

/-- Values of the path `X` at the cuts: `n` lead, `c` and `c'` retained blocks, `i` inner
cut, `z` tail; the base is `n+c+i`. -/
structure Cuts (e : PassageCase) (P : ℝ) (R : PassageRecord) (n c i c' z : ℕ)
    (X : ℕ → Fin 2 → ℤ) : Prop where
  lead : ∀ s ≤ n, ∀ a, |(X s a : ℝ)| ≤ (slack e : ℝ) * P
  before : ∀ k ≤ c, ∀ a, X (n + (c - k)) a - X (n + c + i) a = cutValue R ⟨a,false⟩ k
  gapm : ∀ k ≤ i, ∀ a, |(X (n + c + k) a - X (n + c + i) a - R.mainOffsets 0 a : ℝ)| ≤
    (e.regime.v : ℝ) / 20 * P
  offm : ∀ a, X (n + c) a - X (n + c + i) a = R.mainOffsets 0 a
  gapp : ∀ k ≤ i, ∀ a, |(X (n + c + i + k) a - X (n + c + i) a : ℝ)| ≤ (e.regime.v : ℝ) / 20 * P
  offp : ∀ a, X (n + c + i + i) a - X (n + c + i) a = R.mainOffsets 1 a
  after : ∀ k ≤ c', ∀ a, X (n + c + i + i + k) a - X (n + c + i) a = cutValue R ⟨a,true⟩ k
  tail : ∀ k ≤ z, ∀ a, |(X (n + c + i + i + c' + k) a - X (n + c + i + i + c') a : ℝ)| ≤
    (slack e : ℝ) * P

theorem block_length (B : S20.RawBlock S20.DiskPayload) : (blockWord B).length = B.moves.length := by
  simp [blockWord]

theorem cuts {e : PassageCase} {r P : ℝ} {R : PassageRecord} {A Gm Gp Z : List Move}
    (hw : Windows e r P R A Gm Gp Z) (hA : Stays A ((slack e : ℝ) * P))
    (hZ : Stays Z ((slack e : ℝ) * P)) :
    Cuts e P R A.length R.before.moves.length (innerCut e r) R.after.moves.length Z.length
      (fun s a => wsum ((mainWord R A Gm Gp Z).take s) a) := by
  obtain ⟨-,-,⟨m1,m2,m3⟩,p1,p2,p3⟩ := hw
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
    rw [x0 s hs]; exact hA s hs a
  · intro k hk a
    rw [xt, x1 _ (Nat.sub_le _ _)]
    simp only [cutValue, Bool.false_eq_true, ite_false]
    rw [block_drop, ← lB, ← hB, wsum_split B (B.length - k) a]; ring
  · intro k hk a
    rw [xt, x2 k hk]
    have := m3 k hk a
    push_cast
    convert this using 2; ring
  · intro a
    have := x2 0 (Nat.zero_le _) a
    simp only [add_zero, List.take_zero, wsum_nil] at this
    rw [xt, this]; ring
  · intro k hk a
    rw [xt, x3 k (hG ▸ hk), m2]
    have := p3 k (hG ▸ hk) a
    push_cast
    convert this using 2; ring
  · intro a
    rw [xt, x3 _ hG.ge, ← hG, List.take_length, m2, p2]; ring
  · intro k hk a
    rw [xt, x4 k hk, m2, p2]
    simp only [cutValue, ite_true]
    rw [block_take, ← hC]; ring
  · intro k hk a
    have h0 := x5 0 (Nat.zero_le _) a
    simp only [add_zero, List.take_zero, wsum_nil] at h0
    rw [h0, x5 k hk]
    have := hZ k hk a
    push_cast
    convert this using 2; ring

end CriticalFK.P1502
