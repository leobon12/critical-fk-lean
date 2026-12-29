import CriticalFK.P1502Sizes

/-! A trace which begins with the main word shows the record of this word. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1502
open CriticalFK.I01 CriticalFK.P578

theorem block_read {T : SegmentTrace} {U V Q : List Move} (h : U ++ (V ++ Q) <+: T.steps)
    {B : S20.RawBlock S20.DiskPayload} (hB : PlainBlock B) (hV : V = blockWord B) {lo n : ℕ}
    (hlo : lo = U.length) (hn : n = V.length) : T.block lo n B.first = B := by
  obtain ⟨S,hS⟩ := h
  have : (T.steps.drop lo).take n = V := by
    rw [← hS, hlo, List.append_assoc, List.drop_left, List.append_assoc, hn, List.take_left]
  obtain ⟨first,moves⟩ := B
  unfold SegmentTrace.block
  rw [this, hV]
  exact congrArg (S20.RawBlock.mk first) hB.symm

/-- The record is read correctly whenever there is no helper and no seam. -/
theorem record_read {e : PassageCase} {d : ℕ} (he : e.Valid d)
    (hk : e.kind = .none ∨ e.kind = .initialWall) {r P : ℝ} (hr : 1 ≤ r) {R : PassageRecord}
    (hR : RegularRecord e r P R) (hpl : PlainRecord R) {A Gm Gp Z : List Move}
    (hw : Windows e r P R A Gm Gp Z) (hA : Stays A ((slack e : ℝ) * P))
    (hZ : Stays Z ((slack e : ℝ) * P)) {w : PassageView} (hb : w.base = centre e r)
    (ht : mainWord R A Gm Gp Z <+: w.trace.steps) : passageRecord e r P w = R := by
  have hh : e.hasHelper = false := by rcases hk with h | h <;> simp [PassageCase.hasHelper, h]
  have hp : e.kind ≠ .positive := by rcases hk with h | h <;> simp [h]
  have C := cuts hw hA hZ
  obtain ⟨p1,p2,p3,-,-⟩ := places he hr
  obtain ⟨r1,r2,r3,r4,r5,r6,-,-,-,-,r7,r8⟩ := hR
  rw [ite_eq_right hp] at r7
  rw [ite_eq_right (by simp [hh])] at r8
  obtain ⟨wA,wZ,⟨wm,-⟩,wp,-⟩ := hw
  have lA : A.length = centre e r - outerCut e r false := wA
  have r2' : R.before.moves.length = outerCut e r false - innerCut e r := r2
  have r4' : R.after.moves.length = outerCut e r true - innerCut e r := r4
  have hN : A.length + R.before.moves.length + innerCut e r = centre e r := by omega
  have hlen : (mainWord R A Gm Gp Z).length = A.length + R.before.moves.length + innerCut e r +
      innerCut e r + R.after.moves.length + Z.length := by
    simp only [mainWord, List.length_append, block_length, wm, wp]; omega
  have hx : ∀ s ≤ (mainWord R A Gm Gp Z).length, ∀ a, w.trace.path (s : ℤ) a =
      wsum ((mainWord R A Gm Gp Z).take s) a := fun s hs a => trace_path ht hs a
  have b1 : w.trace.block (centre e r - outerCut e r false) (outerCut e r false - innerCut e r)
      (-(outerCut e r false : ℤ)) = R.before := by
    rw [← r1]
    exact block_read (U := A) ht hpl.1 rfl lA.symm (by rw [block_length, r2'])
  have b2 : w.trace.block (centre e r + innerCut e r) (outerCut e r true - innerCut e r)
      (innerCut e r) = R.after := by
    rw [← r3]
    refine block_read (U := A ++ blockWord R.before ++ Gm ++ Gp) (V := blockWord R.after) (Q := Z)
      ?_ hpl.2.1 rfl ?_ (by rw [block_length, r4'])
    · simpa [mainWord] using ht
    · simp only [List.length_append, block_length, wm, wp]; omega
  have b3 : (fun (j a : Fin 2) => w.trace.path ((centre e r : ℤ) +
      if j = 0 then -(innerCut e r : ℤ) else innerCut e r) a - w.trace.path (centre e r) a) =
      R.mainOffsets := by
    funext j a
    rw [hx (centre e r) (by omega), ← hN]
    fin_cases j
    · have := C.offm a
      rw [← hx (A.length + R.before.moves.length) (by omega)] at this
      simpa using this
    · have := C.offp a
      rw [← hx (A.length + R.before.moves.length + innerCut e r + innerCut e r) (by omega)] at this
      simpa using this
  unfold passageRecord
  simp only [hh, hb, ite_eq_right hp, b1, b2, b3, Bool.false_eq_true, ite_false, Option.map_none,
    Option.getD_none]
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8⟩ := R
  simp only at r5 r6 r7 r8 ⊢
  rw [r5, r6, r7, r8.1, r8.2]

end CriticalFK.P1502
