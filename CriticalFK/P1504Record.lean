import CriticalFK.P1504Inner

/-! The path in the lost disk, and the record of the sample. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1504
open CriticalFK.I01 CriticalFK.P578 CriticalFK.P1502

theorem helper_cuts {e : PassageCase} {d : ℕ} (he : e.Valid d) {r : ℝ} (hr : 1 ≤ r) :
    helperInner e r ≤ helperOuterCut e r := by
  have h : (e.regime.helperEta : ℝ) < e.regime.helperOuter := by exact_mod_cast he.1.2.2.2.1
  unfold helperInner helperOuterCut
  apply Nat.floor_le_floor; nlinarith

section Sample
variable {e : PassageCase} {d : ℕ} {r P : ℝ} {R : PassageRecord} {T' : SegmentTrace} {Y : ℤ}
  {s' : ℕ} {B : S20.RawBlock S20.DiskPayload} {G : List Move}

theorem helper_block (hk : e.kind = .negative) (hR : RegularRecord e r P R)
    (hB : R.helper = some B) : B.first = helperInner e r ∧
      B.moves.length = helperOuterCut e r - helperInner e r ∧
      ∀ a, ∀ i ≤ B.moves.length,
        |((R.helperOffsets a - seamNear e P + movesSum (B.moves.take i) a : ℤ) : ℝ)| <
          (e.bound : ℝ) * P := by
  have h := hR.2.2.2.2.2.2.2.2.2.2.2
  rw [ite_eq_left (by simp [PassageCase.hasHelper, hk])] at h
  obtain ⟨B',h1,h2,h3,-,h5⟩ := h
  obtain rfl : B' = B := Option.some.inj (h1.symm.trans hB)
  exact ⟨h2,h3,fun a => (h5 a).1⟩

theorem inner_path (he : e.Valid d) (hk : e.kind = .negative) (hr : 1 ≤ r) (hP : 1 ≤ P)
    (hR : RegularRecord e r P R) (hB : R.helper = some B)
    (hG : InnerFits e r P R Y (seamNear e P) (seamNear e P) s' G)
    (hT : G ++ blockWord B <+: T'.steps) :
    helperOuterCut e r ≤ T'.steps.length ∧
    (∀ k ≤ helperInner e r, ∀ a, |(T'.path (k : ℤ) a : ℝ)| ≤ (e.regime.v : ℝ) / 20 * P) ∧
    (∀ k ≤ helperOuterCut e r, ∀ a, |(T'.path (k : ℤ) a : ℝ)| ≤ (jump e : ℝ) * P / 8) ∧
    T'.path (helperInner e r : ℤ) 0 = R.helperOffsets 0 - seamNear e P + (s' - Y) ∧
    T'.path (helperInner e r : ℤ) 1 = R.helperOffsets 1 - seamNear e P - (s' - Y) := by
  obtain ⟨-,b2,b3⟩ := helper_block hk hR hB
  obtain ⟨g1,g2,g3,g4,g5⟩ := hG
  have hc := helper_cuts he hr
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := scales he hP
  obtain ⟨-,-,n3,n4⟩ := near_bounds he hP
  have hl : (G ++ blockWord B).length = helperOuterCut e r := by
    rw [List.length_append, block_length, b2, g2]; omega
  have hx : ∀ k ≤ helperInner e r, ∀ a, T'.path (k : ℤ) a = wsum (G.take k) a := by
    intro k h a
    rw [trace_path hT (by omega), List.take_append_of_le_length (by omega)]
  have hi : ∀ a, T'.path (helperInner e r : ℤ) a = wsum G a := by
    intro a; rw [hx _ le_rfl, ← g2, List.take_length]
  have small : ∀ k ≤ helperInner e r, ∀ a,
      |(T'.path (k : ℤ) a : ℝ)| ≤ (e.regime.v : ℝ) / 20 * P := by
    intro k h a; rw [hx k h]; exact g5 k (by omega) a
  refine ⟨hl ▸ hT.length_le, small, fun k h a => ?_, by rw [hi, g3], by rw [hi, g4]⟩
  rcases le_total k (helperInner e r) with h1 | h1
  · have := small k h1 a; linarith
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h1
  have e1 : T'.path ((helperInner e r + q : ℕ) : ℤ) a =
      wsum G a + movesSum (B.moves.take q) a := by
    rw [trace_path hT (by omega), block_take, ← g2]
    have := seg (W := G ++ blockWord B) (U := G) (V := blockWord B) (Q := []) (by simp)
      (k := q) (by rw [block_length]; omega) a
    exact this
  have h2 := abs_lt.1 (b3 a q (by omega))
  have h3 := abs_le.1 g1
  have h4 : |(wsum G a : ℝ) - (R.helperOffsets a - seamNear e P)| ≤ (sourceWidth e : ℝ) * P := by
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · rw [g3]; push_cast at h3 ⊢; rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
    · rw [g4]; push_cast at h3 ⊢; rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
  have h5 := abs_le.1 h4
  rw [e1]
  push_cast at h2 ⊢
  rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h5.1, h5.2]

variable {y : TargetedSample} {s j : ℕ} {J : S08.Filling} {z₀ : ℤ} {A Gm Gp Z₀ Z₁ : List Move}

theorem record_read (he : e.Valid d) (hk : e.kind = .negative) (hr : 1 ≤ r) (hP : 1 ≤ P)
    (hv : 1 ≤ (e.regime.v : ℝ) * P) (hR : RegularRecord e r P R) (hpl : PlainRecord R)
    (hA : A.length = leadLength e r) (hg : GapsFit e r P R Gm Gp)
    (hT : mainWord R A Gm Gp Z₀ <+: y.trace.steps) (hb : y.base = centre e r)
    (F : Facts e r P R y.trace y.base s j J z₀) (hJ : J.1 = j)
    (hB : R.helper = some B)
    (hG : InnerFits e r P R (lossSlot e r R z₀ j) (seamNear e P) (seamNear e P) s' G)
    (hT' : G ++ blockWord B <+: T'.steps) {tail : List S08.RawMove} :
    passageRecord e r P ⟨y.trace, y.base, ⟨.negative, s⟩,
      some (lostCharge s (lossSlot e r R z₀ j).toNat s' J T' tail)⟩ = R := by
  have hh : e.hasHelper = true := by simp [PassageCase.hasHelper, hk]
  have hp : e.kind ≠ .positive := by simp [hk]
  obtain ⟨p1,p2,p3,-,-⟩ := places he hr
  obtain ⟨l1,l2,l3⟩ := lengths (Z₀ := Z₀) he hr hR hA hg
  obtain ⟨f1,f2,f3⟩ := helper_block hk hR hB
  obtain ⟨i1,-,-,i4,i5⟩ := inner_path he hk hr hP hR hB hG hT'
  obtain ⟨a1,a2⟩ := anchor_eq (T' := T') (tail := tail) he hP hv F hJ hG.1
  obtain ⟨r1,r2,r3,r4,r5,r6,-,-,-,-,r7,-⟩ := hR
  rw [ite_eq_right hp] at r7
  obtain ⟨⟨wm,om,-⟩,wp,op,-⟩ := hg
  have lA : A.length = centre e r - outerCut e r false := hA
  have r2' : R.before.moves.length = outerCut e r false - innerCut e r := r2
  have r4' : R.after.moves.length = outerCut e r true - innerCut e r := r4
  have hc := helper_cuts he hr
  have hx : ∀ u ≤ (mainWord R A Gm Gp Z₀).length, ∀ a, y.trace.path (u : ℤ) a =
      wsum ((mainWord R A Gm Gp Z₀).take u) a := fun u hu a => trace_path hT hu a
  have b1 : y.trace.block (centre e r - outerCut e r false) (outerCut e r false - innerCut e r)
      (-(outerCut e r false : ℤ)) = R.before := by
    rw [← r1]
    exact block_read (U := A) hT hpl.1 rfl lA.symm (by rw [block_length, r2'])
  have b2 : y.trace.block (centre e r + innerCut e r) (outerCut e r true - innerCut e r)
      (innerCut e r) = R.after := by
    rw [← r3]
    refine block_read (U := A ++ blockWord R.before ++ Gm ++ Gp) (V := blockWord R.after) (Q := Z₀)
      ?_ hpl.2.1 rfl ?_ (by rw [block_length, r4'])
    · simpa [mainWord] using hT
    · simp only [List.length_append, block_length, wm, wp]; omega
  have hw1 : ∀ a, wsum ((mainWord R A Gm Gp Z₀).take (centre e r - innerCut e r)) a =
      wsum (A ++ blockWord R.before) a := by
    intro a
    rw [show mainWord R A Gm Gp Z₀ = (A ++ blockWord R.before) ++ (Gm ++ (Gp ++
      (blockWord R.after ++ Z₀))) by simp [mainWord], List.take_left' ]
    rw [List.length_append, block_length]; omega
  have hw2 : ∀ a, wsum ((mainWord R A Gm Gp Z₀).take (centre e r)) a =
      wsum (A ++ blockWord R.before) a + wsum Gm a := by
    intro a
    rw [show mainWord R A Gm Gp Z₀ = (A ++ blockWord R.before ++ Gm) ++ (Gp ++
      (blockWord R.after ++ Z₀)) by simp [mainWord], List.take_left', wsum_append]
    simp only [List.length_append, block_length]; omega
  have hw3 : ∀ a, wsum ((mainWord R A Gm Gp Z₀).take (centre e r + innerCut e r)) a =
      wsum (A ++ blockWord R.before) a + wsum Gm a + wsum Gp a := by
    intro a
    rw [show mainWord R A Gm Gp Z₀ = (A ++ blockWord R.before ++ Gm ++ Gp) ++
      (blockWord R.after ++ Z₀) by simp [mainWord], List.take_left', wsum_append, wsum_append]
    simp only [List.length_append, block_length]; omega
  have b3 : (fun (j a : Fin 2) => y.trace.path ((centre e r : ℤ) +
      if j = 0 then -(innerCut e r : ℤ) else innerCut e r) a - y.trace.path (centre e r) a) =
      R.mainOffsets := by
    funext j a
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [ite_eq_left rfl, show (centre e r : ℤ) + -(innerCut e r : ℤ) =
        ((centre e r - innerCut e r : ℕ) : ℤ) by omega, hx _ (by omega), hx _ (by omega),
        hw1, hw2, om]; ring
    · rw [ite_eq_right (by decide), show (centre e r : ℤ) + (innerCut e r : ℤ) =
        ((centre e r + innerCut e r : ℕ) : ℤ) by omega, hx _ (by omega), hx _ (by omega),
        hw2, hw3, op]; ring
  have b4 : T'.block (helperInner e r) (helperOuterCut e r - helperInner e r)
      (helperInner e r) = B := by
    rw [← f1]
    exact block_read (U := G) (Q := []) (by simpa using hT') (hpl.2.2 B hB) rfl hG.2.1.symm
      (by rw [block_length, f2])
  have b5 : (fun a : Fin 2 => (HelperRun.path ⟨[],J,s',T'⟩ tail (helperInner e r) a +
      ((lostCharge s (lossSlot e r R z₀ j).toNat s' J T' tail).anchorDistance y.trace
        (y.trace.label y.base e.half.coordinate +
          if a = 0 then -(seamNear e P : ℤ) else - -(seamNear e P : ℤ)) (decide (a = 0)) : ℤ))) =
      R.helperOffsets := by
    funext a
    rw [run_path _ _ (hc.trans i1)]
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · simp only [ite_true, decide_true]
      rw [a1, i4]; ring
    · simp only [one_ne_zero, ite_false, decide_false, neg_neg]
      rw [a2, i5]; ring
  have b4' : (lostCharge s (lossSlot e r R z₀ j).toNat s' J T' tail).run.trace = T' := rfl
  unfold passageRecord
  simp only [hh, ite_true, ite_eq_right hp, Option.map_some, Option.getD_some, b4', b4,
    PassageView.label]
  refine Eq.trans (congrArg₂ (fun f g => S20.BufferedRecord.mk _ _ f _ _ _ g _)
    (Eq.trans ?_ b3) b5) ?_
  · rw [hb]
  · rw [hb, b1, b2]
    obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩ := R
    simp only at r5 r6 r7 hB ⊢
    rw [r5, r6, r7, hB]

end Sample
end CriticalFK.P1504
