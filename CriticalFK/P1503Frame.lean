import CriticalFK.P1503Defs
import CriticalFK.P578Gain

/-! The path of a trace which begins with the main word whose preparation holds one large ring. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1503
open CriticalFK.I01 CriticalFK.P578

/-- Reading inside the second part of a word. -/
theorem seg {W U V Q : List Move} (h : W = U ++ (V ++ Q)) {k : ℕ} (hk : k ≤ V.length) (a : Fin 2) :
    wsum (W.take (U.length + k)) a = wsum U a + wsum (V.take k) a := by
  rw [h, List.take_length_add_append, List.take_append_of_le_length hk, wsum_append]

theorem seg_block {W U V Q : List Move} (h : W = U ++ (V ++ Q)) {S : List Move} (hS : W <+: S) :
    (S.drop U.length).take V.length = V := by
  obtain ⟨Q',rfl⟩ := hS
  rw [h, List.append_assoc, List.drop_left, List.append_assoc, List.take_left]

theorem block_drop (B : S20.RawBlock S20.DiskPayload) (k : ℕ) (a : Fin 2) :
    movesSum (B.moves.drop k) a = wsum ((blockWord B).drop k) a := by
  rw [movesSum_word, blockWord, List.map_drop]

theorem wsum_split (l : List Move) (k : ℕ) (a : Fin 2) :
    wsum l a = wsum (l.take k) a + wsum (l.drop k) a := by
  rw [← wsum_append, List.take_append_drop]

theorem path_take (T : SegmentTrace) (s : ℕ) (a : Fin 2) :
    T.path (s : ℤ) a = wsum (T.steps.take s) a := by
  unfold SegmentTrace.path wsum; rw [Int.toNat_natCast]

theorem trace_path {T : SegmentTrace} {W : List Move} (h : W <+: T.steps) {s : ℕ}
    (hs : s ≤ W.length) (a : Fin 2) : T.path (s : ℤ) a = wsum (W.take s) a := by
  obtain ⟨Q,hQ⟩ := h
  rw [path_take, ← hQ, List.take_append_of_le_length hs]

theorem block_length (B : S20.RawBlock S20.DiskPayload) : (blockWord B).length = B.moves.length := by
  simp [blockWord]

theorem ring_sum (a₀ : Fin 2) (runs : List ℕ) (J : S08.Filling) (a : Fin 2) :
    wsum [(ringStep (sideOf a₀) runs, J)] a = if a = a₀ then (runs.length : ℤ) - 2 else 0 := by
  have h1 : (S08.forgetStep (ringStep (sideOf a₀) runs)).1 = sideOf a₀ := by
    unfold ringStep; rfl
  unfold wsum
  rw [List.map_singleton, List.sum_singleton, h1, forget_ring]
  fin_cases a₀ <;> fin_cases a <;> simp [sideOf]

/-- Everything which is needed about the path. Base `t`, ring at `u`, outer cut `n`, end `w`. -/
structure Frame (e : PassageCase) (r P : ℝ) (R : PassageRecord) (T : SegmentTrace)
    (t u n w : ℕ) (runs : List ℕ) (J : S08.Filling) (a₁ : ℤ) : Prop where
  base : t = n + outerCut e r false
  cutle : innerCut e r ≤ outerCut e r false
  un : u < n
  tw : w = t + outerCut e r true + tailLength r
  wT : w ≤ T.steps.length
  step : T.steps[u]? = some (ringStep (sideOf e.half.coordinate) runs, J)
  small : |(a₁ : ℝ)| ≤ (slack e : ℝ) * P
  early : ∀ s ≤ u, ∀ a, |(T.path s a : ℝ)| ≤ (slack e : ℝ) * P
  mid : ∀ s, u < s → s ≤ n → ∀ a, |(T.path s a - T.path n a : ℝ)| ≤ 2 * ((slack e : ℝ) * P)
  ring : T.path n e.half.coordinate - T.path u e.half.coordinate = (runs.length : ℤ) - 2 + a₁
  other : ∀ a, a ≠ e.half.coordinate → |(T.path n a : ℝ)| ≤ 2 * ((slack e : ℝ) * P)
  late : ∀ s, n ≤ s → s ≤ w → ∀ a,
    |(T.path s a - T.path t a : ℝ)| ≤ ((e.bound : ℝ) + e.regime.v) * P
  cut : T.path n e.half.coordinate - T.path t e.half.coordinate =
    cutValue R ⟨e.half.coordinate,false⟩ (cutLength e r false)
  central : ∀ j : ℤ, |j| ≤ innerCut e r → ∀ a,
    |(T.path (t + j) a - T.path t a : ℝ)| ≤ (e.regime.v : ℝ) / 10 * P
  off0 : ∀ a, T.path ((t : ℤ) + -(innerCut e r : ℤ)) a - T.path t a = R.mainOffsets 0 a
  off1 : ∀ a, T.path ((t : ℤ) + innerCut e r) a - T.path t a = R.mainOffsets 1 a
  blockm : (T.steps.drop n).take (outerCut e r false - innerCut e r) = blockWord R.before
  blockp : (T.steps.drop (t + innerCut e r)).take (outerCut e r true - innerCut e r) =
    blockWord R.after

theorem frame {e : PassageCase} {d : ℕ} (he : e.Valid d) {r P : ℝ} (hr : 2 ≤ r) (hP : 0 < P)
    {R : PassageRecord} (hR : RegularRecord e r P R) {A₀ A₁ Gm Gp Z : List Move} {runs : List ℕ}
    {J : S08.Filling}
    (hw : Windows e r P R (A₀ ++ (ringStep (sideOf e.half.coordinate) runs, J) :: A₁) Gm Gp Z)
    (h0 : Stays A₀ ((slack e : ℝ) * P)) (h1 : Stays A₁ ((slack e : ℝ) * P))
    (hZ : Stays Z ((slack e : ℝ) * P)) {T : SegmentTrace}
    (hT : mainWord R (A₀ ++ (ringStep (sideOf e.half.coordinate) runs, J) :: A₁) Gm Gp Z <+:
      T.steps) :
    Frame e r P R T (centre e r) A₀.length (leadLength e r)
      (mainWord R (A₀ ++ (ringStep (sideOf e.half.coordinate) runs, J) :: A₁) Gm Gp Z).length
      runs J (wsum A₁ e.half.coordinate) := by
  have hsl : 0 < (slack e : ℝ) * P := mul_pos (slack_pos he) hP
  have hv : (0 : ℝ) < e.regime.v := by exact_mod_cast he.1.2.2.2.2.1
  have hiv : 10 * (e.regime.inset : ℝ) < e.regime.v := by exact_mod_cast he.1.2.2.2.2.2.2.2.2.2
  have hvP : 0 < (e.regime.v : ℝ) * P := by positivity
  have hsv : (slack e : ℝ) * P ≤ (e.regime.v : ℝ) / 40 * P := by
    have : (slack e : ℝ) = e.regime.inset / 4 := by simp [slack]
    rw [this]; nlinarith
  have hcut : ∀ b, innerCut e r ≤ outerCut e r b := fun b => by
    have hq := he.1.2.1
    unfold innerCut outerCut
    apply Nat.floor_le_floor
    have h1 : (e.regime.eta : ℝ) ≤ ((if b = true then e.regime.outerAfter else
        e.regime.outerBefore : ℚ) : ℝ) := by
      cases b
      · exact_mod_cast (hq.trans_le (min_le_left _ _)).le
      · exact_mod_cast (hq.trans_le (min_le_right _ _)).le
    nlinarith
  have hct : outerCut e r false ≤ centre e r := by
    unfold outerCut centre
    apply Nat.floor_le_floor
    simp only [Bool.false_eq_true, ite_false, design]
    push_cast; nlinarith
  obtain ⟨-,l2,-,l4,-,-,hoff,hbox,-⟩ := hR
  obtain ⟨n1,z1,⟨m1,m2,m3⟩,p1,p2,p3⟩ := hw
  set M : Move := (ringStep (sideOf e.half.coordinate) runs, J) with hM
  set A := A₀ ++ M :: A₁ with hA
  set B := blockWord R.before with hB
  set C := blockWord R.after with hC
  have lB : B.length = outerCut e r false - innerCut e r := (block_length _).trans l2
  have lC : C.length = outerCut e r true - innerCut e r := (block_length _).trans l4
  have q0 : mainWord R A Gm Gp Z = [] ++ (A₀ ++ (M :: A₁ ++ (B ++ (Gm ++ (Gp ++ (C ++ Z)))))) := by
    simp [mainWord, hA]; rfl
  have q0' : mainWord R A Gm Gp Z = (A₀ ++ [M]) ++ (A₁ ++ (B ++ (Gm ++ (Gp ++ (C ++ Z))))) := by
    simp [mainWord, hA]; rfl
  have q1 : mainWord R A Gm Gp Z = A ++ (B ++ (Gm ++ (Gp ++ (C ++ Z)))) := rfl
  have q2 : mainWord R A Gm Gp Z = (A ++ B) ++ (Gm ++ (Gp ++ (C ++ Z))) := by simp [q1]
  have q3 : mainWord R A Gm Gp Z = (A ++ B ++ Gm) ++ (Gp ++ (C ++ Z)) := by simp [q1]
  have q4 : mainWord R A Gm Gp Z = (A ++ B ++ Gm ++ Gp) ++ (C ++ Z) := by simp [q1]
  have q5 : mainWord R A Gm Gp Z = (A ++ B ++ Gm ++ Gp ++ C) ++ (Z ++ []) := by simp [q1]
  generalize mainWord R A Gm Gp Z = W at *
  have hlen : W.length = A.length + B.length + Gm.length + Gp.length + C.length + Z.length := by
    rw [q5]; simp; omega
  have lA : A.length = A₀.length + 1 + A₁.length := by simp [hA]; omega
  unfold leadLength at n1 ⊢
  unfold tailLength at z1
  have c1 := hcut false
  have c2 := hcut true
  -- values of the path
  have x0 : ∀ s ≤ A₀.length, ∀ a, T.path s a = wsum (A₀.take s) a := fun s hs a => by
    rw [trace_path hT (by omega)]
    simpa [wsum_nil] using seg q0 hs a
  have x1 : ∀ k ≤ A₁.length, ∀ a, T.path (A₀.length + 1 + k : ℕ) a =
      wsum A₀ a + wsum [M] a + wsum (A₁.take k) a := fun k hk a => by
    rw [trace_path hT (by omega)]
    simpa [wsum_append] using seg q0' hk a
  have x2 : ∀ k ≤ B.length, ∀ a, T.path (A.length + k : ℕ) a = wsum A a + wsum (B.take k) a :=
    fun k hk a => by rw [trace_path hT (by omega)]; exact seg q1 hk a
  have x3 : ∀ k ≤ Gm.length, ∀ a, T.path (A.length + B.length + k : ℕ) a =
      wsum A a + wsum B a + wsum (Gm.take k) a := fun k hk a => by
    rw [trace_path hT (by omega)]
    simpa [wsum_append] using seg q2 hk a
  have x4 : ∀ k ≤ Gp.length, ∀ a, T.path (A.length + B.length + Gm.length + k : ℕ) a =
      wsum A a + wsum B a + wsum Gm a + wsum (Gp.take k) a := fun k hk a => by
    rw [trace_path hT (by omega)]
    simpa [wsum_append, add_assoc] using seg q3 hk a
  have x5 : ∀ k ≤ C.length, ∀ a,
      T.path (A.length + B.length + Gm.length + Gp.length + k : ℕ) a =
      wsum A a + wsum B a + wsum Gm a + wsum Gp a + wsum (C.take k) a := fun k hk a => by
    rw [trace_path hT (by omega)]
    simpa [wsum_append, add_assoc] using seg q4 hk a
  have x6 : ∀ k ≤ Z.length, ∀ a,
      T.path (A.length + B.length + Gm.length + Gp.length + C.length + k : ℕ) a =
      wsum A a + wsum B a + wsum Gm a + wsum Gp a + wsum C a + wsum (Z.take k) a := fun k hk a => by
    rw [trace_path hT (by omega)]
    simpa [wsum_append, add_assoc] using seg q5 hk a
  have ht : centre e r = A.length + B.length + Gm.length := by omega
  have xt : ∀ a, T.path (centre e r : ℕ) a = wsum A a + wsum B a - R.mainOffsets 0 a := fun a => by
    rw [ht, x3 _ le_rfl, List.take_length, m2]; ring
  have xn : ∀ a, T.path (centre e r - outerCut e r false : ℕ) a = wsum A a := fun a => by
    rw [← n1]; simpa [wsum_nil] using x2 0 (Nat.zero_le _) a
  have xA : ∀ a, wsum A a = wsum A₀ a + wsum [M] a + wsum A₁ a := fun a => by
    rw [hA, show A₀ ++ M :: A₁ = A₀ ++ ([M] ++ A₁) by simp, wsum_append, wsum_append]; ring
  -- cut values
  have cb : ∀ k ≤ B.length, ∀ a, wsum (B.take (B.length - k)) a - wsum B a + R.mainOffsets 0 a =
      cutValue R ⟨a,false⟩ k := fun k hk a => by
    simp only [cutValue, Bool.false_eq_true, ite_false]
    rw [block_drop, ← block_length, ← hB, wsum_split B (B.length - k) a]; ring
  have ca : ∀ k ≤ C.length, ∀ a, R.mainOffsets 1 a + wsum (C.take k) a =
      cutValue R ⟨a,true⟩ k := fun k hk a => by
    simp only [cutValue, ite_true]
    rw [← blockWord_take]
  have hs0 : ∀ a, |(wsum A₀ a : ℝ)| ≤ (slack e : ℝ) * P := fun a => by
    simpa using h0 _ le_rfl a
  have hs1 : ∀ a, |(wsum A₁ a : ℝ)| ≤ (slack e : ℝ) * P := fun a => by
    simpa using h1 _ le_rfl a
  have bm : ∀ k ≤ B.length, ∀ a,
      |((wsum (B.take k) a - wsum B a + R.mainOffsets 0 a : ℤ) : ℝ)| < (e.bound : ℝ) * P :=
    fun k hk a => by
      have h2 := cb (B.length - k) (Nat.sub_le _ _) a
      rw [show B.length - (B.length - k) = k by omega] at h2
      rw [h2]
      exact hbox ⟨a,false⟩ _ (by simp only [cutLength]; omega)
  have bp : ∀ k ≤ C.length, ∀ a,
      |((R.mainOffsets 1 a + wsum (C.take k) a : ℤ) : ℝ)| < (e.bound : ℝ) * P := fun k hk a => by
    rw [ca k hk a]
    exact hbox ⟨a,true⟩ _ (by simp only [cutLength]; omega)
  have hbP : 0 < (e.bound : ℝ) * P := by
    have : (0 : ℝ) < e.bound := by exact_mod_cast he.2.1
    positivity
  have gm : ∀ k ≤ Gm.length, ∀ a,
      |(T.path (A.length + B.length + k : ℕ) a - T.path (centre e r : ℕ) a : ℝ)| ≤
        (e.regime.v : ℝ) / 10 * P := fun k hk a => by
    rw [x3 k hk, xt]
    have g1 := abs_le.1 (m3 k hk a)
    have g2 := abs_lt.1 (hoff 0 a)
    push_cast
    rw [abs_le]; constructor <;> linarith
  have gp : ∀ k ≤ Gp.length, ∀ a,
      |(T.path (A.length + B.length + Gm.length + k : ℕ) a - T.path (centre e r : ℕ) a : ℝ)| ≤
        (e.regime.v : ℝ) / 10 * P := fun k hk a => by
    rw [x4 k hk, xt, m2]
    have g1 := abs_le.1 (p3 k hk a)
    push_cast
    rw [abs_le]; constructor <;> linarith
  refine
    { base := by omega
      cutle := c1
      un := by omega
      tw := by unfold tailLength; omega
      wT := hT.length_le
      step := ?_
      small := hs1 _
      early := fun s hs a => by rw [x0 s hs]; exact h0 s hs a
      mid := ?_, ring := ?_, other := ?_, late := ?_, cut := ?_, central := ?_
      off0 := ?_, off1 := ?_, blockm := ?_, blockp := ?_ }
  · obtain ⟨Q,hQ⟩ := hT
    rw [← hQ, q0]; simp [hM]
  · intro s hs1' hs2 a
    obtain ⟨k,rfl⟩ : ∃ k, s = A₀.length + 1 + k := ⟨s - (A₀.length + 1), by omega⟩
    rw [x1 k (by omega), xn, xA]
    have g1 := abs_le.1 (h1 k (by omega) a)
    have g2 := abs_le.1 (hs1 a)
    push_cast
    rw [abs_le]; constructor <;> linarith
  · rw [xn, xA, x0 _ le_rfl, List.take_length, hM, ring_sum, ite_eq_left rfl]; ring
  · intro a ha
    rw [xn, xA, hM, ring_sum, ite_eq_right ha]
    have g1 := abs_le.1 (hs0 a)
    have g2 := abs_le.1 (hs1 a)
    push_cast
    rw [abs_le]; constructor <;> linarith
  · intro s hs1' hs2 a
    by_cases k1 : s ≤ A.length + B.length
    · obtain ⟨k,rfl⟩ : ∃ k, s = A.length + k := ⟨s - A.length, by omega⟩
      rw [x2 k (by omega), xt]
      have g1 := abs_lt.1 (bm k (by omega) a)
      push_cast at g1 ⊢
      rw [abs_le]; constructor <;> linarith
    by_cases k2 : s ≤ A.length + B.length + Gm.length
    · obtain ⟨k,rfl⟩ : ∃ k, s = A.length + B.length + k := ⟨s - (A.length + B.length), by omega⟩
      exact (gm k (by omega) a).trans (by linarith)
    by_cases k3 : s ≤ A.length + B.length + Gm.length + Gp.length
    · obtain ⟨k,rfl⟩ : ∃ k, s = A.length + B.length + Gm.length + k :=
        ⟨s - (A.length + B.length + Gm.length), by omega⟩
      exact (gp k (by omega) a).trans (by linarith)
    by_cases k4 : s ≤ A.length + B.length + Gm.length + Gp.length + C.length
    · obtain ⟨k,rfl⟩ : ∃ k, s = A.length + B.length + Gm.length + Gp.length + k :=
        ⟨s - (A.length + B.length + Gm.length + Gp.length), by omega⟩
      rw [x5 k (by omega), xt, m2, p2]
      have g1 := abs_lt.1 (bp k (by omega) a)
      push_cast at g1 ⊢
      rw [abs_le]; constructor <;> linarith
    · obtain ⟨k,rfl⟩ : ∃ k, s = A.length + B.length + Gm.length + Gp.length + C.length + k :=
        ⟨s - (A.length + B.length + Gm.length + Gp.length + C.length), by omega⟩
      rw [x6 k (by omega), xt, m2, p2]
      have g1 := abs_lt.1 (bp C.length le_rfl a)
      have g2 := abs_le.1 (hZ k (by omega) a)
      rw [List.take_length] at g1
      push_cast at g1 ⊢
      rw [abs_le]; constructor <;> linarith
  · rw [xn, xt, ← cb _ (by simp only [cutLength]; omega)]
    rw [show B.length - cutLength e r false = 0 by simp only [cutLength]; omega,
      List.take_zero, wsum_nil]; ring
  · intro j hj a
    obtain ⟨j1,j2⟩ := abs_le.1 hj
    rcases le_total j 0 with hj0 | hj0
    · have := gm (Gm.length - j.natAbs) (Nat.sub_le _ _) a
      rwa [show ((A.length + B.length + (Gm.length - j.natAbs) : ℕ) : ℤ) = (centre e r : ℤ) + j by
        omega] at this
    · have := gp j.natAbs (by omega) a
      rwa [show ((A.length + B.length + Gm.length + j.natAbs : ℕ) : ℤ) = (centre e r : ℤ) + j by
        omega] at this
  · intro a
    have := x3 0 (Nat.zero_le _) a
    simp only [add_zero, List.take_zero, wsum_nil] at this
    rw [show (centre e r : ℤ) + -(innerCut e r : ℤ) = (A.length + B.length : ℕ) by omega, xt, this]
    ring
  · intro a
    have := x4 _ le_rfl a
    rw [List.take_length, m2, p2] at this
    rw [show (centre e r : ℤ) + (innerCut e r : ℤ) = (A.length + B.length + Gm.length + Gp.length : ℕ)
      by omega, xt, this]
    ring
  · rw [← n1, ← lB]; exact seg_block q1 hT
  · rw [ht, show A.length + B.length + Gm.length + innerCut e r = (A ++ B ++ Gm ++ Gp).length by
      simp; omega, ← lC]
    exact seg_block q4 hT

end CriticalFK.P1503
