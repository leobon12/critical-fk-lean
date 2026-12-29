import CriticalFK.P1939Marks
import CriticalFK.P1939Slice
import CriticalFK.P1939Long

/-! P1939 (`P1885.Gap8`): **the outer side of a slice of a designated ring** (`outer_case`). The second and the last but one label stand below the active slot, above the lowest slot of
the ring, or next to a neutral mark; `ends8` says which ends can be there. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1939
open I01 S08 P965 P1645 P1647 P1648 P1338 P1938 P1885
open P1649 (On IsA IsT Bd Rim Alive)
open P1884 (Smp Op jump_U)
open P1801 (prts IsEnd)
open P865 (isRing ring_jump)
open P1514 (cuts)
open P1793 (sd)
open P1681 (ringNum)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {i : ℕ} {r : MosaicRequest}

theorem outer_case (Z : Site p ω m c) (F : Falls p ω m c) (hi : (P865.reqs c)[i]? = some r) (hr : isRing r = true) (hs : (i, true, 0) ∈ prts c) :
    ∀ᶠ j in atTop, Goal8 p ω m c (i, true, 0) j := by
  have hop : Op c r.address i r := ⟨hi, rfl, .inr (ring_jump hr).1⟩
  have hn := here_of Z hop
  have E := Z.good.env
  obtain ⟨s, hside⟩ := P1648.ring_side E hi hr
  obtain ⟨k, hk, rfl⟩ := P1884.exists_kind s
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hr
  have rU := rd_last Z hop (sd k)
  have rT := rd_first Z hop.1 hop.2.1 hop.moves (sd k)
  have top := ends8 Z F hop hk (near_rd Z hn rU true) (rU.kk.addc _)
  have bot := ends8 Z F hop hk (near_rd Z hn rT false) (rT.kk.addc _)
  -- next to a mark there is no end
  have mark : ∀ t, (t = (ringTimes r).1 ∨ t = (ringTimes r).2) → ∀ κ : ℤ, ∀ᶠ j in atTop, Neutral t → c.Realized (p.finite j ω) (p.scale j) m → ∀ z e runs,
      jumpAt (p.finite j ω) (p.scale j) c.key.requests m r.address i z e → e.step = .face (sd k) runs → ∀ b g v, On (p.finite j ω) r.address (UU p ω m c i j) (sd k) g v →
        (g : ℤ) = P965.sideLen (p.finite j ω) r.address (UU p ω m c i j) (sd k) + κ - ⌊(runs.length : ℝ) * mosaicTime m t⌋₊ → ¬ Bd (p.finite j ω) r.address (TT p ω m c i j) v →
          CEnd c (p.finite j ω) (p.scale j) m b v → False := by
    intro t ht κ
    by_cases hneu : Neutral t
    swap
    · exact .of_forall fun j h => (hneu h).elim
    obtain ⟨h1, h2, h3⟩ := near_mark Z hi hr hside ht hneu κ
    filter_upwards [ends8 Z F hop hk h2 h1, h3] with j h4 h5 _ hj z e runs hz he b g v ho hg hT hb
    have eU : ln p ω m c r.address i (sd k) j = P965.sideLen (p.finite j ω) r.address (UU p ω m c i j) (sd k) := by
      have := (P1935.jump_cut hi rfl (ring_jump hr).1 (Z.smp hj)).2
      unfold ln
      exact congrArg (fun l => (P965.sideLen (p.finite j ω) r.address l (sd k) : ℤ)) this.symm
    rcases h4 hj b g v ho (by rw [eU, h5 z e runs hz he]; exact hg) hT hb with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  have t1 := ring_ends E.set.legal c1
  have t2 := ring_ends E.set.legal c2
  filter_upwards [Z.real, top, bot, mark _ (.inl rfl) 0, mark _ (.inr rfl) 3, mark _ (.inr rfl) 2, mark _ (.inl rfl) (-1), ring_long Z.good hi hr 5, ring_state E hi hr, hside, E.set.legal.at hi] with
    j hj a1 a2 a3 a4 a5 a6 a7 ⟨d, z, e, s', runs, b1, b2, b3, b4, b5, b6, b7, b8⟩ a8 hv
  obtain ⟨runs', b9⟩ := a8 z e b3
  cases b7.symm.trans b9
  obtain ⟨-, b10, -⟩ := face_eats b1 b2 b3.1 b3.2 b7 (by omega)
  obtain ⟨_, _, _, _, l1, -, l3, -, l5, -⟩ := face_read hi hr hv
  cases b3.1.symm.trans l1.1; cases b3.2.symm.trans l1.2; cases b7.symm.trans l3
  have l6 := (a7 z e _ runs b3 b7).1
  let A := Z.smp hj
  obtain ⟨w1, w2⟩ := P1935.jump_cut hi rfl (ring_jump hr).1 A
  have S := outer_span A hi hr b3 b7 (by omega)
  have at' := fun {v δ} (h : (v, δ) ∈ A.I (i, true, 0)) => outer_at A hi hr h b3 b7
  have len : P965.sideLen A.x r.address (A.U i) (sd k) + 2 = P965.sideLen A.x r.address (A.T i) (sd k) + runs.length := by
    rw [w1, w2]
    exact (congrArg (· + 2) (sideLen_eq b5 (sd k))).trans (b10.trans (congrArg (· + runs.length) (sideLen_eq b3.1 (sd k)).symm))
  change ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ ≤ runs.length at l5
  have S : Span A (i, true, 0) (if (if sd k = .left then ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ else runs.length - ⌊(runs.length : ℝ) * (cuts m r).2⌋₊) = 0 then 1 else 0)
      (⌊(runs.length : ℝ) * (cuts m r).2⌋₊ - ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ - 1) := S
  have at' : ∀ {v δ}, (v, δ) ∈ A.I (i, true, 0) → ¬ Bd A.x r.address (A.T i) v ∧ ∀ D : ℕ, 1 ≤ D →
      (D : ℤ) = (if sd k = .left then (⌊(runs.length : ℝ) * (cuts m r).1⌋₊ : ℤ) + δ - 1 else ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ - 1 - δ) →
      ∃ g : ℕ, On A.x r.address (A.U i) (sd k) g v ∧ (g : ℤ) = P965.sideLen A.x r.address (A.U i) (sd k) - D := at'
  -- begin and end of the slice are the ends of the ring, or marks
  have m1 : ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ = 0 ∨ Neutral (ringTimes r).1 := by
    rcases t1 with h | h | ⟨-, -, -, -, -, h⟩
    · left; rw [hcut, h]; simp [mosaicTime]
    · exfalso
      have : ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ = runs.length := by rw [hcut, h]; simp [mosaicTime]
      omega
    · exact .inr h
  have m2 : ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ = runs.length ∨ Neutral (ringTimes r).2 := by
    rcases t2 with h | h | ⟨-, -, -, -, -, h⟩
    · exfalso
      have : ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ = 0 := by rw [hcut, h]; simp [mosaicTime]
      omega
    · left; rw [hcut, h]; simp [mosaicTime]
    · exact .inr h
  have e1 : ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).1⌋₊ = ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ := by rw [hcut]
  have e2 : ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).2⌋₊ = ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ := by rw [hcut]
  have a3 := fun h => a3 h hj z e runs b3 b7
  have a4 := fun h => a4 h hj z e runs b3 b7
  have a5 := fun h => a5 h hj z e runs b3 b7
  have a6 := fun h => a6 h hj z e runs b3 b7
  rw [e1] at a3 a6
  rw [e2] at a4 a5
  have a1 := a1 hj
  have a2 := a2 hj
  simp only [ite_true, Bool.false_eq_true, ite_false, reduceCtorEq, false_and, true_and, false_or, or_false, Option.some.injEq] at a1 a2
  change ∀ b g v, On A.x r.address (A.U i) (sd k) g v → _ = (P965.sideLen A.x r.address (A.U i) (sd k) : ℤ) + -1 → ¬ Bd A.x r.address (A.T i) v → _ at a1
  change ∀ b g v, On A.x r.address (A.U i) (sd k) g v → _ = (P965.sideLen A.x r.address (A.T i) (sd k) : ℤ) + 1 → ¬ Bd A.x r.address (A.T i) v → _ at a2
  change Neutral _ → ∀ b g v, On A.x r.address (A.U i) (sd k) g v → (g : ℤ) = (P965.sideLen A.x r.address (A.U i) (sd k) : ℤ) + 0 - _ → ¬ Bd A.x r.address (A.T i) v → _ at a3
  change Neutral _ → ∀ b g v, On A.x r.address (A.U i) (sd k) g v → (g : ℤ) = (P965.sideLen A.x r.address (A.U i) (sd k) : ℤ) + 3 - _ → ¬ Bd A.x r.address (A.T i) v → _ at a4
  change Neutral _ → ∀ b g v, On A.x r.address (A.U i) (sd k) g v → (g : ℤ) = (P965.sideLen A.x r.address (A.U i) (sd k) : ℤ) + 2 - _ → ¬ Bd A.x r.address (A.T i) v → _ at a5
  change Neutral _ → ∀ b g v, On A.x r.address (A.U i) (sd k) g v → (g : ℤ) = (P965.sideLen A.x r.address (A.U i) (sd k) : ℤ) + -1 - _ → ¬ Bd A.x r.address (A.T i) v → _ at a6
  generalize ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ = lo at *
  generalize ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ = up at *
  refine pair_of Z.normal Z.joint S hs rfl (by split_ifs <;> omega) (fun y b hy hb => ?_) (fun y b hy hb => ?_)
  · obtain ⟨h1, h2⟩ := at' hy
    simp only [decide_true, Bool.not_true]
    rcases hk with rfl | rfl
    · simp only [sd, ite_true] at *
      by_cases h0 : lo = 0
      · obtain ⟨g, h3, h4⟩ := h2 1 le_rfl (by simp [h0])
        exact (show Ty c (p.finite j ω) (p.scale j) m y false by simpa using a1 b g y h3 (by omega) h1 hb)
      · obtain ⟨g, h3, h4⟩ := h2 lo (by omega) (by simp [h0])
        exact (a3 (m1.resolve_left h0) b g y h3 (by omega) h1 hb).elim
    · simp only [sd, reduceCtorEq, one_ne_zero, ite_false] at *
      by_cases h0 : runs.length - up = 0
      · obtain ⟨g, h3, h4⟩ := h2 (up - 3) (by omega) (by simp only [h0, ite_true]; omega)
        exact (show Ty c (p.finite j ω) (p.scale j) m y false by simpa using a2 b g y h3 (by omega) h1 hb)
      · obtain ⟨g, h3, h4⟩ := h2 (up - 2) (by omega) (by simp only [h0, ite_false]; omega)
        exact (a5 (m2.resolve_left (by omega)) b g y h3 (by omega) h1 hb).elim
  · obtain ⟨h1, h2⟩ := at' hy
    simp only [decide_true]
    rcases hk with rfl | rfl
    · simp only [sd, ite_true] at *
      obtain ⟨g, h3, h4⟩ := h2 (up - 3) (by omega) (by omega)
      rcases m2 with h0 | h0
      · exact (show Ty c (p.finite j ω) (p.scale j) m y true by simpa using a2 b g y h3 (by omega) h1 hb)
      · exact (a4 h0 b g y h3 (by omega) h1 hb).elim
    · simp only [sd, reduceCtorEq, one_ne_zero, ite_false] at *
      obtain ⟨g, h3, h4⟩ := h2 (lo + 1) (by omega) (by omega)
      rcases m1 with h0 | h0
      · exact (show Ty c (p.finite j ω) (p.scale j) m y true by simpa using a1 b g y h3 (by omega) h1 hb)
      · exact (a6 h0 b g y h3 (by omega) h1 hb).elim

end CriticalFK.P1939
#print axioms CriticalFK.P1939.outer_case
