import CriticalFK.P2110Stage
import CriticalFK.P1995Defs
import CriticalFK.P1867Part
import CriticalFK.P1117Runs
import CriticalFK.P1587Glue

/-! P2110, part 11: the cell of a slice of a ring at one stage reads its two ends only by the numbers of outer bases before them (`cell_ring`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2110
open I01 P1995

/-- The requests which cut a slice out of a ring. -/
def Ringy (mk : MosaicTime → MosaicTime → MosaicRequest) : Prop := mk = .central ∨ ∃ A ε, mk = .chunk A ε

/-- Bases have numbers below O. -/
def Below' {n : ℕ+} {M : ST1.Decorated n} (R : RingPanel M) (O : ℕ) : Prop := ∀ i, R.baseIndex i < O

theorem empty_below {n : ℕ+} (M : ST1.Decorated n) (O : ℕ) : Below' (emptyPanel M) O := fun i => i.elim0

theorem face_base {X : PalmSample} (z e) {s runs} (he : e.step = .face s runs) : Below' (facePanel X.2.1 z e) runs.length := by
  unfold facePanel
  rw [he]
  dsimp only
  split
  · intro i
    have hi : i.val < (runWord s runs).length := i.isLt
    have hc := P1117.take_count s runs (i.val+1)
    have hw := (P503.runWord_counts s runs).1
    have hpos : 0 < runs.length := by
      rcases Nat.eq_zero_or_pos runs.length with h0 | h0
      · have h1 := List.length_eq_zero_iff.1 h0
        have h2 : runs.sum = 0 := by rw [h1]; rfl
        omega
      · exact h0
    change (if s = .left then ((runWord s runs).take (i.val+1)).count true - 1 else runs.length-1-(((runWord s runs).take (i.val+1)).count true - 1)) < runs.length
    split_ifs <;> omega
  · exact empty_below _ _

theorem ofFn_count {n : ℕ} (f : Fin n → Bool) : (List.ofFn f).count true = (Finset.univ.filter fun i => f i = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, add_comm]
    congr 1
    cases f 0 <;> rfl

theorem word_count {k l : ℕ} (w : S03.RingWord k l) (i : ℕ) : ((List.ofFn w.1).take i).count true ≤ k := by
  refine ((List.take_sublist _ _).count_le true).trans (le_of_eq ?_)
  exact (ofFn_count _).trans w.2

theorem dite_below {n : ℕ+} {M : ST1.Decorated n} {O : ℕ} {p : Prop} (f : p → RingPanel M) (g : ¬p → RingPanel M) (hf : ∀ h, Below' (f h) O) (hg : ∀ h, Below' (g h) O) : Below' (dite p f g) O := by
  split
  · exact hf _
  · exact hg _

theorem central_base {X : PalmSample} (h : 0 < palmBlue X) : Below' (centralPanel X) (palmBlue X) := by
  unfold centralPanel
  dsimp only
  split
  · exact empty_below _ _
  · rename_i q _
    refine dite_below (M := ST1.representative X.2.1.1.1) _ _ (fun _ i => ?_) fun _ => empty_below _ _
    have := word_count q.1 (i.val+1)
    change ((List.ofFn q.1.val).take (i.val+1)).count true - 1 < palmBlue X
    omega

/-- **The cell of a slice.** -/
theorem cell_ring {mk} (hmk : Ringy mk) (X : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) : ∃ (R : RingPanel (ST1.representative X.2.1.1.1)) (N : ℕ), (0 < palmBlue X → Below' R N) ∧
    ∀ q t t', (readMosaicPiece X P q m i (mk t t')).cell = R.slice ⌊(N : ℝ) * mosaicTime m t⌋₊ ⌊(N : ℝ) * mosaicTime m t'⌋₊ := by
  rcases hmk with rfl | ⟨A,ε,rfl⟩
  · refine ⟨centralPanel X,palmBlue X,?_,fun q t t' => rfl⟩
    exact fun h => central_base h
  · cases hj : mosaicJump X A P ε true (m.2[i]?.getD 0) with
    | none =>
      refine ⟨emptyPanel _,0,fun _ => empty_below _ _,fun q t t' => ?_⟩
      simp [MosaicPiece.cell, readMosaicPiece, MosaicPiece.panel, MosaicRequest.address, hj]
    | some je =>
      obtain ⟨j,e⟩ := je
      cases hz : mosaicState X A j with
      | none =>
        refine ⟨emptyPanel _,(runsOf e.step).length,fun _ => empty_below _ _,fun q t t' => ?_⟩
        simp [MosaicPiece.cell, readMosaicPiece, MosaicPiece.panel, MosaicRequest.address, hj, hz, emptyPanel_slice]
      | some z =>
        refine ⟨facePanel X.2.1 z e,(runsOf e.step).length,fun _ => ?_,fun q t t' => ?_⟩
        · cases hs : e.step with
          | bridge s k =>
            unfold facePanel; rw [hs]; exact empty_below _ _
          | face s runs => exact face_base z e hs
        · simp only [MosaicPiece.cell, readMosaicPiece, MosaicPiece.panel, MosaicRequest.address, hj, hz, List.head?_cons]
          cases hs : e.step <;> rfl

section
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {m : MosaicMarks}

theorem piece_limit {h i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) :
    pieceAt y h (ω,m) i = spatialUpperLimit fun j => gaugePlacement .marks y ω j '' (readMosaicPiece (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) m i r).cell := by
  unfold pieceAt; simp only [P1159.piece_at hr, Option.map_some, Option.getD_some]

/-- A slice with ends in the wrong order, or behind the end of the ring, is empty. -/
theorem piece_empty {mk} (hmk : Ringy mk) (hb : ∀ᶠ j in atTop, 0 < palmBlue (y.primary.finite j ω)) {h i : ℕ} {t t' : MosaicTime} (hr : (mosaicRequests h)[i]? = some (mk t t'))
    (ht : mosaicTime m t' ≤ mosaicTime m t ∨ 1 ≤ mosaicTime m t) : pieceAt y h (ω,m) i = ∅ := by
  rw [piece_limit hr, P1587.upper_congr (B := fun _ => ∅) ?_, P1587.upper_empty]
  filter_upwards [hb] with j hj
  obtain ⟨R,N,h1,h2⟩ := cell_ring hmk (y.primary.finite j ω) (y.primary.scale j) m i
  rw [h2, P1867.slice_none, image_empty]
  intro k a1 a2
  rcases ht with ht | ht
  · exact absurd (a1.trans_lt a2) (not_lt.2 (Nat.floor_le_floor (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))))
  · have := Nat.floor_le_floor (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) N))
    rw [mul_one, Nat.floor_natCast] at this
    exact absurd (h1 hj k) (not_lt.2 (this.trans a1))

/-- A slice which goes on behind the end of the ring may stop at the end. -/
theorem piece_stop {mk} (hmk : Ringy mk) (hb : ∀ᶠ j in atTop, 0 < palmBlue (y.primary.finite j ω)) {h h₁ i : ℕ} {t t' : MosaicTime} (hr : (mosaicRequests h)[i]? = some (mk t t'))
    (hr₁ : (mosaicRequests h₁)[i]? = some (mk t .stop)) (ht : 1 ≤ mosaicTime m t') : pieceAt y h (ω,m) i = pieceAt y h₁ (ω,m) i := by
  rw [piece_limit hr, piece_limit hr₁]
  refine P1587.upper_congr ?_
  filter_upwards [hb] with j hj
  obtain ⟨R,N,h1,h2⟩ := cell_ring hmk (y.primary.finite j ω) (y.primary.scale j) m i
  rw [h2, h2]
  have e : ⌊(N : ℝ) * mosaicTime m .stop⌋₊ = N := by show ⌊(N : ℝ) * 1⌋₊ = N; rw [mul_one, Nat.floor_natCast]
  have h3 := Nat.floor_le_floor (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) N))
  rw [mul_one, Nat.floor_natCast] at h3
  rw [e]
  have : ∀ lo, R.sliceFlags lo ⌊(N : ℝ) * mosaicTime m t'⌋₊ = R.sliceFlags lo N := fun lo => by
    ext f
    exact exists_congr fun k => and_congr_right fun _ => and_congr_left fun _ => iff_of_true ((h1 hj k).trans_le h3) (h1 hj k)
  unfold RingPanel.slice
  rw [this]
end
end CriticalFK.P2110
