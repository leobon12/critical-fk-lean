import CriticalFK.F06GridCells

/-! # The outer rectangle is the union of the grid's outer boundary edges -/

namespace CriticalFK.F06.Grid

open Set Metric Topology MoT.Top.Moore

theorem interval_partition {n : ℕ} (hn : 0 < n) (a : ℝ) {h : ℝ} (_hh : 0 < h)
    {x : ℝ} (hx : x ∈ Icc a (a+h*n)) :
    ∃ i : Fin n, a+h*(i : ℕ) ≤ x ∧ x ≤ a+h*((i : ℕ)+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      exact ⟨0,by simpa using hx.1,by simpa using hx.2⟩
    by_cases hx' : x ≤ a+h*n
    · obtain ⟨i,hlo,hhi⟩ := ih (Nat.pos_of_ne_zero hn0) ⟨hx.1,hx'⟩
      exact ⟨i.castSucc,hlo,hhi⟩
    · exact ⟨Fin.last n,(not_le.1 hx').le,by simpa using hx.2⟩

theorem interval_piece_bounds {n : ℕ} (a : ℝ) {h : ℝ} (hh : 0 < h)
    (i : Fin n) {x : ℝ} (hx : a+h*(i : ℕ) ≤ x ∧ x ≤ a+h*((i : ℕ)+1)) :
    x ∈ Icc a (a+h*n) := by
  have h0 : 0 ≤ h*(i : ℕ) := mul_nonneg hh.le (Nat.cast_nonneg _)
  have hi : (i : ℝ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  have hmul := mul_le_mul_of_nonneg_left hi hh.le
  constructor <;> linarith [hx.1,hx.2]

def outerRect (n : ℕ) (a h : ℝ) : Set ℂ := openRect a (a+h*n) a (a+h*n)

theorem outerRect_face {n : ℕ} (hn : 0 < n) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    IsFace (outerRect n a h) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply isFace_openRect <;> nlinarith

theorem outerRect_frontier {n : ℕ} (hn : 0 < n) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    frontier (outerRect n a h) = ⋃ e ∈ outerEdges, edgeSet (n := n) a h e := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsize : a < a+h*n := by nlinarith
  ext z
  rw [outerRect, mem_frontier_openRect hsize hsize]
  constructor
  · rintro ⟨hx,hy,hbd⟩
    obtain ⟨i,hi⟩ := interval_partition hn a hh hx
    obtain ⟨j,hj⟩ := interval_partition hn a hh hy
    rcases hbd with hbd | hbd | hbd | hbd
    · refine mem_iUnion₂.2 ⟨.inr (0,j),Or.inl rfl,?_⟩
      rw [mem_vertical a hh]
      exact ⟨by simpa using hbd,hj⟩
    · refine mem_iUnion₂.2 ⟨.inr (Fin.last n,j),Or.inr rfl,?_⟩
      exact (mem_vertical a hh _ _ z).2 ⟨hbd,hj⟩
    · refine mem_iUnion₂.2 ⟨.inl (i,0),Or.inl rfl,?_⟩
      rw [mem_horizontal a hh]
      exact ⟨by simpa using hbd,hi⟩
    · refine mem_iUnion₂.2 ⟨.inl (i,Fin.last n),Or.inr rfl,?_⟩
      exact (mem_horizontal a hh _ _ z).2 ⟨hbd,hi⟩
  · intro hz
    obtain ⟨e,he,hze⟩ := mem_iUnion₂.1 hz
    rcases e with ⟨i,j⟩ | ⟨i,j⟩
    · obtain ⟨hy,hx⟩ := (mem_horizontal a hh i j z).1 hze
      have hx' := interval_piece_bounds a hh i hx
      change (j : ℕ) = 0 ∨ (j : ℕ) = n at he
      rcases he with he | he
      · have hy' : z.im = a := by simpa [he] using hy
        exact ⟨hx',by rw [hy']; exact ⟨le_rfl,hsize.le⟩,Or.inr (Or.inr (Or.inl hy'))⟩
      · have hy' : z.im = a+h*n := by simpa [he] using hy
        exact ⟨hx',by rw [hy']; exact ⟨hsize.le,le_rfl⟩,Or.inr (Or.inr (Or.inr hy'))⟩
    · obtain ⟨hx,hy⟩ := (mem_vertical a hh i j z).1 hze
      have hy' := interval_piece_bounds a hh j hy
      change (i : ℕ) = 0 ∨ (i : ℕ) = n at he
      rcases he with he | he
      · have hx' : z.re = a := by simpa [he] using hx
        exact ⟨by rw [hx']; exact ⟨le_rfl,hsize.le⟩,hy',Or.inl hx'⟩
      · have hx' : z.re = a+h*n := by simpa [he] using hx
        exact ⟨by rw [hx']; exact ⟨hsize.le,le_rfl⟩,hy',Or.inr (Or.inl hx')⟩

end CriticalFK.F06.Grid
