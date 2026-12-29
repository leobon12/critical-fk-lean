import CriticalFK.F06GridOuter

/-! # Separation, coverage, and distinct boundaries of the rectangular grid faces -/

namespace CriticalFK.F06.Grid

open Set Function Metric Topology MoT.Top.Moore

theorem vertex_mem_outerFrontier {n : ℕ} (hn : 0 < n) (a : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Vertex n) :
    point a h v ∈ frontier (outerRect n a h) ↔ v ∈ outerVertices := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsize : a < a+h*n := by nlinarith
  have hv1 : (v.1 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ v.1.isLt
  have hv2 : (v.2 : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ v.2.isLt
  have h0 : ∀ i : Fin (n+1), 0 ≤ (i : ℝ) := fun i => Nat.cast_nonneg _
  rw [outerRect, mem_frontier_openRect hsize hsize]
  change (_ ∧ _ ∧ (_ = a ∨ _ = a+h*n ∨ _ = a ∨ _ = a+h*n)) ↔ _
  simp only [point]
  have hbounds : (a ≤ a+h*(v.1 : ℕ) ∧ a+h*(v.1 : ℕ) ≤ a+h*n) ∧
      (a ≤ a+h*(v.2 : ℕ) ∧ a+h*(v.2 : ℕ) ≤ a+h*n) := by
    constructor <;> constructor <;> nlinarith [h0 v.1,h0 v.2]
  constructor
  · rintro ⟨-, -, he | he | he | he⟩
    · left
      have : (v.1 : ℝ) = 0 := by nlinarith
      exact_mod_cast this
    · right; left
      have : (v.1 : ℝ) = n := by nlinarith
      exact_mod_cast this
    · right; right; left
      have : (v.2 : ℝ) = 0 := by nlinarith
      exact_mod_cast this
    · right; right; right
      have : (v.2 : ℝ) = n := by nlinarith
      exact_mod_cast this
  · intro hv
    refine ⟨hbounds.1,hbounds.2,?_⟩
    rcases hv with he | he | he | he
    · exact Or.inl (by simp [he])
    · exact Or.inr (Or.inl (by rw [he]))
    · exact Or.inr (Or.inr (Or.inl (by simp [he])))
    · exact Or.inr (Or.inr (Or.inr (by rw [he])))

theorem interval_index_eq (a : ℝ) {h : ℝ} (hh : 0 < h) {i j : ℕ} {x : ℝ}
    (hi : x ∈ Ioo (a+h*i) (a+h*(i+1)))
    (hj : x ∈ Ioo (a+h*j) (a+h*(j+1))) : i = j := by
  have hij : (i : ℝ) < j+1 := (mul_lt_mul_iff_right₀ hh).1 (by linarith [hi.1,hj.2])
  have hji : (j : ℝ) < i+1 := (mul_lt_mul_iff_right₀ hh).1 (by linarith [hj.1,hi.2])
  have hij' : i < j+1 := by exact_mod_cast hij
  have hji' : j < i+1 := by exact_mod_cast hji
  omega

theorem cellFace_disjoint {n : ℕ} (a : ℝ) {h : ℝ} (hh : 0 < h)
    {c d : Cell n} (hcd : c ≠ d) : Disjoint (cellFace a h c) (cellFace a h d) := by
  apply disjoint_left.2
  intro z hc hd
  exact hcd (Prod.ext (Fin.ext (interval_index_eq a hh hc.1 hd.1))
    (Fin.ext (interval_index_eq a hh hc.2 hd.2)))

theorem cellFace_subset_outer {n : ℕ} (a : ℝ) {h : ℝ} (hh : 0 < h) (c : Cell n) :
    cellFace a h c ⊆ outerRect n a h := by
  intro z hz
  have h1 : (c.1 : ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt c.1.isLt
  have h2 : (c.2 : ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt c.2.isLt
  have h01 : (0 : ℝ) ≤ c.1 := Nat.cast_nonneg _
  have h02 : (0 : ℝ) ≤ c.2 := Nat.cast_nonneg _
  change (a < z.re ∧ z.re < a+h*n) ∧ (a < z.im ∧ z.im < a+h*n)
  change (_ < z.re ∧ z.re < _) ∧ (_ < z.im ∧ z.im < _) at hz
  constructor <;> constructor <;> nlinarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2]

theorem closed_cells_cover {n : ℕ} (hn : 0 < n) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    closure (outerRect n a h) = ⋃ c : Cell n, closure (cellFace a h c) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply Subset.antisymm
  · rw [outerRect, closure_openRect (by nlinarith) (by nlinarith)]
    intro z hz
    obtain ⟨i,hi⟩ := interval_partition hn a hh hz.1
    obtain ⟨j,hj⟩ := interval_partition hn a hh hz.2
    refine mem_iUnion.2 ⟨(i,j),?_⟩
    rw [cellFace, closure_openRect (by linarith) (by linarith)]
    exact ⟨hi,hj⟩
  · exact iUnion_subset fun c => closure_mono (cellFace_subset_outer a hh c)

theorem cellFrontier_injective {n : ℕ} (a : ℝ) {h : ℝ} (hh : 0 < h) :
    Injective (fun c : Cell n => frontier (cellFace a h c)) := by
  intro c d he
  change frontier (cellFace a h c) = frontier (cellFace a h d) at he
  have hcd : (c.1.castSucc,c.2.castSucc) ∈ cellVertices d := by
    apply (vertex_mem_cellFrontier a hh d _).1
    rw [← he, vertex_mem_cellFrontier a hh]
    exact Or.inl rfl
  have hdc : (d.1.castSucc,d.2.castSucc) ∈ cellVertices c := by
    apply (vertex_mem_cellFrontier a hh c _).1
    rw [he, vertex_mem_cellFrontier a hh]
    exact Or.inl rfl
  rw [mem_cellVertices] at hcd hdc
  simp only [Fin.val_castSucc] at hcd hdc
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem cellFrontier_ne_outer {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {h : ℝ}
    (hh : 0 < h) (c : Cell n) :
    frontier (cellFace a h c) ≠ frontier (outerRect n a h) := by
  intro he
  have h0 : ((0,0) : Vertex n) ∈ cellVertices c := by
    apply (vertex_mem_cellFrontier a hh c _).1
    rw [he, vertex_mem_outerFrontier (by omega) a hh]
    exact Or.inl rfl
  have hn' : (Fin.last n,Fin.last n) ∈ cellVertices c := by
    apply (vertex_mem_cellFrontier a hh c _).1
    rw [he, vertex_mem_outerFrontier (by omega) a hh]
    exact Or.inr (Or.inl rfl)
  rw [mem_cellVertices] at h0 hn'
  simp only [Fin.val_zero, Fin.val_last] at h0 hn'
  omega

end CriticalFK.F06.Grid
