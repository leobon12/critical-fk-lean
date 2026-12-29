import CriticalFK.F06GridBuffers

/-! # Grid buffers exclude all vertices off the corresponding boundary -/

namespace CriticalFK.F06.Grid

open Set Function Metric Topology MoT.Top.Moore

theorem expanded_interval_index (a : ℝ) {h r : ℝ} (hh : 0 < h) (hr : r < h)
    {i j : ℕ} (hlo : a+h*i-r ≤ a+h*j) (hhi : a+h*j ≤ a+h*(i+1)+r) :
    j = i ∨ j = i+1 := by
  have hji : i ≤ j := by
    by_contra hj
    have hj' : (j : ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    nlinarith
  have hij : j ≤ i+1 := by
    by_contra hj
    have hj' : (i : ℝ)+2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
    nlinarith
  omega

theorem vertex_avoids_buffer {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : SphereLike Y) {ψ : ℂ → Y} (hψ : IsOpenEmbedding ψ)
    {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {h r : ℝ} (hh : 0 < h)
    (hr0 : 0 ≤ r) (hrh : r < h) (f : FaceIndex n) (v : Vertex n)
    (hv : ψ (point a h v) ∉ frontier (face ψ a h f)) :
    ψ (point a h v) ∉ closure (buffer ψ a h r f) := by
  rw [face_frontier hY hψ (by omega) a hh,hψ.injective.mem_set_image] at hv
  cases f with
  | none =>
    rw [closure_buffer_none hY hψ hn a hh hrh]
    apply not_not.mpr
    apply mem_image_of_mem
    have hv' : v ∉ outerVertices := by
      simpa only [faceBoundary,vertex_mem_outerFrontier (n := n) (by omega) a hh] using hv
    have hv1 : 1 ≤ (v.1 : ℕ) ∧ (v.1 : ℕ)+1 ≤ n := by
      have := v.1.isLt
      simp only [outerVertices,mem_ofPred_eq,not_or] at hv'
      omega
    have hv2 : 1 ≤ (v.2 : ℕ) ∧ (v.2 : ℕ)+1 ≤ n := by
      have := v.2.isLt
      simp only [outerVertices,mem_ofPred_eq,not_or] at hv'
      omega
    have h1 : (1 : ℝ) ≤ v.1 ∧ (v.1 : ℝ)+1 ≤ n := by exact_mod_cast hv1
    have h2 : (1 : ℝ) ≤ v.2 ∧ (v.2 : ℝ)+1 ≤ n := by exact_mod_cast hv2
    change (a+r < a+h*(v.1 : ℕ) ∧ a+h*(v.1 : ℕ) < a+h*n-r) ∧
      (a+r < a+h*(v.2 : ℕ) ∧ a+h*(v.2 : ℕ) < a+h*n-r)
    constructor <;> constructor <;> nlinarith [h1.1,h1.2,h2.1,h2.2]
  | some c =>
    rw [closure_buffer_some hψ a hh hr0,hψ.injective.mem_set_image]
    intro hz
    apply hv
    apply (vertex_mem_cellFrontier a hh c v).2
    rw [mem_cellVertices]
    exact ⟨expanded_interval_index a hh hrh hz.1.1 hz.1.2,
      expanded_interval_index a hh hrh hz.2.1 hz.2.2⟩

end CriticalFK.F06.Grid
