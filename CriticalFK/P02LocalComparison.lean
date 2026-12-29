import CriticalFK.P46LocalLength

/-! Local upper bounds imply bounds on lengths. No topology on the comparison
pseudodistance is required. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

theorem distance_le_curveLength_of_locally_le {U : Window}
    (d : U → U → ℝ≥0∞) (hd0 : ∀ x, d x x = 0)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z)
    (e : Distance U) (he : SupercriticalLQGUniqueness.IsExtMetric e)
    (hloc : ∀ x : U, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N, d y z ≤ e (y, z))
    (p : C(unitInterval, U)) : d (p 0) (p 1) ≤ curveLength e p := by
  let f : U → U → ℝ≥0∞ := fun x y => max (d x y) (e (x, y))
  have h0 : ∀ x, f x x = 0 := fun x => by simp [f, hd0, he.1]
  have ht : ∀ x y z, f x z ≤ f x y + f y z := by
    intro x y z
    exact max_le
      ((hdt x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((he.2.2.2 x y z).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  have hl : ∀ x : U, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N, f y z = e (y, z) := by
    intro x
    obtain ⟨N, hn, hh⟩ := hloc x
    exact ⟨N, hn, fun y hy z hz => max_eq_right (hh y hy z hz)⟩
  exact (le_max_left _ _).trans (P46.distance_le_curveLength_of_local f h0 ht e he hl p)

theorem potential_le_add_distance_of_local {U : Window}
    (e : Distance U) (he : IsLocalLengthMetric e) (φ : U → ℝ≥0∞)
    (hloc : ∀ x : U, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N,
      φ z ≤ φ y + e (y, z)) (x y : U) : φ y ≤ φ x + e (x, y) := by
  rw [← tsub_le_iff_left, ← he.length]
  refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
  have hdt (x y z : U) : φ z - φ x ≤ (φ y - φ x) + (φ z - φ y) := by
    simpa only [add_comm] using (tsub_le_tsub_add_tsub : φ z - φ x ≤
      (φ z - φ y) + (φ y - φ x))
  have hl : ∀ x : U, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N,
      φ z - φ y ≤ e (y, z) := by
    intro x
    obtain ⟨N, hn, hh⟩ := hloc x
    exact ⟨N, hn, fun y hy z hz => tsub_le_iff_left.mpr (hh y hy z hz)⟩
  simpa only [h0, h1] using distance_le_curveLength_of_locally_le
    (fun x y => φ y - φ x) (fun x => tsub_self _) hdt e he.metric hl p

end CriticalFK.P02
