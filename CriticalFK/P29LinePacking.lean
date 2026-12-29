import CriticalFK.P29StripDensity
import Mathlib.Topology.MetricSpace.CoveringNumbers

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Finite maximal separated covers of a compact subset of a line. -/
theorem exists_separated_line_cover {E : Set ℝ} (hE : IsCompact E)
    {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset ℝ, (↑s : Set ℝ) ⊆ E ∧
      ((↑s : Set ℝ).Pairwise fun x y => r < dist x y) ∧
      ∀ x ∈ E, ∃ y ∈ s, dist x y ≤ r := by
  classical
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  have hε : 0 < ε := hr
  obtain ⟨C, _, hCfin, hCcov⟩ := exists_finite_isCover_of_isCompact
    (ε := ε / 2) (div_ne_zero hε.ne' (by norm_num)) hE
  have hp : packingNumber ε E ≠ ⊤ := by
    have hh := (packingNumber_two_mul_le_externalCoveringNumber (ε / 2) E).trans
      hCcov.externalCoveringNumber_le_encard
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0)] at hh
    exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hCfin) hh
  let S := maximalSeparatedSet ε E
  have hSfin : S.Finite := Set.encard_ne_top_iff.mp
    ((encard_maximalSeparatedSet hp).trans_ne hp)
  refine ⟨hSfin.toFinset, ?_, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using
      (maximalSeparatedSet_subset (ε := ε) (A := E))
  · intro x hx y hy hxy
    have hh := isSeparated_maximalSeparatedSet (ε := ε) (A := E)
      (hSfin.mem_toFinset.mp hx) (hSfin.mem_toFinset.mp hy) hxy
    change (ε : ℝ≥0∞) < edist x y at hh
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hxy)] at hh
    exact hh
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := isCover_maximalSeparatedSet hp hx
    refine ⟨y, hSfin.mem_toFinset.mpr hy, ?_⟩
    change edist x y ≤ (ε : ℝ≥0∞) at hxy
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hxy
    exact (ENNReal.ofReal_le_ofReal_iff hr.le).mp hxy

theorem disjoint_half_balls_of_separated {s : Finset ℝ} {r : ℝ}
    (hsep : (↑s : Set ℝ).Pairwise fun x y => r < dist x y) :
    PairwiseDisjoint (↑s : Set ℝ) (fun x => ball x (r / 2)) := by
  intro x hx y hy hxy
  apply Set.disjoint_left.mpr
  intro z hz₁ hz₂
  have ht := dist_triangle x z y
  have h₁ := mem_ball.mp hz₁
  have h₂ := mem_ball.mp hz₂
  rw [dist_comm z x] at h₁
  have hh := hsep hx hy hxy
  linarith

/-- Counting separated centers by disjoint half-radius intervals. -/
theorem card_mul_le_volume_of_separated {s : Finset ℝ} {r : ℝ} (hr : 0 < r)
    (hsep : (↑s : Set ℝ).Pairwise fun x y => r < dist x y)
    {U : Set ℝ} (hUfin : volume U ≠ ⊤)
    (hsub : ∀ x ∈ s, ball x (r / 2) ⊆ U) :
    (s.card : ℝ) * r ≤ (volume U).toReal := by
  have hs : (⋃ x ∈ s, ball x (r / 2)) ⊆ U := by
    simpa only [iUnion_subset_iff] using hsub
  have hm := measureReal_mono (μ := (volume : Measure ℝ)) hs hUfin
  rw [measureReal_biUnion_finset (disjoint_half_balls_of_separated hsep)
    (fun _ _ => measurableSet_ball)] at hm
  simpa only [measureReal_def, Real.volume_ball, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.toReal_ofReal hr.le, Finset.sum_const, nsmul_eq_mul] using hm

/-- The fourfold enlarged disks about separated points on one horizontal
line have multiplicity at most ten. This one-dimensional count is enough. -/
theorem card_nearby_separated_le_ten {s : Finset ℝ} {r : ℝ} (hr : 0 < r)
    (hsep : (↑s : Set ℝ).Pairwise fun x y => r < dist x y) (a : ℝ) :
    (s.filter (fun x => dist x a ≤ 4 * r)).card ≤ 10 := by
  classical
  let t := s.filter (fun x => dist x a ≤ 4 * r)
  have htsep : (↑t : Set ℝ).Pairwise fun x y => r < dist x y :=
    hsep.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
  have hsub : ∀ x ∈ t, ball x (r / 2) ⊆ ball a (5 * r) := by
    intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := mem_ball.mp hy
    have ht := dist_triangle y x a
    exact mem_ball.mpr (by linarith)
  have hh := card_mul_le_volume_of_separated hr htsep
    (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top) hsub
  rw [Real.volume_ball, ENNReal.toReal_ofReal (by positivity)] at hh
  have hc : (t.card : ℝ) ≤ 10 := by nlinarith
  exact_mod_cast hc

end CriticalFK.P29
