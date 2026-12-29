import CriticalFK.P29Overlap
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

/-- Finite maximal separated covers of a compact subset of the plane. -/
theorem exists_separated_plane_cover {E : Set ℂ} (hE : IsCompact E)
    {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset ℂ, (↑s : Set ℂ) ⊆ E ∧
      ((↑s : Set ℂ).Pairwise fun x y => r < dist x y) ∧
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

theorem disjoint_plane_half_balls_of_separated {s : Finset ℂ} {r : ℝ}
    (hsep : (↑s : Set ℂ).Pairwise fun x y => r < dist x y) :
    PairwiseDisjoint (↑s : Set ℂ) (fun x => ball x (r / 2)) := by
  intro x hx y hy hxy
  apply Set.disjoint_left.mpr
  intro z hz₁ hz₂
  have ht := dist_triangle x z y
  have h₁ := mem_ball.mp hz₁
  have h₂ := mem_ball.mp hz₂
  rw [dist_comm z x] at h₁
  have hh := hsep hx hy hxy
  linarith

/-- A disk of radius `5*r` contains at most one hundred disjoint disks
of radius `r/2`. -/
theorem card_nearby_plane_separated_le_hundred {s : Finset ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : (↑s : Set ℂ).Pairwise fun x y => r < dist x y) (a : ℂ) :
    (s.filter (fun x => dist x a ≤ 4 * r)).card ≤ 100 := by
  let t := s.filter (fun x => dist x a ≤ 4 * r)
  have htsep : (↑t : Set ℂ).Pairwise fun x y => r < dist x y :=
    hsep.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
  have hsub : (⋃ x ∈ t, ball x (r / 2)) ⊆ ball a (5 * r) := by
    simp only [iUnion_subset_iff]
    intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := mem_ball.mp hy
    have ht := dist_triangle y x a
    exact mem_ball.mpr (by linarith)
  have hm := measureReal_mono (μ := (volume : Measure ℂ)) hsub
    (measure_ne_top_of_subset ball_subset_closedBall
      (isCompact_closedBall a (5 * r)).measure_ne_top)
  rw [measureReal_biUnion_finset (disjoint_plane_half_balls_of_separated htsep)
    (fun _ _ => measurableSet_ball)] at hm
  simp only [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ r / 2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 5 * r), ENNReal.coe_toReal,
    NNReal.coe_real_pi, Finset.sum_const, nsmul_eq_mul] at hm
  have hfactor : 0 < r ^ 2 * Real.pi := mul_pos (sq_pos_of_pos hr) Real.pi_pos
  have hh : (t.card : ℝ) * (r ^ 2 * Real.pi) ≤ 100 * (r ^ 2 * Real.pi) := by
    nlinarith
  have hc : (t.card : ℝ) ≤ 100 := (mul_le_mul_iff_left₀ hfactor).mp hh
  exact_mod_cast hc

/-- Arbitrary measures inherit the geometric overlap bound. -/
theorem sum_plane_disk_measure_le (μ : Measure ℂ) {s : Finset ℂ} {r : ℝ}
    (hr : 0 < r) (hsep : (↑s : Set ℂ).Pairwise fun x y => r < dist x y)
    {U : Set ℂ} (hU : MeasurableSet U)
    (hsub : ∀ x ∈ s, closedBall x (4 * r) ⊆ U) :
    ∑ x ∈ s, μ (closedBall x (4 * r)) ≤ 100 * μ U := by
  apply sum_measure_le_mul_of_multiplicity μ s (fun x => closedBall x (4 * r)) 100 hU
    (fun _ _ => measurableSet_closedBall) hsub
  intro z
  simpa only [mem_closedBall, dist_comm] using
    card_nearby_plane_separated_le_hundred hr hsep z

end CriticalFK.P29
