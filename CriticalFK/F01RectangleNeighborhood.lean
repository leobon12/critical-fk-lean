import CriticalFK.F01Rectangles

/-! A compact rectangle contained in an open set can be enlarged on all sides. -/
noncomputable section
open Set Metric Topology

namespace CriticalFK.F01

theorem clamp_interval_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    max a (min x b) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

theorem clamp_interval_error {a b x ε : ℝ} (hab : a ≤ b) (hε : 0 ≤ ε)
    (hlo : a - ε ≤ x) (hhi : x ≤ b + ε) : |x - max a (min x b)| ≤ ε := by
  by_cases hxa : x < a
  · rw [max_eq_left ((min_le_left x b).trans hxa.le), abs_of_nonpos (sub_nonpos.mpr hxa.le)]
    linarith
  · have hax : a ≤ x := le_of_not_gt hxa
    by_cases hbx : b < x
    · rw [min_eq_right hbx.le, max_eq_right hab, abs_of_nonneg (sub_nonneg.mpr hbx.le)]
      linarith
    · rw [min_eq_left (le_of_not_gt hbx), max_eq_right hax, sub_self, abs_zero]
      exact hε

theorem closedRect_enlargement_thickening {a b c d ε δ : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hε : 0 ≤ ε) (hεδ : 2 * ε < δ) :
    closedRect (a - ε) (b + ε) (c - ε) (d + ε) ⊆ thickening δ (closedRect a b c d) := by
  intro z hz
  let w : ℂ := ⟨max a (min z.re b), max c (min z.im d)⟩
  have hw : w ∈ closedRect a b c d :=
    ⟨(clamp_interval_mem hab z.re).1, (clamp_interval_mem hab z.re).2,
      (clamp_interval_mem hcd z.im).1, (clamp_interval_mem hcd z.im).2⟩
  apply mem_thickening_iff.mpr
  refine ⟨w, hw, ?_⟩
  rw [dist_eq_norm]
  have hr := clamp_interval_error hab hε hz.1 hz.2.1
  have hi := clamp_interval_error hcd hε hz.2.2.1 hz.2.2.2
  have hn := Complex.norm_le_abs_re_add_abs_im (z - w)
  change ‖z - w‖ ≤ |z.re - max a (min z.re b)| + |z.im - max c (min z.im d)| at hn
  linarith

theorem closedRect_enlarge_subset {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {U : Set ℂ} (hU : IsOpen U) (hsub : closedRect a b c d ⊆ U) :
    ∃ ε > 0, closedRect (a - ε) (b + ε) (c - ε) (d + ε) ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ := (closedRect_compact a b c d).exists_thickening_subset_open hU hsub
  refine ⟨δ / 3, by positivity, ?_⟩
  exact (closedRect_enlargement_thickening hab hcd (by positivity) (by linarith)).trans hδU

end CriticalFK.F01
