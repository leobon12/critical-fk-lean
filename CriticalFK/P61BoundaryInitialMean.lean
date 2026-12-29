import CriticalFK.P61BoundaryKilledMean

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32

lemma positive_initial_mean {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ}
    (hA : Admissible z r K a) {f : C(ℝ, ℝ)} (hf : NonnegTest K f)
    (hnz : ∃ x, 0 < f x) :
    ∃ b > 0, 0 < ∫ h, mass f (truncatedDensity b a 0 a) h ∂S01.diskLaw z r := by
  letI := diskLaw_probability z r
  let P := S01.diskLaw z r
  let F : ℕ → Fld (S01.diskWindow z r) × ℝ → ℝ := fun k p =>
    f p.2 * truncatedDensity ((k:ℝ)+1) a 0 a p.1 p.2
  have hFi (k : ℕ) : Integrable (F k) (P.prod volume) :=
    truncated_spatial_integrable hA (by positivity) le_rfl hf
  have hF0 (k : ℕ) (p : Fld (S01.diskWindow z r) × ℝ) : 0 ≤ F k p :=
    mul_nonneg (hf.2 p.2) (truncated_nonneg le_rfl _ _ _)
  by_contra hn
  have he (k : ℕ) : ∫ p, F k p ∂P.prod volume = 0 := by
    apply le_antisymm
    · rw [integral_prod _ (hFi k)]
      exact le_of_not_gt (fun hp => hn ⟨(k:ℝ)+1, by positivity, hp⟩)
    · exact integral_nonneg (hF0 k)
  have hae : ∀ᵐ p ∂P.prod volume, ∀ k, F k p = 0 :=
    ae_all_iff.mpr fun k => (integral_eq_zero_iff_of_nonneg (hF0 k) (hFi k)).mp (he k)
  have hz : ∀ᵐ p : Fld (S01.diskWindow z r) × ℝ ∂P.prod volume, f p.2 = 0 := by
    filter_upwards [hae] with p hp
    by_contra hne
    have hfpos := lt_of_le_of_ne (hf.2 p.2) (Ne.symm hne)
    obtain ⟨k, hk⟩ := exists_nat_gt (circle p.1 p.2 a - criticalExponent*a)
    have hd : 0 < deficit ((k:ℝ)+1) p.1 p.2 a := by dsimp [deficit, S32.Kernel.deficit]; linarith
    have hpos : 0 < F k p := by
      dsimp only [F]
      rw [truncated_initial, max_eq_right hd.le]
      exact mul_pos hfpos (mul_pos (Real.exp_pos _) (mul_pos (by norm_num) hd))
    rw [hp k] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨h, hh⟩ := (Measure.ae_ae_of_ae_prod hz).exists
  obtain ⟨x, hx⟩ := hnz
  have hpos := integral_pos_of_integrable_nonneg_nonzero f.continuous
    (P58.Boundary.test_integrable hA.2.1 hf) hf.2 hx.ne'
  have hi : ∫ x, f x = 0 := by simpa using integral_congr_ae hh
  linarith

end CriticalFK.P61.Boundary
