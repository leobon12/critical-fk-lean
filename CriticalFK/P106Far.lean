import QuantumZipper.Proofs.Zipper.SWCoreB7dFinal
import QuantumZipper.Proofs.Zipper.UnifACFlowDetBasic
import QuantumZipper.Proofs.Thm18.R18RTMaskNeg

/-! P106: the inverse Loewner map extends holomorphically to a neighbourhood of
infinity and moves its points by a bounded amount. The extension is the reverse
flow started at arbitrary complex points of large modulus. -/
noncomputable section
open Set Filter Topology Metric
open scoped ComplexConjugate
namespace CriticalFK.P106
open QuantumZipper QuantumZipper.RevMapExtension QuantumZipper.RealLine

variable {W : ℝ → ℝ}

theorem far_upper (hW : Continuous W) {T M : ℝ} (hM : ∀ r ∈ Icc (0 : ℝ) T, |W r| ≤ M) {z : ℂ}
    (hz : 0 < z.im) (hT : 0 ≤ T) (hzn : 4 * M + 6 * Real.sqrt T + 1 ≤ ‖z‖) :
    ∃ u, IsCRevSol W z T u ∧ ∀ s ∈ Icc (0 : ℝ) T, 1 ≤ ‖u s‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  obtain ⟨u, hu⟩ := exists_isReverseSol W hW z hz T hT
  have hc := isCRevSol_of_isReverseSol hu
  refine ⟨u, hc, fun s hs => ?_⟩
  have hsq : Real.sqrt s ≤ Real.sqrt T := Real.sqrt_le_sqrt hs.2
  have key : ‖u s - z‖ ≤ 4 * M + 6 * Real.sqrt T := by
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0, isCRevSol_zero hc hT, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_eq_abs]
      have := hM 0 ⟨le_rfl, hT⟩
      have := Real.sqrt_nonneg T
      linarith
    · have h1 := CaraR.norm_revMap_sub_self_le hW h0 (fun r hr => hM r ⟨hr.1, hr.2.trans hs.2⟩) hz
      rw [revMap_eq W hW z hs.1 hs.2 hu] at h1
      linarith
  have := norm_sub_norm_le z (z - u s)
  rw [sub_sub_cancel, norm_sub_rev] at this
  linarith

/-- Every point of large modulus has a reverse solution which stays outside the unit disk. -/
theorem far_solution (hW : Continuous W) {T : ℝ} (hT : 0 ≤ T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℂ, ρ < ‖z‖ →
      ∃ u, IsCRevSol W z T u ∧ ∀ s ∈ Icc (0 : ℝ) T, 1 ≤ ‖u s‖ := by
  obtain ⟨M, hM⟩ := CaraR.exists_abs_le hW T
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have hq := Real.sqrt_nonneg T
  refine ⟨4 * M + 6 * Real.sqrt T + 2 * T + 1, by positivity, fun z hz => ?_⟩
  rcases lt_trichotomy z.im 0 with h | h | h
  · obtain ⟨u, hu, hb⟩ := far_upper hW hM (z := conj z) (by simpa using h) hT
      (by rw [Complex.norm_conj]; linarith)
    have := isCRevSol_conj hu
    rw [Complex.conj_conj] at this
    exact ⟨_, this, fun s hs => by simpa using hb s hs⟩
  · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [h])
    have hn : ‖z‖ = |z.re| := by rw [hzr, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    rcases le_or_gt 0 z.re with h0 | h0
    · rw [abs_of_nonneg h0] at hn
      obtain ⟨u, hu, hb⟩ := CaraR.isRealRevSol_of_large hW hT hM (x := z.re) (by linarith)
      rw [hzr]
      refine ⟨_, isCRevSol_ofReal hu, fun s hs => ?_⟩
      have := hb s hs
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_trans (by linarith [hs.2]) (le_abs_self _)
    · rw [abs_of_neg h0] at hn
      obtain ⟨u, hu, hb⟩ := CaraR.isRealRevSol_of_large hW.neg hT (M := M) (x := -z.re)
        (fun r hr => by simpa using hM r hr) (by linarith)
      have hu' := CaraR.isRealRevSol_neg hu
      rw [neg_neg, neg_neg] at hu'
      rw [hzr]
      refine ⟨_, isCRevSol_ofReal hu', fun s hs => ?_⟩
      have := hb s hs
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
      exact le_trans (by linarith [hs.2]) (le_abs_self _)
  · exact far_upper hW hM h hT (by linarith)

/-- **The extension at infinity** of the centred inverse Loewner map. -/
theorem far_extension (hW : Continuous W) (hW0 : W 0 = 0) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (Ψ : ℂ → ℂ) (ρ C : ℝ), 0 < ρ ∧ DifferentiableOn ℂ Ψ {z | ρ < ‖z‖} ∧
      EqOn Ψ (fwdMapInv W T) H ∧ ∀ z, ρ < ‖z‖ → ‖Ψ z - z‖ ≤ C := by
  have hV := B2.continuous_vrev hW T
  obtain ⟨ρ, hρ, hsol⟩ := far_solution hV hT
  obtain ⟨M, hM⟩ := CaraR.exists_abs_le hV T
  refine ⟨revMapExt (B2.vrev W T) T, ρ + 1, M + 2 * T, by linarith, fun z hz => ?_,
    (SWCore.fwdMapInv_eq_revMapExt hW hW0 hT).symm, fun z hz => ?_⟩
  · have hz' : ρ + 1 < ‖z‖ := hz
    obtain ⟨u, hu, -⟩ := hsol z (by linarith)
    refine (hasDerivAt_revMapExt hT one_pos one_pos (fun w hw => hsol w ?_)
      hu).differentiableAt.differentiableWithinAt
    have h1 := norm_sub_norm_le z (z - w)
    rw [sub_sub_cancel, norm_sub_rev] at h1
    have h2 := mem_ball_iff_norm.1 hw
    linarith
  · obtain ⟨u, hu, hb⟩ := hsol z (by linarith)
    have hTT : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
    rw [revMapExt_eq hu hT, (hu.2 T hTT).2, show ∀ a b : ℂ, z - a - b - z = -(a + b) by
      intro a b; ring, norm_neg]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hM T hTT
    · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
        (C := 2) (f := fun s => (2 : ℂ) / u s) fun s hs => by
          rw [uIoc_of_le hT] at hs
          rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
          exact div_le_self (by norm_num) (hb s ⟨hs.1.le, hs.2⟩)
      rwa [sub_zero, abs_of_nonneg hT] at this

end CriticalFK.P106
