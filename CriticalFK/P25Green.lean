import CriticalFK.P25Cell
import InteractingSLE.Spec.Sec6.CircleAverageGreen
import InteractingSLE.Spec.Supplement.GW3LawJointIndep
import IGBlueprint.Lib.N80_5FinGrfHul

/-! P25: the Riemann map of a cell of an open set, read from covariances of small bumps. -/
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H greenH zeroGFFTestCov)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6
namespace CriticalFK.P25
open Disc

/-- The normalized difference of the covariances of two bumps in `ℍ` and in `W`. -/
def rcov (W : Set ℂ) (δ : ℝ) (z y : ℂ) : ℝ :=
  (zeroGFFTestCov H (bumpFun z δ) (bumpFun y δ) - zeroGFFTestCov W (bumpFun z δ) (bumpFun y δ)) /
    (δ ^ 2 * bumpMass) ^ 2

theorem bump_mass_ne {δ : ℝ} (hδ : 0 < δ) : (δ ^ 2 * bumpMass) ^ 2 ≠ 0 := by
  have := bumpMass_pos; positivity

variable {W V : Set ℂ} {z y : ℂ} {φ f : ℂ → ℂ} {δ : ℝ}

theorem integrable_green_two {U : Opens ℂ} (hUH : (U : Set ℂ) ⊆ H) {m : ℂ → ℂ}
    (hm : QuantumZipper.K3.IsConformalOnto m U H) (g g' : LQGMetric.TestOn U) (hg : ∀ x, 0 ≤ g x)
    (hg' : ∀ x, 0 ≤ g' x) :
    Integrable (fun p : ℂ × ℂ => g p.1 * g' p.2 * greenH (m p.1) (m p.2))
      ((volume : Measure ℂ).prod volume) := by
  obtain ⟨M1, R1, b1⟩ := LQGMetric.bddDens_test g.continuous g.hasCompactSupport
  obtain ⟨M2, R2, b2⟩ := LQGMetric.bddDens_test g'.continuous g'.hasCompactSupport
  have h0 : ∀ x ∉ (U : Set ℂ), g x = 0 := fun x hx => g.zero_on_compl hx
  have h0' : ∀ x ∉ (U : Set ℂ), g' x = 0 := fun x hx => g'.zero_on_compl hx
  refine (LQGMetric.integrable_greenDensProd hm g.continuous g'.continuous h0 h0'
    (LQGMetric.kerInt_ne_top hm hUH b1 b2)).congr (Eventually.of_forall fun p => ?_)
  show max (g p.1) 0 * max (g' p.2) 0 * _ = _
  rw [max_eq_left (hg _), max_eq_left (hg' _)]
  by_cases h1 : p.1 ∈ (U : Set ℂ)
  · by_cases h2 : p.2 ∈ (U : Set ℂ)
    · rw [QuantumZipper.K3.confMod_eqOn h1, QuantumZipper.K3.confMod_eqOn h2]
    · simp [h0' _ h2]
  · simp [h0 _ h1]

/-- The two-point form of the variance identity. -/
theorem cov_two_point (hVH : V ⊆ H) (hV : Cell V z φ f) {x₀ y₀ : ℂ} (hδ : 0 < δ)
    (hx : closedBall x₀ δ ⊆ V) (hy : closedBall y₀ δ ⊆ V) :
    zeroGFFTestCov H (bumpFun x₀ δ) (bumpFun y₀ δ) -
        zeroGFFTestCov V (bumpFun x₀ δ) (bumpFun y₀ δ) =
      (δ ^ 2 * bumpMass) ^ 2 * greenDiff φ x₀ y₀ := by
  set U : Opens ℂ := ⟨V, hV.isOpen⟩ with hU
  have hUH : (U : Set ℂ) ⊆ H := hVH
  have hψ : SupercriticalConformalCovariance.IsConformalBijection φ U (ball 0 1) :=
    ⟨hV.dφ, hV.mφ, hV.injφ, fun x hx => ⟨f x, hV.mf hx, hV.left x hx⟩⟩
  set b := bumpFun x₀ δ with hb
  set b' := bumpFun y₀ δ with hb'
  set M := δ ^ 2 * bumpMass with hM
  have hx₀ : x₀ ∈ (U : Set ℂ) := hx (mem_closedBall_self hδ.le)
  have hy₀ : y₀ ∈ (U : Set ℂ) := hy (mem_closedBall_self hδ.le)
  have hs : ∀ x, b x ≠ 0 → x ∈ (U : Set ℂ) := fun x h => hx (by
    rw [mem_closedBall]; by_contra hc; exact h (bumpFun_eq_zero hδ (not_le.1 hc).le))
  have hs' : ∀ x, b' x ≠ 0 → x ∈ (U : Set ℂ) := fun x h => hy (by
    rw [mem_closedBall]; by_contra hc; exact h (bumpFun_eq_zero hδ (not_le.1 hc).le))
  let bU : LQGMetric.TestOn U := bumpTest x₀ hδ hx
  let bU' : LQGMetric.TestOn U := bumpTest y₀ hδ hy
  let bH : LQGMetric.TestOn upperHalfPlaneOpens := bumpTest x₀ hδ (hx.trans hUH)
  let bH' : LQGMetric.TestOn upperHalfPlaneOpens := bumpTest y₀ hδ (hy.trans hUH)
  set m : ℂ → ℂ := QuantumZipper.CA.cayleyInv ∘ φ with hmdef
  have hmB : SupercriticalConformalCovariance.IsConformalBijection m U H :=
    isConformalBijection_comp isConformalBijection_cayleyInv hψ
  have hm : QuantumZipper.K3.IsConformalOnto m U H :=
    (isConformalBijection_iff_isConformalOnto U.isOpen).1 hmB
  have g1 : zeroGFFTestCov H b b' = _ :=
    LQGMetric.zeroGFFTestCov_eq_green (V := upperHalfPlaneOpens) subset_rfl
      isConformalOnto_id_H bH bH'
  have g2 : zeroGFFTestCov V b b' = _ :=
    LQGMetric.zeroGFFTestCov_eq_green (V := U) hUH hm bU bU'
  have i1 : Integrable (fun p : ℂ × ℂ => b p.1 * b' p.2 * greenH p.1 p.2)
      ((volume : Measure ℂ).prod volume) :=
    integrable_green_two (U := upperHalfPlaneOpens) subset_rfl isConformalOnto_id_H bH bH'
      (fun x => bumpFun_nonneg _ _ x) fun x => bumpFun_nonneg _ _ x
  have i2 : Integrable (fun p : ℂ × ℂ => b p.1 * b' p.2 * greenH (m p.1) (m p.2))
      ((volume : Measure ℂ).prod volume) :=
    integrable_green_two hUH hm bU bU' (fun x => bumpFun_nonneg _ _ x)
      fun x => bumpFun_nonneg _ _ x
  rw [g1, g2]
  show (∫ p : ℂ × ℂ, b p.1 * b' p.2 * greenH p.1 p.2 ∂((volume : Measure ℂ).prod volume)) -
    (∫ p : ℂ × ℂ, b p.1 * b' p.2 * greenH (m p.1) (m p.2) ∂((volume : Measure ℂ).prod volume)) = _
  rw [← integral_sub i1 i2]
  have hae : (fun p : ℂ × ℂ => b p.1 * b' p.2 * greenH p.1 p.2 -
      b p.1 * b' p.2 * greenH (m p.1) (m p.2)) =ᵐ[(volume : Measure ℂ).prod volume]
      fun p => b p.1 * b' p.2 * greenDiff φ p.1 p.2 := by
    filter_upwards [LQGMetric.ae_ne_diag] with p hp
    by_cases h1 : b p.1 = 0
    · simp [h1]
    by_cases h2 : b' p.2 = 0
    · simp [h2]
    rw [← mul_sub]
    congr 1
    exact greenH_sub_greenH_cayleyInv_eq_greenDiff hψ.2.injOn hψ.2.mapsTo (hs _ h1) (hs' _ h2) hp
  have hint := (i1.sub i2).congr hae
  rw [integral_congr_ae hae, integral_prod _ hint]
  have hinner : ∀ x, ∫ y, b x * b' y * greenDiff φ x y = b x * (greenDiff φ y₀ x * M) := by
    intro x
    by_cases hxb : b x = 0
    · simp [hxb]
    have hmv := integral_mul_bumpFun_of_harmonic U.isOpen
      (harmonicOnNhd_greenDiff U.isOpen hUH hψ.1 hψ.2.injOn hψ.2.mapsTo (hs x hxb)) hδ hy
    rw [← hmv, ← integral_const_mul]
    congr 1; funext y
    rw [greenDiff_comm φ x y]
    ring
  simp_rw [hinner]
  have hmv := integral_mul_bumpFun_of_harmonic U.isOpen
    (harmonicOnNhd_greenDiff U.isOpen hUH hψ.1 hψ.2.injOn hψ.2.mapsTo hy₀) hδ hx
  have e : (fun x => b x * (greenDiff φ y₀ x * M)) = fun x => M * (greenDiff φ x y₀ * b x) := by
    funext x; rw [greenDiff_comm φ y₀ x]; ring
  rw [e, integral_const_mul, hmv]
  ring

theorem bump_zero_off {x₀ : ℂ} (hδ : 0 < δ) (h : closedBall x₀ δ ⊆ V) :
    ∀ x ∉ V, bumpFun x₀ δ x = 0 := fun x hx => bumpFun_eq_zero hδ (by
  by_contra hc; exact hx (h (by rw [mem_closedBall]; exact (not_le.1 hc).le)))

theorem rcov_cell (hWH : W ⊆ H) (hV : Cell V z φ f) (hVW : V ⊆ W) (hWV : IsOpen (W \ V))
    {x₀ y₀ : ℂ} (hδ : 0 < δ) (hx : closedBall x₀ δ ⊆ V) (hy : closedBall y₀ δ ⊆ V) :
    rcov W δ x₀ y₀ = greenDiff φ x₀ y₀ := by
  have e : zeroGFFTestCov W (bumpFun x₀ δ) (bumpFun y₀ δ) =
      zeroGFFTestCov V (bumpFun x₀ δ) (bumpFun y₀ δ) :=
    IGBlueprint.Lib.N80_5FinGrf.green_clopen hV.isOpen hVW hWV (bump_zero_off hδ hx)
      (bump_zero_off hδ hy)
  rw [rcov, e, cov_two_point (hVW.trans hWH) hV hδ hx hy, mul_div_cancel_left₀ _ (bump_mass_ne hδ)]

/-- On the diagonal the difference is the logarithm of the ratio of the conformal radii. -/
theorem greenDiff_diag (hVH : V ⊆ H) (hV : Cell V z φ f) (hy : y ∈ V) :
    greenDiff φ y y = Real.log (2 * y.im) - Real.log (cr φ y) := by
  have hyim : 0 < y.im := hVH hy
  have h1 : ‖φ y‖ < 1 := by simpa using hV.mφ hy
  have h2 : 0 < 1 - ‖φ y‖ ^ 2 := by nlinarith [norm_nonneg (φ y)]
  have h3 := hV.deriv_pos hy
  have e1 : y - (starRingEnd ℂ) y = ((2 * y.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp; ring
  have e2 : (1 : ℂ) - φ y * (starRingEnd ℂ) (φ y) = ((1 - ‖φ y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [greenDiff, e1, e2, dslope_same, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * y.im),
    Real.norm_of_nonneg h2.le, cr, Real.log_div h2.ne' h3.ne']
  ring

/-- Off the diagonal it gives the modulus of the Riemann map. -/
theorem greenDiff_base (hV : Cell V z φ f) (hy : y ∈ V) (hyz : y ≠ z) :
    greenH z y - greenDiff φ z y = -Real.log ‖φ y‖ := by
  have h1 : φ y ≠ 0 := fun h => hyz (hV.injφ hy hV.mem (h.trans hV.φ_zero.symm))
  have h2 : ‖z - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hyz.symm)
  rw [greenDiff, greenH, hV.φ_zero, dslope_of_ne _ hyz.symm, slope_def_field, hV.φ_zero, zero_mul,
    sub_zero, norm_one, Real.log_one, sub_zero, zero_sub, norm_div, norm_neg,
    Real.log_div (norm_ne_zero_iff.2 h1) h2]
  ring

end CriticalFK.P25
