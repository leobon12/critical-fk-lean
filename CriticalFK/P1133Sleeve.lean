import CriticalFK.P205Side
import CriticalFK.P205Polar

/-! P1133: a transported sleeve whose angular support stays in a small arc
is, from some index on, a test supported in the intersection `U ⊓ E`, and
its integrals are sleeve integrals in the disk. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric IGBlueprint CriticalFK.S10
open scoped ContDiff Classical
namespace CriticalFK.P1133
open P205

/-- The closed polar rectangle which carries a sleeve density. -/
def patch (n : ℕ) (ψ : ℝ → ℝ) (θ : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => cis θ * ((p.1 : ℂ) * cis p.2)) ''
    (Icc (1 - 2 * sleeveWidth n) (1 - sleeveWidth n) ×ˢ tsupport ψ)

theorem patch_compact (n : ℕ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) (θ : ℝ) :
    IsCompact (patch n ψ θ) := by
  refine (isCompact_Icc.prod hψ.2.1).image ?_
  exact continuous_const.mul ((Complex.continuous_ofReal.comp continuous_fst).mul
    (cis_continuous.comp continuous_snd))

theorem density_patch (n : ℕ) (ψ : ℝ → ℝ) (θ : ℝ) {w : ℂ} (hw : w ∉ patch n ψ θ) :
    sleeveDensity n ψ (cis (-θ) * w) = 0 := by
  by_contra h
  set y := cis (-θ) * w with hy
  have h1 : y ∈ sleeve n := by_contra fun h' => h (density_off h')
  have h2 : y.arg ∈ tsupport ψ := by
    refine subset_tsupport _ fun h' => h ?_
    unfold sleeveDensity
    rw [h', mul_zero, zero_div]
  refine hw ⟨(‖y‖, y.arg), ⟨⟨h1.1, h1.2⟩, h2⟩, ?_⟩
  show cis θ * ((‖y‖ : ℂ) * cis y.arg) = w
  rw [show (‖y‖ : ℂ) * cis y.arg = y from Complex.norm_mul_exp_arg_mul_I y, hy]
  simpa using cis_neg_mul (-θ) w

/-- Local form of `P205.transported`, for a field on a window `U`. -/
theorem transported_local {f : SphereMap} {U E : Window} (hf : Extended f disc (onSphere E))
    {θ R r' : ℝ} (hrR : r' < R)
    (hU : ∀ w : ℂ, ‖w‖ < 1 → ‖w - cis θ‖ < R → f (pt w) ∈ onSphere U)
    {ψ : ℝ → ℝ} (hψ : AngularTest ψ) (hs : ∀ t ∈ tsupport ψ, ‖cis t - 1‖ ≤ r') :
    ∀ᶠ n in atTop, tsupport (transportedSleeve U f θ n ψ) ⊆ points (U ⊓ E) ∧
      ∀ u : ℂ → ℝ, ∫ z, u z * transportedSleeve U f θ n ψ z =
        ∫ w, sleeveDensity n ψ w * u (localCoord f (cis θ * w)) := by
  filter_upwards [width_eventually (show 1 - (R - r') < 1 by linarith)] with n hn
  have hfl : ∀ {X : Window} {z : ℂ}, pt z ∈ onSphere X ↔ z ∈ points X := fun {X z} =>
    OnePoint.coe_injective.mem_set_image
  have hsub : points (U ⊓ E) ⊆ flat (onSphere E) := fun z hz => hfl.2 hz.2
  have hd : DifferentiableOn ℂ (coord f) (points (U ⊓ E)) := (coord_diff hf).mono hsub
  have hi : InjOn (coord f) (points (U ⊓ E)) := (coord_inj hf).mono hsub
  set χ : ℂ → ℝ := fun w => sleeveDensity n ψ (cis (-θ) * w) with hχ
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ := (density_smooth n hψ).comp (contDiff_const.mul contDiff_id)
  have h0 : ∀ w ∉ patch n ψ θ, χ w = 0 := fun w hw => density_patch n ψ θ hw
  have hS : patch n ψ θ ⊆ coord f '' points (U ⊓ E) := by
    rintro _ ⟨⟨ρ, t⟩, ⟨hρ, ht⟩, rfl⟩
    have hw := width_pos n
    have hw' := width_le n
    have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
    have hρn : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ0]
    set w : ℂ := cis θ * ((ρ : ℂ) * cis t) with hwd
    have h1 : ‖w‖ < 1 := by
      rw [hwd, norm_cis_mul, norm_mul, hρn, cis_norm, mul_one]
      linarith [hρ.2]
    have h2 : ‖w - cis θ‖ < R := by
      have e : w - cis θ = cis θ * ((ρ : ℂ) * (cis t - 1) + ((ρ - 1 : ℝ) : ℂ)) := by
        rw [hwd]; push_cast; ring
      rw [e, norm_cis_mul]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, hρn, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hρ.2])]
      have h3 := hs t ht
      have h4 := hρ.1
      have h5 := hρ.2
      simp only at h4 h5
      nlinarith [norm_nonneg (cis t - 1)]
    obtain ⟨z, hz, hz'⟩ := hU w h1 h2
    have hzE : z ∈ points E := hfl.1 (hz' ▸ disc_in hf h1)
    exact ⟨z, ⟨hz, hzE⟩, coord_eq hf h1 hz'.symm⟩
  have hform : (fun z => if pt z ∈ f '' disc then
      sleeveDensity n ψ (cis (-θ) * coord f z) * ‖deriv (coord f) z‖ ^ 2 else 0) =
      Lib.N79_1Cmn.pull (U ⊓ E) (coord f) χ := by
    funext z
    rw [image_disc hf]
    unfold Lib.N79_1Cmn.pull
    by_cases hz : z ∈ points (U ⊓ E)
    · rw [indicator_of_mem hz, ite_eq_left (show pt z ∈ onSphere E from hsub hz)]
    · rw [indicator_of_notMem hz]
      split_ifs with hzE
      · have h1 : χ (coord f z) = 0 := h0 _ fun h => by
          obtain ⟨y, hy, hy'⟩ := hS h
          exact hz (coord_inj hf (hsub hy) hzE hy' ▸ hy)
        rw [show sleeveDensity n ψ (cis (-θ) * coord f z) = 0 from h1, zero_mul]
      · rfl
  obtain ⟨h1, h2, h3⟩ := Lib.N79_1Cmn.pull_test hd hi hχs (patch_compact n hψ θ) h0 hS
  have h3' := h3.trans (Lib.N79_1Cmn.back_sub hS)
  have h4 : ⇑(transportedSleeve U f θ n ψ) = Lib.N79_1Cmn.pull (U ⊓ E) (coord f) χ := by
    funext z
    rw [← hform] at h1 h2 h3' ⊢
    exact Lib.N4_7Inv.asTest_apply_of (V := U) _ h1 h2 (fun x hx => (h3' hx).1) z
  refine ⟨by rw [h4]; exact h3', fun u => ?_⟩
  simp only [h4]
  rw [Lib.N79_1Cmn.integral_pull hd hi u χ fun w hw => h0 w fun h => hw (hS h),
    ← integral_turn θ]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [hχ, cis_neg_mul]
  by_cases hw : cis θ * w ∈ patch n ψ θ
  · obtain ⟨z, hz, hz'⟩ := hS hw
    rw [← hz', Lib.N79_1Cmn.back_chart hi hz, local_coord hf (hsub hz), mul_comm]
  · have h5 := density_patch n ψ θ hw
    rw [cis_neg_mul] at h5
    rw [h5, zero_mul, mul_zero]

/-- The sleeve average of a constant. -/
theorem sleeve_const (n : ℕ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) (e : ℝ) :
    ∫ w, sleeveDensity n ψ w * e = e * ∫ t, ψ t := by
  rw [sleeve_polar n hψ fun _ => e, integral_mul_const]
  have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) prof ψ
  rw [prof_integral, one_mul] at this
  rw [mul_comm]
  exact congrArg _ this

#print axioms transported_local
end CriticalFK.P1133
