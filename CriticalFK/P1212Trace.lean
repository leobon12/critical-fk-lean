import CriticalFK.P1152Sleeve
import CriticalFK.P1081Records

/-! P1212, 1: a boundary trace in the whole plane, on arcs inside an open region of the
sphere, is read by the restriction of the field to that region. The region may contain
the coordinate pole, and the pole may lie on the arc. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1212
open S10 P205 P801 P1152

/-- Eventually the density is a genuine test function supported in the open region `O` of
the sphere. The proof is the one of `P1152.density_test`; there `O` does not contain the
coordinate pole, here the pole may even lie on the arc. -/
theorem density_region {f : SphereMap} {V : Region} (hf : Extended f disc V)
    {O : Region} (hO : IsOpen O) (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ)
    (h : ∀ t ∈ tsupport ψ, f (cis (θ + t)) ∈ O) :
    ∀ᶠ n in atTop, ContDiff ℝ (⊤ : ℕ∞) (density f θ n ψ) ∧
      HasCompactSupport (density f θ n ψ) ∧
      tsupport (density f θ n ψ) ⊆ pt ⁻¹' O := by
  obtain ⟨r, -, hr, hfin⟩ := exists_collar hf
  obtain ⟨ρ, hρ, harc⟩ := arc_collar hf hO θ hψ.2.1.isCompact h
  have hev : ∀ᶠ n in atTop, 2 * sleeveWidth n < 1 - max 0 (max r ρ) := by
    have ht := width_tendsto.const_mul 2
    rw [mul_zero] at ht
    exact ht.eventually_lt_const (sub_pos.mpr (max_lt one_pos (max_lt hr hρ)))
  filter_upwards [hev] with n hn
  have m0 := le_max_left 0 (max r ρ)
  have m1 := (le_max_left r ρ).trans (le_max_right 0 (max r ρ))
  have m2 := (le_max_right r ρ).trans (le_max_right 0 (max r ρ))
  have hw := width_pos n
  let W : Window := ⟨flat V, flat_open hf.1.2.1.1⟩
  have hd : DifferentiableOn ℂ (coord f) (points W) := coord_diff hf
  have hi : InjOn (coord f) (points W) := coord_inj hf
  let χ : ℂ → ℝ := fun w => sleeveDensity n ψ (cis (-θ) * w)
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
    (density_smooth n hψ).comp (contDiff_const.mul contDiff_id)
  let K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) * cis (θ + p.2)) ''
    (Icc (1 - 2 * sleeveWidth n) (1 - sleeveWidth n) ×ˢ tsupport ψ)
  have hK : IsCompact K :=
    (isCompact_Icc.prod hψ.2.1.isCompact).image (continuous_cis_add θ)
  have hKn : ∀ w ∈ K, ρ < ‖w‖ ∧ r < ‖w‖ ∧ ‖w‖ < 1 ∧ f (pt w) ∈ O := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have hs1 := hs.1
    have hs2 := hs.2
    dsimp only at hs1 hs2 ht ⊢
    have e : ‖(s : ℂ) * cis (θ + t)‖ = s := by
      rw [norm_mul, cis, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [e]
    exact ⟨by linarith, by linarith, by linarith,
      harc s t (by linarith) (by linarith) (by linarith) ht⟩
  have h0 : ∀ w ∉ K, χ w = 0 := by
    intro w hwK
    by_contra hne
    have hsl : cis (-θ) * w ∈ sleeve n := by_contra fun hc => hne (density_off hc)
    have hsl' : 1 - 2 * sleeveWidth n ≤ ‖w‖ ∧ ‖w‖ ≤ 1 - sleeveWidth n := by
      simpa only [sleeve, mem_ofPred_eq, norm_cis_mul] using hsl
    have hψn : ψ (cis (-θ) * w).arg ≠ 0 := by
      intro hz
      apply hne
      simp only [χ, sleeveDensity, hz, mul_zero, zero_div]
    refine hwK ⟨(‖w‖, (cis (-θ) * w).arg), ⟨hsl', subset_tsupport _ hψn⟩, ?_⟩
    have ha := Complex.norm_mul_exp_arg_mul_I (cis (-θ) * w)
    rw [norm_cis_mul] at ha
    have hc : cis (θ + (cis (-θ) * w).arg) =
        cis θ * Complex.exp ((cis (-θ) * w).arg * Complex.I) := by
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hi : cis θ * cis (-θ) = 1 := by
      unfold cis
      rw [← Complex.exp_add]
      simp
    dsimp only
    rw [hc]
    calc _ = cis θ * ((‖w‖ : ℂ) * Complex.exp ((cis (-θ) * w).arg * Complex.I)) := by ring
      _ = w := by rw [ha, ← mul_assoc, hi, one_mul]
  have hS : K ⊆ coord f '' points W := by
    show _ ⊆ coord f '' flat V
    rw [coord_image hf]
    intro w hwK
    obtain ⟨-, h2, h3, -⟩ := hKn w hwK
    exact ⟨h3, hfin w h2 h3⟩
  have hform : density f θ n ψ = Lib.N79_1Cmn.pull W (coord f) χ := by
    funext z
    unfold density
    rw [image_disc hf]
    unfold Lib.N79_1Cmn.pull
    by_cases hz : pt z ∈ V
    · rw [indicator_of_mem (show z ∈ points W from hz), ite_eq_left hz]
    · rw [indicator_of_notMem (show z ∉ points W from hz), ite_eq_right hz]
  obtain ⟨h1, h2, h3⟩ := Lib.N79_1Cmn.pull_test hd hi hχ hK h0 hS
  rw [hform]
  refine ⟨h1, h2, fun z hz => ?_⟩
  obtain ⟨w, hwK, rfl⟩ := h3 hz
  have hm : Lib.N79_1Cmn.back W (coord f) w ∈ points W := Lib.N79_1Cmn.back_mem (hS hwK)
  have hq := (hKn w hwK).2.2.2
  have hcs := (coord_spec hf hm).2
  rw [Lib.N79_1Cmn.chart_back (hS hwK)] at hcs
  rw [hcs] at hq
  exact hq

/-- The physical trace passes to a side window. -/
theorem trace_side {O E : Region} (hO : IsOpen O) {U : Window} (hU : points U = pt ⁻¹' O)
    {g : PlaneField} {e : ℝ} (h : P1081.PhysicalBoundaryTrace ⊤ g E O e) :
    P1081.PhysicalBoundaryTrace U (restrictField U g) E O e := by
  intro f hf hi θ ψ hψ hs
  refine (h f hf hi θ ψ hψ hs).congr' ?_
  filter_upwards [density_region hf hO θ hψ hs] with n ⟨h1, h2, h3⟩
  rw [← hU] at h3
  rw [Lib.N2_3R.restrictField_apply le_top]
  congr 1
  ext z
  have hQ : ⇑(transportedSleeve U f θ n ψ) = density f θ n ψ :=
    funext fun z => Lib.N4_7Inv.asTest_apply_of (V := U) _ h1 h2 h3 z
  rw [hQ, Lib.N4_7Inv.asTest_apply_of (V := ⊤) _ h1 h2 (fun x _ => mem_univ x) z]
  exact Lib.N4_7Inv.asTest_apply_of (V := ⊤) _ h1 h2 (fun x _ => mem_univ x) z

end CriticalFK.P1212
