import CriticalFK.P1096Interfaces
import CriticalFK.P1085Extension

/-! Boundary sleeves with a fixed angular support are eventually supported in
any open set containing the corresponding compact boundary arc. Hence the
trace on such arcs only depends on the field in that open set. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1152
open S10 P205 P801

/-- The smooth density whose test function is the transported sleeve. -/
def density (f : SphereMap) (θ : ℝ) (n : ℕ) (ψ : ℝ → ℝ) (z : ℂ) : ℝ :=
  if pt z ∈ f '' disc then
    sleeveDensity n ψ (cis (-θ) * coord f z) * ‖deriv (coord f) z‖ ^ 2 else 0

theorem transported_eq (W : Window) (f : SphereMap) (θ : ℝ) (n : ℕ) (ψ : ℝ → ℝ) :
    transportedSleeve W f θ n ψ = asTest W (density f θ n ψ) := rfl

theorem continuous_cis_add (θ : ℝ) :
    Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * cis (θ + p.2)) := by
  unfold cis
  fun_prop

/-- Radii near one stay in the open set, uniformly over the compact arc. -/
theorem arc_collar {f : SphereMap} {V : Region} (hf : Extended f disc V)
    {O : Region} (hO : IsOpen O) (θ : ℝ) {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ t ∈ S, f (cis (θ + t)) ∈ O) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ r t : ℝ, ρ < r → r < 1 → 0 ≤ r → t ∈ S →
      f (pt ((r : ℂ) * cis (θ + t))) ∈ O := by
  let Φ : ℝ × ℝ → Sph := fun p => f (pt ((p.1 : ℂ) * cis (θ + p.2)))
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ S
  have hK : IsCompact K := isCompact_Icc.prod hS
  have hΦ : ContinuousOn Φ K := by
    refine (chart_cont hf).comp (continuous_cis_add θ).continuousOn ?_
    rintro ⟨r, t⟩ ⟨hr, -⟩
    rw [mem_closedBall_zero_iff, norm_mul, cis, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2
  have hB : IsCompact (K ∩ Φ ⁻¹' Oᶜ) := by
    refine hK.of_isClosed_subset (hΦ.preimage_isClosed_of_isClosed hK.isClosed
      hO.isClosed_compl) inter_subset_left
  have hP : IsClosed (Prod.fst '' (K ∩ Φ ⁻¹' Oᶜ)) := (hB.image continuous_fst).isClosed
  have h1 : (1 : ℝ) ∈ (Prod.fst '' (K ∩ Φ ⁻¹' Oᶜ))ᶜ := by
    rintro ⟨⟨r, t⟩, ⟨⟨-, ht⟩, hn⟩, rfl⟩
    apply hn
    have e : (((1 : ℝ) : ℂ) * cis (θ + t)) = cis (θ + t) := by
      rw [Complex.ofReal_one, one_mul]
    change f (pt (((1 : ℝ) : ℂ) * cis (θ + t))) ∈ O
    rw [e]
    exact h t ht
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hP.isOpen_compl 1 h1
  refine ⟨1 - ε, by linarith, fun r t hr hr1 hr0 ht => ?_⟩
  by_contra hn
  have hmem : r ∈ ball (1 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact hb hmem ⟨(r, t), ⟨⟨⟨hr0, hr1.le⟩, ht⟩, hn⟩, rfl⟩

/-- Eventually the density is a genuine test function supported in `Q`. -/
theorem density_test {f : SphereMap} {V : Region} (hf : Extended f disc V)
    (Q : Window) (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ)
    (h : ∀ t ∈ tsupport ψ, f (cis (θ + t)) ∈ onSphere Q) :
    ∀ᶠ n in atTop, ContDiff ℝ (⊤ : ℕ∞) (density f θ n ψ) ∧
      HasCompactSupport (density f θ n ψ) ∧
      tsupport (density f θ n ψ) ⊆ points Q := by
  obtain ⟨r, -, hr, hfin⟩ := exists_collar hf
  have hO : IsOpen (onSphere Q) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Q.isOpen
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
  have hKn : ∀ w ∈ K, ρ < ‖w‖ ∧ r < ‖w‖ ∧ ‖w‖ < 1 ∧ f (pt w) ∈ onSphere Q := by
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
  exact OnePoint.coe_injective.mem_set_image.1 hq

/-- A trace on arcs in `Q` is read by the restriction of the field to `Q`. -/
theorem trace_restrict {U Q E : Window} (hQU : Q ≤ U) {g : Fld U} {e : ℝ}
    (h : BoundaryTraceOn U g E Q e) :
    BoundaryTraceOn Q (restrictField Q g) E Q e := by
  intro f hf hi θ ψ hψ hs
  refine (h f hf hi θ ψ hψ hs).congr' ?_
  filter_upwards [density_test hf Q θ hψ hs] with n ⟨h1, h2, h3⟩
  rw [Lib.N2_3R.restrictField_apply hQU]
  congr 1
  ext z
  have hQ : ⇑(transportedSleeve Q f θ n ψ) = density f θ n ψ :=
    funext fun z => Lib.N4_7Inv.asTest_apply_of (V := Q) _ h1 h2 h3 z
  rw [hQ, Lib.N4_7Inv.asTest_apply_of (V := U) _ h1 h2 (h3.trans hQU) z]
  exact Lib.N4_7Inv.asTest_apply_of (V := U) _ h1 h2 (h3.trans hQU) z

end CriticalFK.P1152
