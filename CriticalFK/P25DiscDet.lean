import CriticalFK.P25DiscMass
import CriticalFK.P25DiscDft

/-! P25: a univalent self-map of the disc: at almost all points of the weighted disc the hyperbolic
derivative is below `c` or above `1 - η`. -/
noncomputable section
open Set Filter Topology Metric Complex Real MeasureTheory
open scoped ENNReal
namespace CriticalFK.P25.Disc
variable {ψ : ℂ → ℂ}

/-- The weighted area as a measure. -/
def massM : Measure ℂ := volume.withDensity fun x => ENNReal.ofReal (wt ‖x‖)

theorem massM_apply (s : Set ℂ) : massM s = mass s := withDensity_apply' _ s

/-- The weighted area of a set where the Poisson integral of a difference of defects is large. -/
theorem mass_le_of_pois (hd : DifferentiableOn ℂ ψ (ball 0 1))
    (hm : MapsTo ψ (ball 0 1) (ball 0 1)) {N N₀ : ℕ} (hN : N₀ ≤ N) {ρ r δ : ℝ} (h0ρ : 0 < ρ)
    (hρ : ρ < r) (hr : r < 1) (hδ : 0 < δ) {s : Set ℂ} (hs : s ⊆ ball 0 ρ)
    (h : ∀ x ∈ s, δ ≤ pois r (fun w => dft ψ N w - dft ψ N₀ w) x) :
    mass s * ENNReal.ofReal δ ≤ mass (ball 0 ρ) *
      ENNReal.ofReal (circleAverage (dft ψ N) 0 r - circleAverage (dft ψ N₀) 0 r) := by
  have hr0 : 0 < r := h0ρ.trans hρ
  have hc1 := dft_cont hd hr0 hr N
  have hc0 := dft_cont hd hr0 hr N₀
  set g : ℂ → ℝ := fun w => dft ψ N w - dft ψ N₀ w with hg
  have hgc : ContinuousOn g (sphere 0 |r|) := hc1.sub hc0
  have hg0 : ∀ z ∈ sphere (0 : ℂ) |r|, 0 ≤ g z := fun z hz => by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hz
    exact sub_nonneg.2 (dft_mono hm (by rw [hz]; exact hr) hN)
  have hav : circleAverage g 0 r = circleAverage (dft ψ N) 0 r - circleAverage (dft ψ N₀) 0 r :=
    circleAverage_fun_sub hc1.circleIntegrable' hc0.circleIntegrable'
  rw [← hav, ← lintegral_pois h0ρ hρ hr hgc hg0]
  have hpc : ContinuousOn (pois r g) (ball 0 r) := fun x hx =>
    (pois_harmonic hgc x hx).1.continuousAt.continuousWithinAt
  set T : Set ℂ := ball 0 ρ \ (ball 0 r ∩ pois r g ⁻¹' Iio δ) with hT
  have hTm : MeasurableSet T :=
    measurableSet_ball.diff (hpc.isOpen_inter_preimage isOpen_ball isOpen_Iio).measurableSet
  have hsT : s ⊆ T := fun x hx => ⟨hs hx, fun hx2 => not_lt.2 (h x hx) hx2.2⟩
  calc mass s * ENNReal.ofReal δ ≤ mass T * ENNReal.ofReal δ := by gcongr; exact mass_mono hsT
    _ = ∫⁻ x in T, ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal δ := by
        rw [mass, lintegral_mul_const _ (by unfold wt; fun_prop)]
    _ ≤ ∫⁻ x in T, ENNReal.ofReal (wt ‖x‖ * pois r g x) := by
        refine setLIntegral_mono' hTm fun x hx => ?_
        have hx1 : ‖x‖ < r := (mem_ball_zero_iff.1 hx.1).trans hρ
        have hw := wt_nonneg hr.le ⟨norm_nonneg x, hx1⟩
        rw [← ENNReal.ofReal_mul hw]
        apply ENNReal.ofReal_le_ofReal
        gcongr
        by_contra hcon
        exact hx.2 ⟨by simpa using hx1, not_le.1 hcon⟩
    _ ≤ _ := lintegral_mono_set diff_subset

/-- The deterministic heart of the comparison of two closed sets. -/
theorem det (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1))
    (hm : MapsTo ψ (ball 0 1) (ball 0 1)) {c η ε : ℝ} (hc : 0 < c) (hη : 0 < η) (hε : 0 < ε) :
    ∃ R < 1, ∀ ρ, R < ρ → ρ < 1 →
      mass (ball 0 ρ ∩ {x | c ≤ hyp ψ x ∧ hyp ψ x ≤ 1 - η}) ≤
        ENNReal.ofReal ε * mass (ball 0 ρ) := by
  set δ : ℝ := η * (c / 96) ^ 2 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_stable hd hm (show 0 < ε / 2 * (δ / 2) by positivity)
  set δ₁ : ℝ := c * (δ / 2) / (N₀ + 1) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  -- the part with large gradient
  set C : ℝ≥0∞ := ENNReal.ofReal ((δ₁ ^ 2)⁻¹) * volume (ball (0 : ℂ) 1) with hC
  have hCt : C ≠ ∞ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top).ne
  obtain ⟨R, hR, hRm⟩ := exists_mass_ge (ENNReal.ofReal ((ε / 2)⁻¹) * C)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt)
  refine ⟨max R 0, max_lt hR one_pos, fun ρ hρ hρ1 => ?_⟩
  have hρ0 : 0 < ρ := (le_max_right _ _).trans_lt hρ
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball hρ1.le
  set L : Set ℂ := ball 0 1 ∩ {x | δ₁ ≤ ‖deriv ψ x‖ * (1 - ‖x‖ ^ 2)} with hL
  have hLm : mass L ≤ ENNReal.ofReal (ε / 2) * mass (ball 0 ρ) := by
    refine (mass_grad_le hd hi hm hδ₁0).trans ?_
    calc C = ENNReal.ofReal (ε / 2) * (ENNReal.ofReal ((ε / 2)⁻¹) * C) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity)]
          simp
      _ ≤ _ := by gcongr; exact hRm ρ ((le_max_left _ _).trans_lt hρ)
  -- the part with small gradient
  set E : ℕ → Set ℂ := fun M => {x | x ∈ ball (0 : ℂ) ρ ∧ ∀ N ≥ M, ∀ r, 1 - 1 / ((M : ℝ) + 1) < r →
    ρ < r → r < 1 → δ / 2 ≤ pois r (fun w => dft ψ N w - dft ψ N₀ w) x} with hE
  have hEmono : Monotone E := fun M M' hMM x hx => ⟨hx.1, fun N hN r hr hr2 hr3 =>
    hx.2 N (hMM.trans hN) r (lt_of_le_of_lt (by
      have : 1 / ((M' : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by gcongr
      linarith) hr) hr2 hr3⟩
  have hEm : ∀ M, mass (E M) ≤ ENNReal.ofReal (ε / 2) * mass (ball 0 ρ) := by
    intro M
    have hM1 : 1 - 1 / ((M : ℝ) + 1) < 1 := by
      have : 0 < 1 / ((M : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, hr, hr1, hra⟩ := hN₀ (max M N₀) (le_max_right _ _) _ (max_lt hM1 hρ1)
    have h1 := mass_le_of_pois hd hm (le_max_right M N₀) hρ0 ((le_max_right _ _).trans_lt hr) hr1
      (half_pos hδ0) (s := E M) (fun x hx => hx.1) fun x hx =>
        hx.2 _ (le_max_left _ _) r ((le_max_left _ _).trans_lt hr) ((le_max_right _ _).trans_lt hr)
          hr1
    have h2 : mass (E M) * ENNReal.ofReal (δ / 2) ≤
        (ENNReal.ofReal (ε / 2) * mass (ball 0 ρ)) * ENNReal.ofReal (δ / 2) := by
      refine h1.trans ?_
      calc _ ≤ mass (ball 0 ρ) * ENNReal.ofReal (ε / 2 * (δ / 2)) := by gcongr
        _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring
    exact (ENNReal.mul_le_mul_iff_left (by simpa using hδ0) ENNReal.ofReal_ne_top).1 h2
  have hEU : mass (⋃ M, E M) ≤ ENNReal.ofReal (ε / 2) * mass (ball 0 ρ) := by
    rw [← massM_apply]
    refine le_of_tendsto (tendsto_measure_iUnion_atTop hEmono) (Eventually.of_forall fun M => ?_)
    rw [Function.comp_apply, massM_apply]; exact hEm M
  have hcov : ball 0 ρ ∩ {x | c ≤ hyp ψ x ∧ hyp ψ x ≤ 1 - η} ⊆ L ∪ ⋃ M, E M := by
    rintro x ⟨hxρ, h1, h2⟩
    have hx1 : ‖x‖ < 1 := by simpa using hsub hxρ
    by_cases hg : δ₁ ≤ ‖deriv ψ x‖ * (1 - ‖x‖ ^ 2)
    · exact Or.inl ⟨hsub hxρ, hg⟩
    right
    push Not at hg
    obtain ⟨N₁, R₁, hR₁, hbig⟩ := pois_dft_ge hd hi hm hx1 hc hη h1 h2
    have ha : ‖ψ x‖ < 1 := by simpa using hm (hsub hxρ)
    have ha2 : 0 < 1 - ‖ψ x‖ ^ 2 := by nlinarith [norm_nonneg (ψ x)]
    have hsmall : 1 - ‖ψ x‖ ^ 2 ≤ δ / 2 / (N₀ + 1) := by
      rw [hyp, le_div_iff₀ ha2] at h1
      have h3 : c * (1 - ‖ψ x‖ ^ 2) ≤ c * (δ / 2 / (N₀ + 1)) := by
        calc _ ≤ _ := h1.trans hg.le
          _ = _ := by rw [hδ₁]; ring
      exact le_of_mul_le_mul_left h3 hc
    have hd0 : dft ψ N₀ x ≤ δ / 2 := by
      have h4 := one_add_mul_le_pow (a := ‖ψ x‖ ^ 2 - 1) (by nlinarith [sq_nonneg ‖ψ x‖]) N₀
      have h5 : (1 + (‖ψ x‖ ^ 2 - 1)) = ‖ψ x‖ ^ 2 := by ring
      rw [h5] at h4
      have h6 : (N₀ : ℝ) * (1 - ‖ψ x‖ ^ 2) ≤ δ / 2 := by
        rw [le_div_iff₀ (by positivity)] at hsmall
        nlinarith
      simp only [dft]; linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - R₁))
    have hnR : R₁ ≤ 1 - 1 / ((max n N₁ : ℕ) + 1 : ℝ) := by
      have h7 : 0 < 1 - R₁ := by linarith
      have h8 : (n : ℝ) ≤ ((max n N₁ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
      have h9 : 1 / ((max n N₁ : ℕ) + 1 : ℝ) ≤ 1 - R₁ := by
        rw [div_le_comm₀ (by positivity) h7]; linarith
      linarith
    refine mem_iUnion.2 ⟨max n N₁, hxρ, fun N hN r hr hr2 hr3 => ?_⟩
    have hxr : ‖x‖ < r := (mem_ball_zero_iff.1 hxρ).trans hr2
    have hr0 := hρ0.trans hr2
    rw [pois_sub hxr (dft_cont hd hr0 hr3 N) (dft_cont hd hr0 hr3 N₀)]
    have h10 := hbig N ((le_max_right _ _).trans hN) r (hnR.trans_lt hr) hr3
    have h11 := pois_dft_le hd hxr hr3 N₀
    linarith
  calc mass _ ≤ mass (L ∪ ⋃ M, E M) := mass_mono hcov
    _ ≤ mass L + mass (⋃ M, E M) := by
        simp only [← massM_apply]; exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) * mass (ball 0 ρ) + ENNReal.ofReal (ε / 2) * mass (ball 0 ρ) :=
        add_le_add hLm hEU
    _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end CriticalFK.P25.Disc
