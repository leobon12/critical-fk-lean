import CriticalFK.P301Lift
import CriticalFK.P301Bank
import CriticalFK.P301Far
import Mathlib.Analysis.Normed.Module.Connected

/-! `FreeStrands`, one strand: a sequence of pairs of boundary tests, one at each bank. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P301

/-- The outside of a disk is connected. -/
theorem preconnected_outside (z : ℂ) {r : ℝ} (hr : 0 < r) : IsPreconnected {u : ℂ | r ≤ dist u z} := by
  have h : {u : ℂ | r ≤ dist u z} =
      (fun p : ℝ × ℝ => z + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ici r ×ˢ univ) := by
    ext u
    constructor
    · intro hu
      refine ⟨(‖u - z‖, Complex.arg (u - z)), ⟨by simpa [dist_eq_norm] using hu, mem_univ _⟩, ?_⟩
      simp only [Complex.norm_mul_exp_arg_mul_I]
      ring
    · rintro ⟨⟨t, a⟩, ⟨ht, -⟩, rfl⟩
      have ht' : r ≤ t := ht
      show r ≤ dist _ _
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (hr.le.trans ht')]
      exact ht'
  rw [h]
  refine (isPreconnected_Ici.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

/-- The scale of the `n`-th test. -/
def eta (n : ℕ) : ℝ := 1 / ((n : ℝ) + 4)

theorem eta_pos (n : ℕ) : 0 < eta n := by unfold eta; positivity

theorem eta_le (n : ℕ) : eta n ≤ 1 / 4 := by
  unfold eta
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])

theorem tendsto_shrink (w : ℂ) : Tendsto (fun n => shrink (eta n) w) atTop (𝓝 w) := by
  have h0 : Tendsto eta atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 4)
    refine h.congr fun n => ?_
    simp [eta]
  have hc : Continuous fun η : ℝ => shrink η w := by
    have h : (fun η : ℝ => shrink η w) = fun η : ℝ =>
        (w.re : ℂ) + ((η + (1 - 2 * η / Real.pi) * w.im : ℝ) : ℂ) * Complex.I :=
      funext fun η => Complex.mk_eq_add_mul_I _ _
    rw [h]; fun_prop
  have h1 := (hc.tendsto 0).comp h0
  have h2 : shrink 0 w = w := by apply Complex.ext <;> simp [shrink]
  rwa [h2] at h1

/-- **One strand.** `V` is a component of the annulus in the strip, `A` a connected set off `V` which meets every vertical
line. Whenever a curve visits both ends of `V`, one of the two points lies in the area of a test at every late stage. -/
theorem strand_tests : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {G : ℂ → ℂ} {f : ℂ → ℝ} {z : ℂ} {s R : ℝ},
    DifferentiableOn ℂ G Sopen → InjOn G Sopen → 0 < s → 0 < R → ¬ ball z s ⊆ G '' Sopen →
    ContDiffOn ℝ 1 f Sopen → (∀ w, 0 ≤ f w ∧ f w ≤ 1) →
    (∀ w, dist (G w) z ≤ 3 * s → f w = 1) → (∀ w, R / 3 ≤ dist (G w) z → f w = 0) →
    ∀ {v : ℂ}, v ∈ Sopen ∩ {w | s < dist (G w) z ∧ dist (G w) z < R} →
    ∀ {V : Set ℂ}, V = connectedComponentIn (Sopen ∩ {w | s < dist (G w) z ∧ dist (G w) z < R}) v →
    ∀ {A : Set ℂ}, IsConnected A → A ⊆ Sopen → (∀ w ∈ A, w ∉ V) → (∀ x : ℝ, ∃ w ∈ A, w.re = x) →
    ∀ {e : ℝ}, 0 ≤ e → e ≤ 1 / 100 → ∫⁻ w in V, dens f w ≤ ENNReal.ofReal e →
    ∃ T : ℕ → Side → StripTest, (∀ n σ, (T n σ).valid ∧ (T n σ).cost = C₁ * e) ∧
      ∀ a ∈ V, ∀ b ∈ V, dist (G a) z ≤ 2 * s → R / 2 ≤ dist (G b) z →
        ∃ w, (w = a ∨ w = b) ∧ ∀ᶠ n in atTop, ∃ σ, w ∈ (T n σ).area := by
  obtain ⟨C₁, hC₁, htest⟩ := exists_tests
  refine ⟨C₁, hC₁, ?_⟩
  intro G f z s R hG hGi hs hR hball hf hf01 hf1 hf0 v hv V hVdef A hA hAS hAV hAx e he he1 hfe
  set W : Set ℂ := Sopen ∩ {w | s < dist (G w) z ∧ dist (G w) z < R} with hWdef
  have hGc : ContinuousOn G Sopen := hG.continuousOn
  have hdc : ContinuousOn (fun w => dist (G w) z) Sopen :=
    continuous_dist.comp_continuousOn (hGc.prodMk continuousOn_const)
  have hWo : IsOpen W := hdc.isOpen_inter_preimage isOpen_strip (isOpen_Ioo (a := s) (b := R))
  have hVo : IsOpen V := hVdef ▸ hWo.connectedComponentIn
  have hVW : V ⊆ W := hVdef ▸ connectedComponentIn_subset _ _
  have hVS : V ⊆ Sopen := fun w hw => (hVW hw).1
  have hVp : IsPreconnected V := hVdef ▸ isPreconnected_connectedComponentIn
  have hVn : V.Nonempty := ⟨v, hVdef ▸ mem_connectedComponentIn hv⟩
  have hdat : ∀ w ∈ Sopen, Tendsto (fun w => dist (G w) z) (𝓝 w) (𝓝 (dist (G w) z)) :=
    fun w hw => hdc.continuousAt (isOpen_strip.mem_nhds hw)
  have hsep : ∀ w ∈ Sopen, w ∉ V → ∀ᶠ w' in 𝓝 w, w' ∈ V → f w' = 0 ∨ f w' = 1 := by
    intro w hw hwV
    rcases le_or_gt (dist (G w) z) s with h | h
    · filter_upwards [(hdat w hw).eventually_lt_const (show dist (G w) z < 3 * s by linarith)]
        with w' hw' _
      exact Or.inr (hf1 w' hw'.le)
    rcases le_or_gt R (dist (G w) z) with h' | h'
    · filter_upwards [(hdat w hw).eventually_const_lt (show R / 3 < dist (G w) z by linarith)]
        with w' hw' _
      exact Or.inl (hf0 w' hw'.le)
    · have hwW : w ∈ W := ⟨hw, h, h'⟩
      filter_upwards [hWo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hwW)] with w' h1 h2
      rw [hVdef] at h2
      have e : connectedComponentIn W w = connectedComponentIn W v :=
        (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
      exact (hwV (hVdef ▸ e ▸ mem_connectedComponentIn hwW)).elim
  obtain ⟨g, hg, hg01, hgA, hgV, hgo, hgm, hgend⟩ :=
    exists_strand isOpen_strip Lib.N10_7OneBank.convex_Sopen hVo hVS hVp hVn hf hf01 hsep hA hAS hAV
  have hz : Vanish g := by
    intro x
    obtain ⟨w, hw, rfl⟩ := hAx x
    exact ⟨w.im, hAS hw, hgA w hw⟩
  have hgE : ∫⁻ w in Sopen, dens g w ≤ ENNReal.ofReal e := by
    refine le_trans ?_ hfe
    calc ∫⁻ w in Sopen, dens g w ≤ ∫⁻ w in Sopen, V.indicator (dens f) w := by
          refine setLIntegral_mono' isOpen_strip.measurableSet fun w hw => ?_
          by_cases hwV : w ∈ V
          · rw [indicator_of_mem hwV]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hgV w hw hwV) 2)
          · rw [dens, hgo w hw hwV]; simp
      _ ≤ ∫⁻ w, V.indicator (dens f) w := setLIntegral_le_lintegral _ _
      _ = ∫⁻ w in V, dens f w := lintegral_indicator hVo.measurableSet _
  have hgE' := hgE.trans (ENNReal.ofReal_le_ofReal he1)
  have hη : ∀ n, eta n ≤ Real.pi / 4 := fun n => (eta_le n).trans (by linarith [Real.pi_gt_three])
  choose T hT hTc hTa using fun (n : ℕ) (σ : Side) =>
    htest hg hg01 hz he hgE (eta_pos n) (hη n) (n : ℝ) σ
  refine ⟨T, fun n σ => ⟨hT n σ, hTc n σ⟩, fun a ha b hb has hbR => ?_⟩
  -- the general end: a target `D` and a point which stays in it
  have key : ∀ (D : Set ℂ), IsPreconnected D → (∀ B ⊆ Sopen, IsCompact B → ¬ D ⊆ G '' B) →
      (∀ u ∈ Sopen, 1 / 2 < g u → g u < 1 → G u ∉ D) → ∀ w ∈ V,
      (∀ᶠ w' in 𝓝 w, g w' = 1 ∧ G w' ∈ D) → ∀ᶠ n in atTop, ∃ σ, w ∈ (T n σ).area := by
    intro D hD hDB hfr w hw hnear
    obtain ⟨M, hM⟩ := exists_nat_ge (|w.re| + 1)
    filter_upwards [(tendsto_shrink w).eventually hnear, eventually_ge_atTop M] with n hn hnM
    have hN : |w.re| + 1 ≤ (n : ℝ) := hM.trans (by exact_mod_cast hnM)
    obtain ⟨σ, C, hC, hwC, hCb, hCK⟩ := far_joined hG hGi hg hg01 hz hgE' hD hDB hfr (eta_pos n)
      (eta_le n) (hVS hw) hn.1 hn.2 hN
    exact ⟨σ, hTa n σ C hCK hC hCb hwC⟩
  rcases hgend with h | h
  · refine ⟨a, Or.inl rfl, key (closedBall z (3 * s)) (convex_closedBall z _).isPreconnected ?_ ?_ a ha ?_⟩
    · intro B hBS _ hsub
      exact hball (((ball_subset_ball (by linarith)).trans ball_subset_closedBall).trans
        (hsub.trans (image_mono hBS)))
    · intro u hu h1 h2 h3
      exact (hgm u hu (by linarith) h2).2.ne (hf1 u h3)
    · filter_upwards [hVo.mem_nhds ha, (hdat a (hVS ha)).eventually_lt_const
        (show dist (G a) z < 3 * s by linarith)] with w' h1 h2
      exact ⟨h w' h1 (hf1 w' h2.le), h2.le⟩
  · refine ⟨b, Or.inr rfl, key {u | R / 3 ≤ dist u z} (preconnected_outside z (by linarith)) ?_ ?_ b hb ?_⟩
    · intro B hBS hB hsub
      obtain ⟨r, hr⟩ := (hB.image_of_continuousOn (hGc.mono hBS)).isBounded.subset_closedBall z
      have h1 : z + ((max (R / 3) (r + 1) : ℝ) : ℂ) ∈ {u : ℂ | R / 3 ≤ dist u z} := by
        show R / 3 ≤ dist _ _
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real]
        exact (le_max_left _ _).trans (le_abs_self _)
      have h2 := hr (hsub h1)
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real] at h2
      have h3 := (le_max_right (R / 3) (r + 1)).trans ((le_abs_self _).trans h2)
      linarith
    · intro u hu h1 h2 h3
      exact (hgm u hu (by linarith) h2).1.ne' (hf0 u h3)
    · filter_upwards [hVo.mem_nhds hb, (hdat b (hVS hb)).eventually_const_lt
        (show R / 3 < dist (G b) z by linarith)] with w' h1 h2
      exact ⟨h w' h1 (hf0 w' h2.le), h2.le⟩

end CriticalFK.P301
