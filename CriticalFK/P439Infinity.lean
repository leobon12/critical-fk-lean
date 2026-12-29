import IGBlueprint.Lib.N62_4WindowReflection
import IGBlueprint.Geometry

/-! P439, part 1: a conformal map between two closed half-planes with holes extends to `∞`.

`φ` is a homeomorphism of `Hc \ K` onto `Hc \ K'`, `Hc` the closed half-plane, conformal inside and real on the real line. If `K` is
bounded in `Hc` and `φ x → ∞` along the positive reals, then `φ z → ∞` for `z → ∞`, and `K'` is bounded in `Hc`. Proof: reflection, then the
removable singularity of `1 / (φ - c)` at `∞`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Bornology
open scoped ComplexConjugate

namespace CriticalFK.P439

/-- The closed half-plane. -/
def Hc : Set ℂ := {z | 0 ≤ z.im}

theorem H_sub_Hc : QuantumZipper.H ⊆ Hc := fun z (h : 0 < z.im) => show 0 ≤ z.im from h.le

/-- **An injective holomorphic map near `∞` which tends to `∞` along one sequence tends to `∞`, and is onto near `∞`.** -/
theorem inj_at_infty {G : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ G {z | R < ‖z‖})
    (hi : InjOn G {z | R < ‖z‖}) (hl : Tendsto (fun x : ℝ => ‖G x‖) atTop atTop) :
    Tendsto (fun z => ‖G z‖) (cobounded ℂ) atTop ∧ ∃ M, ∀ v : ℂ, M < ‖v‖ → ∃ z, R < ‖z‖ ∧ G z = v := by
  set U : Set ℂ := {z | R < ‖z‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  -- a ball which is not hit near `∞`
  set z₀ : ℂ := ((R + 1 : ℝ) : ℂ)
  have hz₀ : ‖z₀‖ = R + 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hz₀U : z₀ ∈ U := by show R < ‖z₀‖; rw [hz₀]; linarith
  have hB : ball z₀ (1 / 2) ⊆ U := fun z hz => by
    have h1 : ‖z₀‖ ≤ ‖z‖ + ‖z₀ - z‖ := by simpa using norm_add_le z (z₀ - z)
    have h2 : ‖z₀ - z‖ < 1 / 2 := by rw [← dist_eq_norm, dist_comm]; exact hz
    show R < ‖z‖; linarith
  obtain ⟨ε, hε, hεB⟩ : ∃ ε > 0, ball (G z₀) ε ⊆ G '' ball z₀ (1 / 2) := by
    have ha : AnalyticAt ℂ G z₀ := hd.analyticAt (hU.mem_nhds hz₀U)
    rcases ha.eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (hU.mem_nhds hz₀U))
      have h1 : z₀ + (r / 2 : ℝ) ∈ ball z₀ r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
      have h2 := hi (hb _ h1).2 hz₀U (hb _ h1).1
      have h3 : ((r / 2 : ℝ) : ℂ) = 0 := by simpa using h2
      rw [Complex.ofReal_eq_zero] at h3; linarith
    · exact Metric.mem_nhds_iff.1 (h (image_mem_map (ball_mem_nhds z₀ (by norm_num))))
  set c := G z₀
  have hfar : ∀ z, R + 2 < ‖z‖ → ε ≤ ‖G z - c‖ := by
    intro z hz
    by_contra! h
    obtain ⟨w, hw, e⟩ := hεB (show G z ∈ ball c ε by rwa [mem_ball, dist_eq_norm])
    have h1 := hi (hB hw) (show z ∈ U by show R < ‖z‖; linarith) e
    have h2 : ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by simpa using norm_add_le z₀ (w - z₀)
    have h3 : ‖w - z₀‖ < 1 / 2 := by rw [← dist_eq_norm]; exact hw
    rw [h1] at h2 h3; linarith
  -- the reciprocal in the coordinate `w = 1 / z`
  set g : ℂ → ℂ := fun w => (G w⁻¹ - c)⁻¹
  set ρ : ℝ := (R + 2)⁻¹
  have hρ : 0 < ρ := by positivity
  have hinv : ∀ w ∈ ball (0 : ℂ) ρ \ {0}, R + 2 < ‖w⁻¹‖ := fun w hw => by
    have h1 : ‖w‖ < ρ := by simpa using hw.1
    have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw.2
    rw [norm_inv]; exact (lt_inv_comm₀ h2 (by linarith)).1 h1
  have hgd : DifferentiableOn ℂ g (ball (0 : ℂ) ρ \ {0}) := by
    intro w hw
    have h1 : w⁻¹ ∈ U := by show R < ‖w⁻¹‖; linarith [hinv w hw]
    have h2 : G w⁻¹ - c ≠ 0 := norm_pos_iff.1 (hε.trans_le (hfar _ (hinv w hw)))
    exact (((hd.differentiableAt (hU.mem_nhds h1)).comp w (differentiableAt_inv hw.2)).sub_const c |>.inv h2).differentiableWithinAt
  have hgb : BddAbove (norm ∘ g '' (ball (0 : ℂ) ρ \ {0})) := by
    refine ⟨ε⁻¹, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    show ‖(G w⁻¹ - c)⁻¹‖ ≤ _
    rw [norm_inv]; exact inv_anti₀ hε (hfar _ (hinv w hw))
  have hnb : ball (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hρ
  have hF := Complex.differentiableOn_update_limUnder_of_bddAbove hnb hgd hgb
  set L : ℂ := limUnder (𝓝[≠] 0) g
  have hlim : Tendsto g (𝓝[≠] 0) (𝓝 L) := by
    have h1 := (hF.continuousOn.continuousAt hnb)
    rwa [continuousAt_update_same] at h1
  have hc : ∀ {l : Filter ℝ} {f : ℝ → ℂ}, Tendsto (fun x => ‖f x‖) l atTop → Tendsto (fun x => (f x - c)⁻¹) l (𝓝 0) := by
    intro l f hf
    refine tendsto_inv₀_cobounded.comp ?_
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun x => norm_sub_norm_le (f x) c) ?_
    exact tendsto_atTop_add_const_right _ _ hf
  have hL : L = 0 := by
    have h1 : Tendsto (fun x : ℝ => ((x : ℂ))⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine tendsto_inv₀_cobounded.comp ?_
        rw [← tendsto_norm_atTop_iff_cobounded]
        simpa using tendsto_abs_atTop_atTop
      · filter_upwards [eventually_gt_atTop 0] with x hx
        exact inv_ne_zero (Complex.ofReal_ne_zero.2 hx.ne')
    refine tendsto_nhds_unique (hlim.comp h1) ((hc hl).congr fun x => ?_)
    show _ = (G ((x : ℂ)⁻¹)⁻¹ - c)⁻¹
    rw [inv_inv]
  rw [hL] at hlim
  have hF' : AnalyticAt ℂ (Function.update g 0 0) 0 := by
    have := hF.analyticAt hnb; rwa [hL] at this
  constructor
  · -- the limit
    have h1 : Tendsto (fun z : ℂ => (G z - c)⁻¹) (cobounded ℂ) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv₀_cobounded, ?_⟩
          filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz using inv_ne_zero hz
        refine (hlim.comp h2).congr fun z => ?_
        show (G (z⁻¹)⁻¹ - c)⁻¹ = _
        rw [inv_inv]
      · have h3 : ∀ᶠ z : ℂ in cobounded ℂ, R + 2 < ‖z‖ := tendsto_norm_cobounded_atTop.eventually_gt_atTop _
        filter_upwards [h3] with z hz
        exact inv_ne_zero (norm_pos_iff.1 (hε.trans_le (hfar z hz)))
    have h2 : Tendsto (fun z : ℂ => ‖G z - c‖) (cobounded ℂ) atTop := by
      have := (tendsto_inv₀_nhdsNE_zero (α := ℂ)).comp h1
      refine (tendsto_norm_cobounded_atTop.comp this).congr fun z => ?_
      simp
    refine tendsto_atTop_mono (f := fun z => ‖G z - c‖ - ‖c‖) (fun z => ?_) (tendsto_atTop_add_const_right _ _ h2)
    have := norm_sub_le (G z) c; linarith
  · -- onto near `∞`
    have hop : 𝓝 (0 : ℂ) ≤ map (Function.update g 0 0) (𝓝 0) := by
      have h0 : Function.update g 0 0 0 = 0 := Function.update_self ..
      rcases hF'.eventually_constant_or_nhds_le_map_nhds with h | h
      · exfalso
        have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), False := by
          filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin, nhdsWithin_le_nhds hnb] with w h1 h2 h3
          rw [h0, Function.update_of_ne h2] at h1
          exact inv_ne_zero (norm_pos_iff.1 (hε.trans_le (hfar _ (hinv w ⟨h3, h2⟩)))) h1
        exact (NormedField.nhdsNE_neBot (0 : ℂ)).ne (eventually_false_iff_eq_bot.1 h1)
      · rwa [h0] at h
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (hop (image_mem_map hnb))
    refine ⟨‖c‖ + δ⁻¹, fun v hv => ?_⟩
    have h1 : δ⁻¹ < ‖v - c‖ := by have := norm_sub_norm_le v c; linarith
    have h2 : v - c ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hδ).trans h1)
    obtain ⟨w, hw, e⟩ := hsub (show (v - c)⁻¹ ∈ ball (0 : ℂ) δ by
      rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_of_inv_lt₀ hδ h1)
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [Function.update_self] at e
      exact inv_ne_zero h2 e.symm
    rw [Function.update_of_ne hw0] at e
    refine ⟨w⁻¹, by linarith [hinv w ⟨hw, hw0⟩], ?_⟩
    have := inv_injective e
    linear_combination this

/-- **The end at `∞`.** -/
theorem end_infty {K K' : Set ℂ} {φ : ℂ → ℂ} {R : ℝ} (hKR : ∀ z ∈ K, z ∈ Hc → ‖z‖ ≤ R)
    (hi : InjOn φ (Hc \ K)) (hm : MapsTo φ (Hc \ K) (Hc \ K')) (hc : ContinuousOn φ (Hc \ K))
    (hd : DifferentiableOn ℂ φ (QuantumZipper.H \ K)) (hu : MapsTo φ (QuantumZipper.H \ K) QuantumZipper.H)
    (hr : ∀ z ∈ Hc \ K, z.im = 0 → (φ z).im = 0) (hl : Tendsto (fun x : ℝ => ‖φ x‖) atTop atTop) :
    Tendsto (fun z => ‖φ z‖) (cobounded ℂ ⊓ 𝓟 Hc) atTop ∧ ∃ M, ∀ v ∈ K', v ∈ Hc → ‖v‖ ≤ M := by
  wlog hR : 0 < R generalizing R
  · exact this (R := 1) (fun z h1 h2 => (hKR z h1 h2).trans (by linarith)) one_pos
  set U : Set ℂ := {z | R < ‖z‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hUK : ∀ z ∈ U, z ∈ Hc → z ∈ Hc \ K := fun z hz hz' => ⟨hz', fun h => absurd (hKR z h hz') (not_le.2 hz)⟩
  have hUK' : U ∩ QuantumZipper.H ⊆ QuantumZipper.H \ K := fun z hz => ⟨hz.2, (hUK z hz.1 (H_sub_Hc hz.2)).2⟩
  have hcy : ∀ y : ℝ, (y : ℂ) ∈ U → Tendsto φ (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (φ y)) := by
    intro y hy
    have hyc : (y : ℂ) ∈ Hc := by show (0 : ℝ) ≤ (y : ℂ).im; simp
    have h1 := hc _ (hUK _ hy hyc)
    refine h1.mono_left ?_
    rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hU.mem_nhds hy))]
    exact nhdsWithin_mono _ fun z hz => hUK z hz.2 (H_sub_Hc hz.1)
  obtain ⟨G, hGd, hGe, hGr, hGs⟩ := IGBlueprint.Lib.N62_4.exists_window_reflection hU
    (fun z hz => by show R < ‖conj z‖; rw [Complex.norm_conj]; exact hz) (hd.mono hUK') (fun y hy => by
      have h1 := (Complex.continuous_im.tendsto _).comp (hcy y hy)
      rwa [hr y (hUK _ hy (by show (0 : ℝ) ≤ (y : ℂ).im; simp)) (by simp)] at h1)
  have hne : ∀ y : ℝ, (𝓝[QuantumZipper.H] (y : ℂ)).NeBot := fun y => by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨y + (ε / 2 : ℝ) * I, ?_, ?_⟩
    · show 0 < (y + (ε / 2 : ℝ) * I : ℂ).im
      simp; linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; linarith
  -- on the closed half-plane the reflected map is `φ`
  have hGφ : ∀ z ∈ U, z ∈ Hc → G z = φ z := by
    intro z hz hz'
    rcases (show 0 ≤ z.im from hz').eq_or_lt with h | h
    · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h])
      rw [e] at hz ⊢
      have := hne z.re
      have h1 : Tendsto G (𝓝[QuantumZipper.H] (z.re : ℂ)) (𝓝 (G z.re)) :=
        ((hGd.differentiableAt (hU.mem_nhds hz)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique (h1.congr' ?_) (hcy _ hz)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hz)] with w hw hw'
      exact hGe ⟨hw', hw⟩
    · exact hGe ⟨hz, h⟩
  have hsU : ∀ z ∈ U, conj z ∈ U := fun z hz => by show R < ‖conj z‖; rw [Complex.norm_conj]; exact hz
  have hpos : ∀ z ∈ U, 0 < z.im → 0 < (G z).im := fun z hz h => by
    rw [hGφ z hz (H_sub_Hc h)]; exact hu (hUK' ⟨hz, h⟩)
  have hneg : ∀ z ∈ U, z.im < 0 → (G z).im < 0 := fun z hz h => by
    have h1 := hpos _ (hsU z hz) (by rw [conj_im]; linarith)
    rw [hGs z hz, conj_im] at h1; linarith
  have hsign : ∀ z ∈ U, 0 ≤ (G z).im → 0 ≤ z.im := fun z hz h => by
    by_contra! h1; exact absurd (hneg z hz h1) (not_lt.2 h)
  have hGi : InjOn G U := by
    have up : ∀ z ∈ U, ∀ w ∈ U, 0 ≤ z.im → G z = G w → z = w := fun z hz w hw h e => by
      have h1 : 0 ≤ (G z).im := by
        rcases h.eq_or_lt with h | h
        · exact (hGr z hz h.symm).ge
        · exact (hpos z hz h).le
      have h2 : 0 ≤ w.im := hsign w hw (e ▸ h1)
      rw [hGφ z hz h, hGφ w hw h2] at e
      exact hi (hUK z hz h) (hUK w hw h2) e
    intro z hz w hw e
    rcases le_total 0 z.im with h | h
    · exact up z hz w hw h e
    · have h1 := up _ (hsU z hz) _ (hsU w hw) (by rw [conj_im]; linarith) (by rw [hGs z hz, hGs w hw, e])
      exact (starRingEnd ℂ).injective h1
  have hGl : Tendsto (fun x : ℝ => ‖G x‖) atTop atTop := by
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop R] with x hx
    rw [hGφ x (by show R < ‖(x : ℂ)‖; rw [Complex.norm_real]; exact hx.trans_le (le_abs_self x))
      (by show (0 : ℝ) ≤ (x : ℂ).im; simp)]
  obtain ⟨h1, M, h2⟩ := inj_at_infty hR hGd hGi hGl
  constructor
  · refine (h1.mono_left inf_le_left).congr' ?_
    have h3 : ∀ᶠ z : ℂ in cobounded ℂ, R < ‖z‖ := tendsto_norm_cobounded_atTop.eventually_gt_atTop _
    filter_upwards [h3.filter_mono inf_le_left, (mem_principal_self Hc : Hc ∈ 𝓟 Hc) |> mem_inf_of_right] with z hz hz'
    rw [hGφ z hz hz']
  · refine ⟨M, fun v hv hv' => ?_⟩
    by_contra! h
    obtain ⟨z, hz, rfl⟩ := h2 v h
    have h3 : z ∈ Hc := hsign z hz hv'
    rw [hGφ z hz h3] at hv
    exact (hm (hUK z hz h3)).2 hv

end CriticalFK.P439
