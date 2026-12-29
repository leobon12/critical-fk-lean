import CriticalFK.P2009Thin

/-! P2009: LENGTH AND AREA for an injective map of an open plane set which leaves out a thin set, holomorphic on the part `U` and antiholomorphic on the part `U'`: round every point there is a circle of small
radius such that every connected compact set over the circle has a small image (`short_level`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real
namespace CriticalFK.P2009
open ST3 IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N74_1Area IGBlueprint.Lib.N74_1Sph

/-- The fundamental theorem off a countable set, as a bound. -/
theorem jump_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] {f : ℝ → E} {J : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {s : Set ℝ} (hs : s.Countable)
    (hd : ∀ θ ∈ Icc a b, θ ∉ s → ∃ d, HasDerivAt f d θ ∧ ‖d‖ₑ ≤ c * J θ) (hJ : ∫⁻ θ in Icc a b, J θ < ⊤) :
    ‖f b - f a‖ₑ ≤ c * ∫⁻ θ in Icc a b, J θ := by
  have hb : ∫⁻ θ in Icc a b, ‖deriv f θ‖ₑ ≤ c * ∫⁻ θ in Icc a b, J θ := by
    rw [← lintegral_const_mul' _ _ hc]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hs.measure_zero volume))] with θ h1 h2
    obtain ⟨d, h3, h4⟩ := hd θ h1 h2
    rwa [h3.deriv]
  have hI : IntegrableOn (deriv f) (Icc a b) :=
    ⟨(aestronglyMeasurable_deriv f _), hb.trans_lt (ENNReal.mul_lt_top hc.lt_top hJ)⟩
  have h1 := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f (deriv f) hab hs hf
    (fun θ hθ => by
      obtain ⟨d, h3, -⟩ := hd θ (Ioo_subset_Icc_self hθ.1) hθ.2
      rwa [h3.deriv]) ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hI)
  rw [← h1, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact (enorm_integral_le_lintegral_enorm _).trans hb

def J0 (G : ℂ → ℂ) (U : Set ℂ) (ζ : ℂ) (r θ : ℝ) : ℝ≥0∞ := wt G U (pz ζ r θ) * ENNReal.ofReal r

theorem J0_le {G : ℂ → ℂ} {U : Set ℂ} {ζ : ℂ} {r a b : ℝ} (hθ : Icc a b ⊆ Icc (-π) π) :
    ∫⁻ x in Icc a b, J0 G U ζ r x ≤ ell (wt G U) ζ r := by
  calc ∫⁻ x in Icc a b, J0 G U ζ r x ≤ ∫⁻ x in Icc (-π) π, J0 G U ζ r x := lintegral_mono_set hθ
    _ = ell (wt G U) ζ r := by rw [ell, setLIntegral_congr Ioo_ae_eq_Icc.symm]; rfl

theorem G_deriv {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hG : DifferentiableOn ℂ G U) {ζ : ℂ} {r θ : ℝ} (hr : 0 ≤ r) (h4 : pz ζ r θ ∈ U) :
    ∃ H' : ℂ, HasDerivAt (fun t => G (pz ζ r t)) H' θ ∧
      ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal (c * ‖H'‖ / (‖G (pz ζ r θ)‖ ^ 2 + 1)) = ENNReal.ofReal c * J0 G U ζ r θ := by
  refine ⟨deriv G (pz ζ r θ) * ((r : ℂ) * (-Real.sin θ + Real.cos θ * Complex.I)),
    ((hG.differentiableAt (hU.mem_nhds h4)).hasDerivAt).comp θ (hasDerivAt_pz ζ r θ), fun c hc => ?_⟩
  have hn : ‖deriv G (pz ζ r θ) * ((r : ℂ) * (-Real.sin θ + Real.cos θ * Complex.I))‖ = ‖deriv G (pz ζ r θ)‖ * r := by
    rw [norm_mul, norm_deriv_pz, abs_of_nonneg hr]
  simp only [J0, wt, indicator_of_mem h4, sw]
  rw [← ENNReal.ofReal_mul (show 0 ≤ ‖deriv G (pz ζ r θ)‖ / (1 + ‖G (pz ζ r θ)‖ ^ 2) by positivity), ← ENNReal.ofReal_mul hc, hn]
  congr 1
  rw [add_comm (‖G (pz ζ r θ)‖ ^ 2) 1]; ring

theorem fst_deriv {H : ℝ → ℂ} {H' : ℂ} {θ : ℝ} (h : HasDerivAt H H' θ) :
    ∃ d, HasDerivAt (fun t => (vec (pt (H t))).fst) d θ ∧ ‖d‖ₑ ≤ ENNReal.ofReal (6 * ‖H'‖ / (‖H θ‖ ^ 2 + 1)) := by
  obtain ⟨p', h6, h7⟩ := hasDerivAt_P h
  exact ⟨p', h6, by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h7⟩

theorem snd_deriv {H : ℝ → ℂ} {H' : ℂ} {θ : ℝ} (h : HasDerivAt H H' θ) :
    ∃ d, HasDerivAt (fun t => (vec (pt (H t))).snd) d θ ∧ ‖d‖ₑ ≤ ENNReal.ofReal (2 * ‖H'‖ / (‖H θ‖ ^ 2 + 1)) := by
  obtain ⟨c', h6, h7⟩ := hasDerivAt_cf h
  refine ⟨-c', h6.const_sub 1, ?_⟩
  rw [enorm_neg, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (cf_deriv_le h7).1

theorem pair_norm_le (x y : WithLp 2 (ℂ × ℝ)) : ‖x - y‖ ≤ ‖x.fst - y.fst‖ + ‖x.snd - y.snd‖ := by
  rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_left (by positivity), WithLp.sub_fst, WithLp.sub_snd]
  nlinarith [norm_nonneg (x.fst - y.fst), norm_nonneg (x.snd - y.snd)]

section Arc
variable {G : ℂ → ℂ} {U U' : Set ℂ} {ζ : ℂ} {r a b : ℝ} {f : ℝ → Sph} {s : Set ℝ}

/-- The conjugate map. -/
def bar (G : ℂ → ℂ) (z : ℂ) : ℂ := star (G z)

/-- The two weights together. -/
def L2 (G : ℂ → ℂ) (U U' : Set ℂ) (ζ : ℂ) (r : ℝ) : ℝ≥0∞ := ell (wt G U) ζ r + ell (wt (bar G) U') ζ r

theorem J2_le (hU : IsOpen U) (hG : DifferentiableOn ℂ G U) (hθ : Icc a b ⊆ Icc (-π) π) :
    ∫⁻ x in Icc a b, (J0 G U ζ r x + J0 (bar G) U' ζ r x) ≤ L2 G U U' ζ r := by
  have hm : Measurable (J0 G U ζ r) := ((measurable_wt hU hG).comp (continuous_pz' ζ r).measurable).mul_const _
  rw [lintegral_add_left hm]
  exact add_le_add (J0_le hθ) (J0_le hθ)

theorem G_deriv2 (hU : IsOpen U) (hG : DifferentiableOn ℂ G U) (hU' : IsOpen U') (hG' : DifferentiableOn ℂ (bar G) U') {θ : ℝ} (hr : 0 ≤ r)
    (h4 : pz ζ r θ ∈ U ∪ U') : ∃ H' : ℂ, HasDerivAt (fun t => G (pz ζ r t)) H' θ ∧
      ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal (c * ‖H'‖ / (‖G (pz ζ r θ)‖ ^ 2 + 1)) ≤ ENNReal.ofReal c * (J0 G U ζ r θ + J0 (bar G) U' ζ r θ) := by
  rcases h4 with h4 | h4
  · obtain ⟨H', h1, h2⟩ := G_deriv hU hG hr h4
    exact ⟨H', h1, fun c hc => (h2 c hc).trans_le (mul_le_mul_right le_self_add _)⟩
  · obtain ⟨H', h1, h2⟩ := G_deriv hU' hG' hr h4
    refine ⟨star H', ?_, fun c hc => ?_⟩
    · have := h1.star
      refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
      exact (star_star _).symm
    · have h3 := h2 c hc
      rw [norm_star]
      rw [bar, norm_star] at h3
      exact h3.trans_le (mul_le_mul_right le_add_self _)

theorem f_near (hU : IsOpen U) (hfG : ∀ θ ∈ Icc a b, pz ζ r θ ∈ U → f θ = pt (G (pz ζ r θ))) {θ : ℝ} (h3 : θ ∈ Ioo a b) (h4 : pz ζ r θ ∈ U) :
    ∀ᶠ t in 𝓝 θ, f t = pt (G (pz ζ r t)) := by
  filter_upwards [Ioo_mem_nhds h3.1 h3.2, (continuous_pz' ζ r).continuousAt.preimage_mem_nhds (hU.mem_nhds h4)] with t h5 h6
  exact hfG t (Ioo_subset_Icc_self h5) h6

theorem arc_part {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] (V : Sph → E)
    (hV : Continuous V) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ {H : ℝ → ℂ} {H' : ℂ} {θ : ℝ}, HasDerivAt H H' θ → ∃ d, HasDerivAt (fun t => V (pt (H t))) d θ ∧ ‖d‖ₑ ≤ ENNReal.ofReal (c * ‖H'‖ / (‖H θ‖ ^ 2 + 1)))
    (hU : IsOpen U) (hG : DifferentiableOn ℂ G U) (hU' : IsOpen U') (hG' : DifferentiableOn ℂ (bar G) U') (hr : 0 ≤ r) (hab : a ≤ b)
    (hθ : Icc a b ⊆ Icc (-π) π) (hf : ContinuousOn f (Icc a b)) (hs : s.Countable)
    (hin : ∀ θ ∈ Icc a b, θ ∉ s → θ ∈ Ioo a b ∧ pz ζ r θ ∈ U ∪ U') (hfG : ∀ θ ∈ Icc a b, pz ζ r θ ∈ U ∪ U' → f θ = pt (G (pz ζ r θ)))
    (hfin : L2 G U U' ζ r < ⊤) : ‖V (f b) - V (f a)‖ₑ ≤ ENNReal.ofReal c * L2 G U U' ζ r := by
  refine (jump_le (f := fun t => V (f t)) (J := fun θ => J0 G U ζ r θ + J0 (bar G) U' ζ r θ) (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top hab
    (hV.comp_continuousOn hf) hs (fun θ h1 h2 => ?_) ((J2_le hU hG hθ).trans_lt hfin)).trans (mul_le_mul_right (J2_le hU hG hθ) _)
  obtain ⟨h3, h4⟩ := hin θ h1 h2
  obtain ⟨H', h5, h6⟩ := G_deriv2 hU hG hU' hG' hr h4
  obtain ⟨d, h7, h8⟩ := hd h5
  exact ⟨d, h7.congr_of_eventuallyEq ((f_near (hU.union hU') hfG h3 h4).mono fun t ht => congrArg V ht), h8.trans (h6 c hc)⟩

/-- The image of an arc of a circle: the map may be unknown over a countable set. -/
theorem arc_short (hU : IsOpen U) (hG : DifferentiableOn ℂ G U) (hU' : IsOpen U') (hG' : DifferentiableOn ℂ (bar G) U') (hr : 0 ≤ r) (hab : a ≤ b)
    (hθ : Icc a b ⊆ Icc (-π) π) (hf : ContinuousOn f (Icc a b)) (hs : s.Countable)
    (hin : ∀ θ ∈ Icc a b, θ ∉ s → θ ∈ Ioo a b ∧ pz ζ r θ ∈ U ∪ U') (hfG : ∀ θ ∈ Icc a b, pz ζ r θ ∈ U ∪ U' → f θ = pt (G (pz ζ r θ)))
    (hfin : L2 G U U' ζ r < ⊤) : ENNReal.ofReal (2 * sarg (f b) (f a)) ≤ 8 * L2 G U U' ζ r := by
  have hP := arc_part (fun x => (vec x).fst) ((WithLp.prod_continuous_ofLp _ _ _).fst.comp vec_continuous) (c := 6) (by norm_num)
    fst_deriv hU hG hU' hG' hr hab hθ hf hs hin hfG hfin
  have hC := arc_part (fun x => (vec x).snd) ((WithLp.prod_continuous_ofLp _ _ _).snd.comp vec_continuous) (c := 2) (by norm_num)
    snd_deriv hU hG hU' hG' hr hab hθ hf hs hin hfG hfin
  rw [← norm_vec_sub]
  refine (ENNReal.ofReal_le_ofReal (pair_norm_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
  refine (add_le_add hP hC).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
end Arc

end CriticalFK.P2009
#print axioms CriticalFK.P2009.arc_short
