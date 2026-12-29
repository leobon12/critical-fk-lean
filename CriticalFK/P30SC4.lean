import CriticalFK.P30Arcs

/-! P30: `scF (exp(2iθ))`, `0 < θ < π/2`, is a homeomorphism of the closed disc onto the closed
rectangle with half sides `scA θ`, `scB θ`; the four arcs go to the four sides. -/

noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate
namespace CriticalFK.P30

def scA (θ : ℝ) : ℝ := (scF (cis (2 * θ)) 1).re
def scB (θ : ℝ) : ℝ := (scF (cis (2 * θ)) I).im

theorem cis_pi_sub (θ : ℝ) : cis (Real.pi - θ) = -cis (-θ) := by
  apply Complex.ext
  · rw [neg_re, cis_re, cis_re, Real.cos_pi_sub, Real.cos_neg]
  · rw [neg_im, cis_im, cis_im, Real.sin_pi_sub, Real.sin_neg, neg_neg]

section
variable {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2)
include h0 h1

theorem par_ne : cis (2 * θ) ≠ conj (cis (2 * θ)) := by
  intro h
  have := congrArg Complex.im h
  rw [conj_im, cis_im] at this
  have h2 : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith

theorem scA_pos : 0 < scA θ := by
  have hc := norm_cis (2 * θ)
  have hi := integrable_scF hc (par_ne h0 h1) (z := 1) (by simp)
  have : scA θ = ∫ t in (0 : ℝ)..1, ((1 : ℂ) * den (cis (2 * θ)) ((t : ℂ) * 1)).re :=
    ((reCLM.intervalIntegral_comp_comm hi).symm)
  rw [this]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ⟨reCLM.integrable_comp hi.1, reCLM.integrable_comp hi.2⟩ (fun t ht => ?_) one_pos
  have h2 := (norm_smul_lt (z := 1) (by simp) ht.1.le ht.2).2
  rw [one_mul]
  exact den_re_pos hc h2.le (ne_one_of_norm_lt hc h2) (ne_one_of_norm_lt (by simpa using hc) h2)

theorem scB_pos : 0 < scB θ := by
  have hc := norm_cis (2 * θ)
  have hi := integrable_scF hc (par_ne h0 h1) (z := I) (by simp)
  have : scB θ = ∫ t in (0 : ℝ)..1, (I * den (cis (2 * θ)) ((t : ℂ) * I)).im :=
    ((imCLM.intervalIntegral_comp_comm hi).symm)
  rw [this]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ⟨imCLM.integrable_comp hi.1, imCLM.integrable_comp hi.2⟩ (fun t ht => ?_) one_pos
  have h2 := (norm_smul_lt (z := I) (by simp) ht.1.le ht.2).2
  have := den_re_pos hc h2.le (ne_one_of_norm_lt hc h2) (ne_one_of_norm_lt (by simpa using hc) h2)
  simpa using this

theorem contF : ContinuousOn (scF (cis (2 * θ))) (Metric.closedBall 0 1) :=
  continuousOn_scF (norm_cis _) (par_ne h0 h1)

theorem cont_cisF : Continuous fun t : ℝ => scF (cis (2 * θ)) (cis t) :=
  (contF h0 h1).comp_continuous continuous_cis fun t => by simp [norm_cis]

/-- The real part is constant on the closed right arc. -/
theorem re_right {t : ℝ} (ht : t ∈ Icc (-θ) θ) : (scF (cis (2 * θ)) (cis t)).re = scA θ := by
  have hopen : ∀ s ∈ Ioo (-θ) θ, (scF (cis (2 * θ)) (cis s)).re = scA θ := by
    intro s hs
    have sg : ∀ u ∈ Ioo (-θ) θ, Real.sin (u + θ) * Real.sin (u - θ) < 0 := fun u hu =>
      mul_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2]))
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hu.2]) (by linarith [hu.1]))
    have key : ∀ a b, a ≤ b → Icc a b ⊆ Ioo (-θ) θ →
        (scF (cis (2 * θ)) (cis a)).re = (scF (cis (2 * θ)) (cis b)).re := fun a b hab hsub =>
      const_on_arc (norm_cis _) (par_ne h0 h1) reCLM hab
        (fun u hu => ne_one_of_sin (sg u (hsub hu)).ne) fun u hu =>
        re_zero_of_sq_neg (r := 1 / (4 * (Real.sin (u + θ) * Real.sin (u - θ))))
          (div_neg_of_pos_of_neg one_pos (by linarith [sg u (hsub hu)]))
          (speed_sq (sg u (hsub hu)).ne)
    have e : scA θ = (scF (cis (2 * θ)) (cis 0)).re := by rw [cis_zero]; rfl
    rw [e]
    rcases le_total s 0 with h | h
    · exact key s 0 h fun u hu => ⟨hs.1.trans_le hu.1, hu.2.trans_lt h0⟩
    · exact (key 0 s h fun u hu => ⟨(by linarith : -θ < 0).trans_le hu.1, hu.2.trans_lt hs.2⟩).symm
  have hcl : t ∈ closure (Ioo (-θ) θ) := by rwa [closure_Ioo (by linarith)]
  exact closure_minimal (s := Ioo (-θ) θ) hopen
    (isClosed_eq (continuous_re.comp (cont_cisF h0 h1)) continuous_const) hcl

/-- The imaginary part is constant on the closed upper arc. -/
theorem im_top {t : ℝ} (ht : t ∈ Icc θ (Real.pi - θ)) :
    (scF (cis (2 * θ)) (cis t)).im = scB θ := by
  have hopen : ∀ s ∈ Ioo θ (Real.pi - θ), (scF (cis (2 * θ)) (cis s)).im = scB θ := by
    intro s hs
    have sg : ∀ u ∈ Ioo θ (Real.pi - θ), 0 < Real.sin (u + θ) * Real.sin (u - θ) := fun u hu =>
      mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2]))
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2]))
    have key : ∀ a b, a ≤ b → Icc a b ⊆ Ioo θ (Real.pi - θ) →
        (scF (cis (2 * θ)) (cis a)).im = (scF (cis (2 * θ)) (cis b)).im := fun a b hab hsub =>
      const_on_arc (norm_cis _) (par_ne h0 h1) imCLM hab
        (fun u hu => ne_one_of_sin (sg u (hsub hu)).ne') fun u hu =>
        im_zero_of_sq_pos (r := 1 / (4 * (Real.sin (u + θ) * Real.sin (u - θ))))
          (div_pos one_pos (by linarith [sg u (hsub hu)]))
          (speed_sq (sg u (hsub hu)).ne')
    have e1 : cis (Real.pi / 2) = I := by
      rw [cis]; push_cast; exact exp_pi_div_two_mul_I
    have e : scB θ = (scF (cis (2 * θ)) (cis (Real.pi / 2))).im := by rw [e1]; rfl
    rw [e]
    rcases le_total s (Real.pi / 2) with h | h
    · exact key s _ h fun u hu => ⟨hs.1.trans_le hu.1, hu.2.trans_lt (by linarith)⟩
    · exact (key _ s h fun u hu => ⟨h1.trans_le hu.1, hu.2.trans_lt hs.2⟩).symm
  have hcl : t ∈ closure (Ioo θ (Real.pi - θ)) := by rwa [closure_Ioo (by linarith)]
  exact closure_minimal (s := Ioo θ (Real.pi - θ)) hopen
    (isClosed_eq (continuous_im.comp (cont_cisF h0 h1)) continuous_const) hcl

theorem F_corner : scF (cis (2 * θ)) (cis θ) = ⟨scA θ, scB θ⟩ :=
  Complex.ext (re_right h0 h1 ⟨by linarith, le_rfl⟩) (im_top h0 h1 ⟨le_rfl, by linarith⟩)

theorem F_corner' : scF (cis (2 * θ)) (cis (-θ)) = ⟨scA θ, -scB θ⟩ := by
  rw [← conj_cis, scF_conj (norm_cis _) (norm_cis _).le, F_corner h0 h1]; rfl

theorem F_corner'' : scF (cis (2 * θ)) (cis (Real.pi - θ)) = ⟨-scA θ, scB θ⟩ := by
  have : cis (Real.pi - θ) = -cis (-θ) := cis_pi_sub θ
  rw [this, scF_neg, F_corner' h0 h1]
  apply Complex.ext <;> simp

omit h0 h1 in
/-- A continuous injective real function on an interval stays between its end values. -/
theorem mem_of_inj {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) (hf : f a ≤ f b) : f '' Icc a b = Icc (f a) (f b) := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    rcases hc.strictMonoOn_of_injOn_Icc' hab hi with h | h
    · exact ⟨h.monotoneOn (left_mem_Icc.2 hab) ht ht.1, h.monotoneOn ht (right_mem_Icc.2 hab) ht.2⟩
    · have : f b ≤ f a := h.antitoneOn (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
      have h2 : f a = f b := le_antisymm hf this
      have h3 := hi (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) h2
      have : t = a := le_antisymm (ht.2.trans h3.ge) ht.1
      rw [this]; exact ⟨le_rfl, hf⟩
  · exact intermediate_value_Icc hab hc

theorem cis_inj {s t : ℝ} (hs : s ∈ Icc (-(Real.pi / 2)) (Real.pi - θ))
    (ht : t ∈ Icc (-(Real.pi / 2)) (Real.pi - θ)) (h : cis s = cis t) : s = t := by
  rw [← arg_cis (t := s) (by linarith [hs.1, Real.pi_pos]) (by linarith [hs.2]), h,
    arg_cis (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2])]

theorem image_right : (fun t => (scF (cis (2 * θ)) (cis t)).im) '' Icc (-θ) θ =
    Icc (-scB θ) (scB θ) := by
  have h := mem_of_inj (f := fun t => (scF (cis (2 * θ)) (cis t)).im) (a := -θ) (b := θ)
    (by linarith) (continuous_im.comp (cont_cisF h0 h1)).continuousOn (fun s hs t ht e => ?_) ?_
  · simpa only [F_corner h0 h1, F_corner' h0 h1] using h
  · refine cis_inj h0 h1 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
    refine injOn_scF (norm_cis _) (par_ne h0 h1) (by simp [norm_cis]) (by simp [norm_cis]) ?_
    exact Complex.ext ((re_right h0 h1 hs).trans (re_right h0 h1 ht).symm) e
  · simp only [F_corner h0 h1, F_corner' h0 h1]; linarith [scB_pos h0 h1]

theorem image_top : (fun t => -(scF (cis (2 * θ)) (cis t)).re) '' Icc θ (Real.pi - θ) =
    Icc (-scA θ) (scA θ) := by
  have h := mem_of_inj (f := fun t => -(scF (cis (2 * θ)) (cis t)).re) (a := θ)
    (b := Real.pi - θ)
    (by linarith) (continuous_re.comp (cont_cisF h0 h1)).neg.continuousOn
    (fun s hs t ht e => ?_) ?_
  · simpa only [F_corner h0 h1, F_corner'' h0 h1, neg_neg] using h
  · refine cis_inj h0 h1 ⟨by linarith [hs.1], hs.2⟩ ⟨by linarith [ht.1], ht.2⟩ ?_
    refine injOn_scF (norm_cis _) (par_ne h0 h1) (by simp [norm_cis]) (by simp [norm_cis]) ?_
    exact Complex.ext (neg_injective e) ((im_top h0 h1 hs).trans (im_top h0 h1 ht).symm)
  · simp only [F_corner h0 h1, F_corner'' h0 h1]; linarith [scA_pos h0 h1]

end
end CriticalFK.P30
