import CriticalFK.P158Step
import CriticalFK.P156Kernel

/-! One step of the raw pair over a mesh cell, with weights equal to one for small
increments. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P158
open F04

/-- The weight of an increment, equal to one up to size `r`. -/
def wt (r h : ℝ) : ℝ := phi ((max (|h| - r) 0) ^ 2)

lemma wt_cont (r : ℝ) : Continuous (wt r) :=
  phi_cont.comp_continuous (by fun_prop) fun h => mem_Ici.2 (sq_nonneg _)

lemma wt_le (r h : ℝ) : wt r h ≤ 1 := phi_le_one (sq_nonneg _)
lemma wt_pos (r h : ℝ) : 0 < wt r h := phi_pos (sq_nonneg _)
lemma wt_one {r h : ℝ} (hh : |h| ≤ r) : wt r h = 1 := by
  unfold wt; rw [max_eq_right (by linarith)]; simp [phi_zero]

lemma wt_ge {r : ℝ} (hr : 0 ≤ r) (h : ℝ) {s : ℝ} (hs : h ^ 2 ≤ s) : phi s ≤ wt r h := by
  refine phi_anti (sq_nonneg _) (le_trans ?_ hs)
  rw [← sq_abs h]
  have : max (|h| - r) 0 ≤ |h| := max_le (by linarith) (abs_nonneg h)
  gcongr; 

/-- The error density. -/
def eD (r θ h : ℝ) : ℝ := (wt r h - phi (h ^ 2 + θ ^ 2)) / (h ^ 2 + θ ^ 2)

/-- The bound for it. -/
def gb (C u : ℝ) : ℝ := if u ≤ 1 then C * u ^ (-(1 / 2) : ℝ) else u ^ (-2 : ℝ)

lemma int_abs {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) : Integrable fun h : ℝ => g |h| := by
  have hk := (integrable_indicator_iff measurableSet_Ioi).2 hg
  refine (hk.add hk.comp_neg).congr ?_
  have hne : ∀ᵐ h : ℝ, h ≠ 0 := by simp [ae_iff]
  filter_upwards [hne] with h hh
  simp only [Pi.add_apply, indicator, mem_Ioi]
  rcases lt_or_gt_of_ne hh with h1 | h1
  · simp [h1, h1.not_gt, abs_of_neg h1]
  · simp [h1, h1.not_gt, abs_of_pos h1]

lemma gb_int (C : ℝ) : Integrable fun h : ℝ => gb C |h| := by
  refine int_abs (g := gb C) ?_
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun u : ℝ => C * u ^ (-(1 / 2) : ℝ)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul C
    exact h.congr_fun (fun u hu => by simp only [gb, ite_eq_left hu.2]) measurableSet_Ioc
  · exact (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos).congr_fun
      (fun u hu => by simp only [gb, ite_eq_right (not_le.2 (mem_Ioi.1 hu))]) measurableSet_Ioi

lemma eD_nonneg {r θ : ℝ} (hr : 0 ≤ r) (h : ℝ) : 0 ≤ eD r θ h :=
  div_nonneg (sub_nonneg.2 (wt_ge hr h (by nlinarith [sq_nonneg θ]))) (by positivity)

lemma eD_cont (r : ℝ) {θ : ℝ} (hθ : 0 < θ) : Continuous (eD r θ) :=
  ((wt_cont r).sub (phi_cont.comp_continuous (by fun_prop) fun h => by
    simp only [mem_Ici]; positivity)).div (by fun_prop) fun h => (sq_pos hθ h).ne'

lemma eD_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ r θ, 0 < θ → ∀ h, h ≠ 0 → eD r θ h ≤ gb C |h| := by
  obtain ⟨C, hC0, hC⟩ := phi_near
  refine ⟨C, hC0, fun r θ hθ h hh => ?_⟩
  have ha : 0 < |h| := abs_pos.2 hh
  have hs := sq_pos hθ h
  have e1 : eD r θ h ≤ (1 - phi (h ^ 2 + θ ^ 2)) / (h ^ 2 + θ ^ 2) := by
    unfold eD; gcongr; exact wt_le r h
  refine e1.trans ?_
  unfold gb; split_ifs with h1
  · calc _ ≤ C * (h ^ 2 + θ ^ 2) ^ (3 / 4 : ℝ) / (h ^ 2 + θ ^ 2) := by gcongr; exact hC _ hs.le
      _ = C * (h ^ 2 + θ ^ 2) ^ (-(1 / 4) : ℝ) := by
          rw [mul_div_assoc, ← Real.rpow_sub_one hs.ne']; norm_num
      _ ≤ C * (|h| ^ 2) ^ (-(1 / 4) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hC0
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
          rw [sq_abs]; nlinarith [sq_nonneg θ]
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  · calc _ ≤ 1 / (|h| ^ 2) := by
          rw [sq_abs]
          have := phi_pos hs.le
          have h2 : 0 < h ^ 2 := by positivity
          refine div_le_div₀ zero_le_one (by linarith) h2 (by nlinarith [sq_nonneg θ])
      _ = _ := by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast, one_div]

lemma ae_ne : ∀ᵐ h : ℝ, h ≠ 0 := by
  simp [ae_iff]

lemma eD_int {r θ : ℝ} (hr : 0 ≤ r) (hθ : 0 < θ) : Integrable (eD r θ) := by
  obtain ⟨C, -, hC⟩ := eD_bound
  refine (gb_int C).mono' (eD_cont r hθ).aestronglyMeasurable ?_
  filter_upwards [ae_ne] with h hh
  rw [Real.norm_of_nonneg (eD_nonneg hr h)]; exact hC r θ hθ h hh

/-- The total error is small. -/
theorem eD_small {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ r θ, 0 < r → r < ρ → 0 < θ → θ < ρ →
    ∫ h, eD r θ h < ε := by
  obtain ⟨C, -, hC⟩ := eD_bound
  have key : Tendsto (fun p : ℝ × ℝ => ∫ h, eD p.1 p.2 h) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    have hp : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, 0 < p.1 ∧ 0 < p.2 :=
      (eventually_mem_nhdsWithin.prod_mk eventually_mem_nhdsWithin)
    have h1 : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have h2 : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    refine tendsto_integral_filter_of_dominated_convergence (fun h => gb C |h|) ?_ ?_ (gb_int C) ?_
    · filter_upwards [hp] with p hp using (eD_cont _ hp.2).aestronglyMeasurable
    · filter_upwards [hp] with p hp
      filter_upwards [ae_ne] with h hh
      rw [Real.norm_of_nonneg (eD_nonneg hp.1.le h)]; exact hC _ _ hp.2 h hh
    · filter_upwards [ae_ne] with h hh
      have hh2 : 0 < h ^ 2 := by positivity
      have a1 : Tendsto (fun p : ℝ × ℝ => (max (|h| - p.1) 0) ^ 2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (h ^ 2)) := by
        have := ((h1.const_sub |h|).max (tendsto_const_nhds (x := (0 : ℝ)))).pow 2
        simpa using this
      have a2 : Tendsto (fun p : ℝ × ℝ => h ^ 2 + p.2 ^ 2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (h ^ 2)) := by
        simpa using (h2.pow 2).const_add (h ^ 2)
      have hc : ContinuousAt phi (h ^ 2) := phi_cont.continuousAt (Ici_mem_nhds hh2)
      have := ((hc.tendsto.comp a1).sub (hc.tendsto.comp a2)).div a2 hh2.ne'
      rw [sub_self, zero_div] at this
      exact this
  rw [integral_zero] at key
  obtain ⟨pa, ha, pb, hb, h⟩ := Filter.eventually_prod_iff.1 (key.eventually_lt_const hε)
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ha
  obtain ⟨v, hv, hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hb
  exact ⟨min u v, lt_min hu hv, fun r θ a b c d =>
    h (hu' ⟨a, b.trans_le (min_le_left _ _)⟩) (hv' ⟨c, d.trans_le (min_le_right _ _)⟩)⟩

/-! ### One mesh step -/

/-- The scale. -/
abbrev sc (δ : ℝ≥0) : ℝ := Real.pi / 2 * δ

lemma sc_pos {δ : ℝ≥0} (hδ : 0 < δ) : 0 < sc δ := by
  have : (0 : ℝ) < δ := hδ
  unfold sc; positivity

lemma dens_q {δ : ℝ≥0} (hδ : 0 < δ) (h : ℝ) :
    cauchyPDFReal 0 (cauchyTimeScale δ) h * phi (h ^ 2 + (sc δ) ^ 2) = q (sc δ) h := by
  rw [cauchy_density, phi_eq (sq_pos (sc_pos hδ) h)]
  have := sq_pos (sc_pos hδ) h
  unfold q qb sc at *; field_simp

lemma mu_dens {δ : ℝ≥0} (hδ : 0 < δ) : P156.mu δ = volume.withDensity
    (fun h => ENNReal.ofReal (cauchyPDFReal 0 (cauchyTimeScale δ) h)) :=
  cauchyMeasure_of_scale_ne_zero 0 (SmallBall.scale_ne_zero hδ)

lemma pdf_nn (δ : ℝ≥0) (h : ℝ) : 0 ≤ cauchyPDFReal 0 (cauchyTimeScale δ) h := by
  rw [cauchy_density]; positivity

lemma pdf_meas (δ : ℝ≥0) : Measurable fun h => ENNReal.ofReal (cauchyPDFReal 0 (cauchyTimeScale δ) h) := by
  simp only [cauchy_density]; fun_prop

lemma mu_err {δ : ℝ≥0} (hδ : 0 < δ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ h, ENNReal.ofReal (wt r h - phi (h ^ 2 + (sc δ) ^ 2)) ∂P156.mu δ =
      ENNReal.ofReal (δ / 2 * ∫ h, eD r (sc δ) h) := by
  have hc : Measurable fun h => ENNReal.ofReal (wt r h - phi (h ^ 2 + (sc δ) ^ 2)) :=
    ((wt_cont r).sub (phi_cont.comp_continuous (by fun_prop) fun h => by
      simp only [mem_Ici]; positivity)).measurable.ennreal_ofReal
  have h0 := lintegral_withDensity_eq_lintegral_mul volume (pdf_meas δ) hc
  rw [mu_dens hδ, h0, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((eD_int hr (sc_pos hδ)).const_mul _)
      (.of_forall fun h => mul_nonneg (by positivity) (eD_nonneg hr h))]
  refine lintegral_congr fun h => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (pdf_nn δ h), cauchy_density]
  congr 1
  have := sq_pos (sc_pos hδ) h
  unfold eD sc at *; field_simp

/-- Increments which keep the point in the open quadrant. -/
def qd (x y : ℝ) : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioi (-x) ∩ Prod.snd ⁻¹' Ioi (-y)

lemma mqd (x y : ℝ) : MeasurableSet (qd x y) :=
  (measurable_fst measurableSet_Ioi).inter (measurable_snd measurableSet_Ioi)

lemma main_part {δ : ℝ≥0} (hδ : 0 < δ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ∫⁻ ξ in qd x y, ENNReal.ofReal (phi (ξ.1 ^ 2 + (sc δ) ^ 2) * phi (ξ.2 ^ 2 + (sc δ) ^ 2) *
      Gt t (x + y + ξ.1 + ξ.2)) ∂P156.mu2 δ =
      ENNReal.ofReal (∫ h in qd x y, Q2 (sc δ) t (x + y) h ∂(volume.prod volume)) := by
  have hc : ∀ i : ℝ × ℝ → ℝ, Continuous i → Continuous fun h => phi (i h ^ 2 + (sc δ) ^ 2) := fun i hi =>
    phi_cont.comp_continuous (by fun_prop) fun h => by simp only [mem_Ici]; positivity
  have hm : Measurable fun ξ : ℝ × ℝ => ENNReal.ofReal (phi (ξ.1 ^ 2 + (sc δ) ^ 2) *
      phi (ξ.2 ^ 2 + (sc δ) ^ 2) * Gt t (x + y + ξ.1 + ξ.2)) :=
    (((hc _ continuous_fst).mul (hc _ continuous_snd)).mul
      ((Gt_cont ht).comp (by fun_prop))).measurable.ennreal_ofReal
  have hd : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (cauchyPDFReal 0 (cauchyTimeScale δ) z.1) *
      ENNReal.ofReal (cauchyPDFReal 0 (cauchyTimeScale δ) z.2) :=
    ((pdf_meas δ).comp measurable_fst).mul ((pdf_meas δ).comp measurable_snd)
  have h0 := setLIntegral_withDensity_eq_setLIntegral_mul (volume.prod volume) hd hm (mqd x y)
  rw [show P156.mu2 δ = (volume.prod volume).withDensity fun z : ℝ × ℝ =>
      ENNReal.ofReal (cauchyPDFReal 0 (cauchyTimeScale δ) z.1) *
      ENNReal.ofReal (cauchyPDFReal 0 (cauchyTimeScale δ) z.2) by
    rw [← prod_withDensity (pdf_meas δ) (pdf_meas δ), ← mu_dens hδ], h0,
    ofReal_integral_eq_lintegral_ofReal (Q2_int (sc_pos hδ) ht _).integrableOn
      (.of_forall fun h => Q2_nonneg (sc_pos hδ) ht _ h)]
  refine lintegral_congr fun h => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (pdf_nn δ _), ← ENNReal.ofReal_mul (mul_nonneg (pdf_nn δ _) (pdf_nn δ _)),
    Q2, ← dens_q hδ, ← dens_q hδ]
  congr 1; ring

/-- The error of one step per unit time. -/
def er (t η η' r : ℝ) (δ : ℝ≥0) : ℝ :=
  (∫ h, eD r (sc δ) h) / t ^ 2 + 16 * Real.pi * t / η ^ 4 + δ / (4 * t ^ 2 * η' ^ 2)

theorem one_step {δ : ℝ≥0} (hδ : 0 < δ) {t η η' r x y : ℝ} (ht : 0 < t) (hst : sc δ ≤ t)
    (hr : 0 ≤ r) (hη' : 0 < η') (hx : η' ≤ x) (hy : η' ≤ y) (hη : 0 < η) (hS : η ≤ x + y) :
    ∫⁻ ξ in qd x y, ENNReal.ofReal (wt r ξ.1 * wt r ξ.2 * Gt t (x + y + ξ.1 + ξ.2)) ∂P156.mu2 δ ≤
      ENNReal.ofReal (Gt t (x + y) + δ * er t η η' r δ) := by
  set θ := sc δ with hθe
  have hθ : 0 < θ := sc_pos hδ
  have hx0 := hη'.trans_le hx; have hy0 := hη'.trans_le hy
  have hd : (0 : ℝ) < δ := hδ
  have hcφ : Continuous fun h : ℝ => phi (h ^ 2 + θ ^ 2) :=
    phi_cont.comp_continuous (by fun_prop) fun h => by simp only [mem_Ici]; positivity
  have hcE : Continuous fun h : ℝ => wt r h - phi (h ^ 2 + θ ^ 2) := (wt_cont r).sub hcφ
  have hE0 : ∀ h : ℝ, 0 ≤ wt r h - phi (h ^ 2 + θ ^ 2) := fun h =>
    sub_nonneg.2 (wt_ge hr h (by nlinarith [sq_nonneg θ]))
  have hD0 : 0 ≤ ∫ h, eD r θ h := integral_nonneg fun h => eD_nonneg hr h
  have pt : ∀ ξ : ℝ × ℝ, ENNReal.ofReal (wt r ξ.1 * wt r ξ.2 * Gt t (x + y + ξ.1 + ξ.2)) ≤
      ENNReal.ofReal (phi (ξ.1 ^ 2 + θ ^ 2) * phi (ξ.2 ^ 2 + θ ^ 2) * Gt t (x + y + ξ.1 + ξ.2)) +
        ENNReal.ofReal (1 / t ^ 2) * (ENNReal.ofReal (wt r ξ.1 - phi (ξ.1 ^ 2 + θ ^ 2)) +
          ENNReal.ofReal (wt r ξ.2 - phi (ξ.2 ^ 2 + θ ^ 2))) := by
    intro ξ
    have a0 := phi_pos (sq_pos hθ ξ.1).le; have b0 := phi_pos (sq_pos hθ ξ.2).le
    have a1 := phi_le_one (sq_pos hθ ξ.1).le
    have g0 := (Gt_pos ht (x + y + ξ.1 + ξ.2)).le; have g1 := Gt_le ht (x + y + ξ.1 + ξ.2)
    rw [← ENNReal.ofReal_add (hE0 _) (hE0 _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (add_nonneg (hE0 _) (hE0 _)))]
    refine ENNReal.ofReal_le_ofReal ?_
    have w1 := wt_le r ξ.2; have w0 := (wt_pos r ξ.2).le
    have e1 := hE0 ξ.1; have e2 := hE0 ξ.2
    set A := wt r ξ.1; set B := wt r ξ.2; set a := phi (ξ.1 ^ 2 + θ ^ 2)
    set b := phi (ξ.2 ^ 2 + θ ^ 2); set G := Gt t (x + y + ξ.1 + ξ.2)
    have h1 : A * B - a * b ≤ (A - a) + (B - b) := by nlinarith
    have h2 : (A * B - a * b) * G ≤ ((A - a) + (B - b)) * (1 / t ^ 2) :=
      (mul_le_mul_of_nonneg_right h1 g0).trans (mul_le_mul_of_nonneg_left g1 (add_nonneg e1 e2))
    nlinarith
  have hprob : IsProbabilityMeasure (P156.mu δ) := inferInstance
  have m1 := hcE.measurable.ennreal_ofReal
  have m2 : Measurable fun ξ : ℝ × ℝ => ENNReal.ofReal (wt r ξ.1 - phi (ξ.1 ^ 2 + θ ^ 2)) :=
    m1.comp measurable_fst
  have m3 : Measurable fun ξ : ℝ × ℝ => ENNReal.ofReal (wt r ξ.1 - phi (ξ.1 ^ 2 + θ ^ 2)) +
      ENNReal.ofReal (wt r ξ.2 - phi (ξ.2 ^ 2 + θ ^ 2)) := m2.add (m1.comp measurable_snd)
  have m4 : Measurable fun ξ : ℝ × ℝ => ENNReal.ofReal (1 / t ^ 2) *
      (ENNReal.ofReal (wt r ξ.1 - phi (ξ.1 ^ 2 + θ ^ 2)) +
        ENNReal.ofReal (wt r ξ.2 - phi (ξ.2 ^ 2 + θ ^ 2))) := m3.const_mul _
  calc _ ≤ ∫⁻ ξ in qd x y, _ ∂P156.mu2 δ := lintegral_mono pt
    _ ≤ ENNReal.ofReal (∫ h in qd x y, Q2 θ t (x + y) h ∂(volume.prod volume)) +
        ENNReal.ofReal (1 / t ^ 2) * (ENNReal.ofReal (δ / 2 * ∫ h, eD r θ h) +
          ENNReal.ofReal (δ / 2 * ∫ h, eD r θ h)) := by
        rw [lintegral_add_right _ m4, main_part hδ ht]
        gcongr
        refine (setLIntegral_le_lintegral _ _).trans ?_
        rw [lintegral_const_mul _ m3, lintegral_add_left m2]
        have f1 := (measurePreserving_fst (μ := P156.mu δ) (ν := P156.mu δ)).lintegral_comp m1
        have f2 := (measurePreserving_snd (μ := P156.mu δ) (ν := P156.mu δ)).lintegral_comp m1
        rw [f1, f2, mu_err hδ hr]
    _ = ENNReal.ofReal ((∫ h in qd x y, Q2 θ t (x + y) h ∂(volume.prod volume)) +
          δ * ((∫ h, eD r θ h) / t ^ 2)) := by
        have n0 : 0 ≤ ∫ h in qd x y, Q2 θ t (x + y) h ∂(volume.prod volume) :=
          integral_nonneg fun h => Q2_nonneg hθ ht _ h
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add n0 (by positivity)]
        congr 2; ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hQ := quad_le hθ ht hx0 hy0
        have b1 : 2 * θ / t * (4 * (θ + t) ^ 2 / (x + y) ^ 4) ≤ δ * (16 * Real.pi * t / η ^ 4) := by
          calc _ ≤ 2 * θ / t * (4 * (t + t) ^ 2 / η ^ 4) := by gcongr
            _ = _ := by rw [hθe]; unfold sc; field_simp; ring
        have b2 : 1 / t ^ 2 * (θ / (Real.pi * x) * (θ / (Real.pi * y))) ≤
            δ * (δ / (4 * t ^ 2 * η' ^ 2)) := by
          calc _ ≤ 1 / t ^ 2 * (θ / (Real.pi * η') * (θ / (Real.pi * η'))) := by gcongr
            _ = _ := by rw [hθe]; unfold sc; field_simp; ring
        unfold er
        change (∫ h in qd x y, Q2 θ t (x + y) h ∂(volume.prod volume)) + _ ≤ _
        have hQ' : (∫ h in qd x y, Q2 θ t (x + y) h ∂(volume.prod volume)) ≤ _ := hQ
        linarith

end CriticalFK.P158
