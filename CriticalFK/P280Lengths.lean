import CriticalFK.P280Band

/-! P280, 4: `Q3_lengths`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P280
open CriticalFK.S41
open MoT.S04C1 (wt bd)

/-- The parameters of the two beads. -/
theorem bead_cases {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (hγ : Near γ) :
    (γ < 2 ∧ 0 < wedgeDrift γ (W γ) ∧ 0 < rate γ (W γ) ∧ rate γ (W γ) ≤ 1) ∨
    (γ = 2 ∧ wedgeDrift γ (W γ) = 0 ∧ rate γ (W γ) = 0) ∨ (γ = 2 ∧ wedgeDrift γ (W γ) = 1 / 2 ∧ rate γ (W γ) = 1 / 2) := by
  have h0 := near_pos hγ
  obtain ⟨h3, h4⟩ := near_sq hγ
  rcases hγ.2.lt_or_eq with hlt | rfl
  · have h5 : γ ^ 2 < 4 := by nlinarith
    refine Or.inl ⟨hlt, ?_⟩
    rcases hW with rfl | rfl
    · refine ⟨div_pos (by linarith) h0, ?_⟩
      rw [rate_disk h0.ne']
      constructor
      · rw [sub_pos, one_lt_div (by positivity)]; exact h5
      · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
    · refine ⟨div_pos (by unfold beadWeight; linarith) h0, ?_⟩
      rw [rate_bead h0.ne']
      exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  · refine Or.inr ?_
    rcases hW with rfl | rfl
    · exact Or.inl ⟨rfl, by norm_num [wedgeDrift], rate_two_two⟩
    · refine Or.inr ⟨rfl, ?_, ?_⟩ <;> norm_num [rate, wedgeDrift, beadWeight]

theorem nu_below {γ : ℝ} (h : γ < 2) (Y : HField) : nu γ Y =
    (ENNReal.ofReal (S04.boundaryScale γ) * (ENNReal.ofReal (S04.gap γ))⁻¹) • qLen γ (latField γ Y) := by
  unfold nu lenM S04.halfLength S04.boundaryInitial S04.boundaryBelow
  rw [ite_eq_right h.ne, smul_smul, ← S04C1.qLen_eq]

theorem size_moment {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (hγ : Near γ) (s : Side) :
    ∫⁻ ω, size γ (wedgeDrift γ (W γ)) s ω ^ rate γ (W γ) ∂noise < ⊤ := by
  rcases bead_cases hW hγ with ⟨hlt, h1, h2, h3⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · have hk : ENNReal.ofReal (S04.boundaryScale γ) * (ENNReal.ofReal (S04.gap γ))⁻¹ < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (sub_pos.2 hlt)))
    have h := S04C1.bank_moment ⟨near_pos hγ, hlt⟩ h1 h2 h3 s
    have e : ∀ ω : Noise, size γ (wedgeDrift γ (W γ)) s ω ^ rate γ (W γ) =
        (ENNReal.ofReal (S04.boundaryScale γ) * (ENNReal.ofReal (S04.gap γ))⁻¹) ^ rate γ (W γ) *
          (∫⁻ x in s.ray, wt (wedgeDrift γ (W γ)) (γ / 2) ω.1 x ∂qLen γ (latField γ ω.2)) ^ rate γ (W γ) := fun ω => by
      unfold size
      rw [nu_below hlt, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ h2.le]
    simp only [e]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg h2.le hk.ne).ne]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg h2.le hk.ne) h
  · simp [h2]
  · rw [h1, h2]; exact size_half s

theorem meas_size (γ c : ℝ) (s : Side) {W : ℝ} (hc : c = wedgeDrift γ W) (hγ : Near γ) : AEMeasurable (size γ c s) noise := by
  subst hc
  refine ((measurable_len γ s).comp_aemeasurable (aem_shape γ W)).congr ?_
  filter_upwards [sample_ae hγ] with ω h
  exact len_shape s h

theorem size_fin {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (hγ : Near γ) (s : Side) :
    ∀ᵐ ω ∂noise, size γ (wedgeDrift γ (W γ)) s ω < ⊤ := by
  have gen : 0 < rate γ (W γ) → ∀ᵐ ω ∂noise, size γ (wedgeDrift γ (W γ)) s ω < ⊤ := fun h => by
    filter_upwards [ae_lt_top' ((meas_size γ _ s rfl hγ).pow_const _) (size_moment hW hγ s).ne] with ω hω
    exact (ENNReal.rpow_lt_top_iff_of_pos h).1 hω
  rcases bead_cases hW hγ with ⟨-, -, h, -⟩ | ⟨rfl, h1, -⟩ | ⟨-, -, h⟩
  · exact gen h
  · rw [h1]
    filter_upwards [perimeter_wt, (P149.untilted_limit.2.1 2 (Or.inr rfl)).2.2] with ω h2 h3
    unfold size
    rw [show (2 : ℝ) / 2 = 1 by norm_num]
    exact (setLIntegral_le_lintegral _ _).trans_lt (h2 ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top h3.2.2.2)
  · exact gen (by rw [h]; norm_num)

/-- What almost every sample satisfies. -/
structure Fine (γ W : ℝ) (ω : Noise) : Prop where
  path : S06O2.GoodTwo ω.1
  rule : Rule γ ω.2
  pos : ∀ s, 0 < len γ s (beadShape γ W ω)
  fin : ∀ s, len γ s (beadShape γ W ω) < ⊤

theorem fine_ae {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (hγ : Near γ) : ∀ᵐ ω ∂noise, Fine γ (W γ) ω := by
  filter_upwards [sample_ae hγ, size_fin hW hγ .left, size_fin hW hγ .right] with ω h h1 h2
  refine ⟨h.1, h.2, fun s => ?_, fun s => ?_⟩ <;> rw [len_shape s h]
  · exact size_pos _ s h.2
  · cases s
    · exact h1
    · exact h2

theorem len_moment {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (hγ : Near γ) (s : Side) :
    ∫⁻ ω, len γ s (beadShape γ (W γ) ω) ^ rate γ (W γ) ∂noise < ⊤ := by
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ((sample_ae hγ).mono fun ω h => ?_))) (size_moment hW hγ s)
  simp only [len_shape s h]

theorem len_setLen {γ : ℝ} (hγ : 0 < γ) {h : HField} {s : Side} (h0 : 0 < len γ s h) (h1 : len γ s h < ⊤) {l : ℝ} (hl : 0 < l) (t : Side) :
    len γ t (setLen γ s l h) = ENNReal.ofReal (l / (len γ s h).toReal) * len γ t h := by
  have hL := ENNReal.toReal_pos h0.ne' h1.ne
  unfold setLen
  rw [len_shift, show γ / 2 * (2 / γ * Real.log (l / (len γ s h).toReal)) = Real.log (l / (len γ s h).toReal) by field_simp,
    Real.exp_log (div_pos hl hL)]

theorem len_setLen_self {γ : ℝ} (hγ : 0 < γ) {h : HField} {s : Side} (h0 : 0 < len γ s h) (h1 : len γ s h < ⊤) {l : ℝ} (hl : 0 < l) :
    len γ s (setLen γ s l h) = ENNReal.ofReal l := by
  have hL := ENNReal.toReal_pos h0.ne' h1.ne
  rw [len_setLen hγ h0 h1 hl]
  conv_lhs => rw [← ENNReal.ofReal_toReal h1.ne]
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal hL.le, div_mul_cancel₀ _ hL.ne']

theorem measurable_setLen₂ (γ : ℝ) (s : Side) : Measurable fun p : HField × ℝ => setLen γ s p.2 p.1 :=
  measurable_shift₂.comp (measurable_fst.prodMk ((Real.measurable_log.comp
    (measurable_snd.div ((measurable_len γ s).comp measurable_fst).ennreal_toReal)).const_mul _))

theorem measurable_setLen (γ : ℝ) (s : Side) (l : ℝ) : Measurable (setLen γ s l) :=
  (measurable_setLen₂ γ s).comp (measurable_id.prodMk measurable_const)

/-- The constant which is added, as a function of the length. -/
theorem height_length {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L) (G : ℝ → ℝ≥0∞) :
    ∫⁻ m, G m = ∫⁻ l in Ioi 0, ENNReal.ofReal (2 / γ * l⁻¹) * G (2 / γ * Real.log (l / L)) := by
  have hd : ∀ l ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun l => 2 / γ * Real.log (l / L)) (2 / γ * l⁻¹) (Ioi 0) l := fun l hl => by
    have hl0 : l ≠ 0 := (mem_Ioi.1 hl).ne'
    have h1 := (((hasDerivAt_id l).div_const L).log (div_ne_zero hl0 hL.ne')).const_mul (2 / γ)
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    simp only [id]; field_simp
  have hinj : InjOn (fun l => 2 / γ * Real.log (l / L)) (Ioi 0) := fun a ha b hb h => by
    have h1 := mul_left_cancel₀ (by positivity : (2 / γ : ℝ) ≠ 0) h
    have h2 := Real.log_injOn_pos (div_pos (mem_Ioi.1 ha) hL) (div_pos (mem_Ioi.1 hb) hL) h1
    field_simp at h2; exact h2
  have himg : (fun l => 2 / γ * Real.log (l / L)) '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun m => ⟨L * Real.exp (γ / 2 * m), mul_pos hL (Real.exp_pos _), ?_⟩
    try simp only
    rw [mul_div_cancel_left₀ _ hL.ne', Real.log_exp]; field_simp
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj G
  rw [himg, Measure.restrict_univ] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  have : 0 < l := hl
  try simp only
  rw [abs_of_pos (by positivity)]

/-- The two powers. -/
theorem power_height {γ W l L : ℝ} (hγ : 0 < γ) (hl : 0 < l) (hL : 0 < L) :
    2 / γ * l⁻¹ * Real.exp (-wedgeDrift γ W * (2 / γ * Real.log (l / L))) = 2 / γ * l ^ (-1 - rate γ W) * L ^ rate γ W := by
  have e1 : -wedgeDrift γ W * (2 / γ * Real.log (l / L)) = Real.log L * rate γ W - Real.log l * rate γ W := by
    rw [Real.log_div hl.ne' hL.ne', rate]; field_simp; ring
  rw [e1, Real.exp_sub, ← Real.rpow_def_of_pos hL, ← Real.rpow_def_of_pos hl, show (-1 - rate γ W) = -1 + -rate γ W by ring,
    Real.rpow_add hl, Real.rpow_neg_one, Real.rpow_neg hl.le]
  ring

/-- **The measure of beads by samples.** -/
theorem lint_bead {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (hγ : Near γ) (s : Side) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂beadLaw γ (W γ) = ∫⁻ ω, (∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (2 / γ * l ^ (-1 - rate γ (W γ))) *
      (len γ s (beadShape γ (W γ) ω) ^ rate γ (W γ) * F (setLen γ s l (beadShape γ (W γ) ω)))) ∂noise := by
  have hg := near_pos hγ
  have h0 := aemeasurable_beadOf γ (W γ)
  have h1 : AEMeasurable (fun p => F (beadOf γ (wedgeDrift γ (W γ)) 2 p)) (noise.prod (S41.heightLaw (wedgeDrift γ (W γ)))) :=
    hF.comp_aemeasurable h0
  unfold beadLaw
  rw [lintegral_map' hF.aemeasurable h0, lintegral_prod _ h1]
  refine lintegral_congr_ae ((fine_ae hW hγ).mono fun ω hω => ?_)
  have hL := ENNReal.toReal_pos (hω.pos s).ne' (hω.fin s).ne
  set h := beadShape γ (W γ) ω with hh
  set L := (len γ s h).toReal with hLd
  have m1 : Measurable fun m : ℝ => F (shift h m) := hF.comp (measurable_shift₂.comp (measurable_const.prodMk measurable_id))
  have m2 : Measurable fun m : ℝ => ENNReal.ofReal (Real.exp (-wedgeDrift γ (W γ) * m)) := by fun_prop
  calc ∫⁻ m, F (beadOf γ (wedgeDrift γ (W γ)) 2 (ω, m)) ∂S41.heightLaw (wedgeDrift γ (W γ))
      = ∫⁻ m, F (shift h m) ∂S41.heightLaw (wedgeDrift γ (W γ)) := lintegral_congr fun m => by rw [bead_shift hω.path]
    _ = ∫⁻ m, ENNReal.ofReal (Real.exp (-wedgeDrift γ (W γ) * m)) * F (shift h m) :=
        lintegral_withDensity_eq_lintegral_mul _ m2 m1
    _ = _ := by
        rw [height_length hg hL]
        refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
        have hl0 : 0 < l := hl
        try simp only
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), power_height hg hl0 hL, ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_pos hL, hLd, ENNReal.ofReal_toReal (hω.fin s).ne, mul_assoc]
        rfl

theorem aem_setLen (γ W : ℝ) (s : Side) :
    AEMeasurable (fun p : Noise × ℝ => setLen γ s p.2 (beadShape γ W p.1)) (noise.prod (volume.restrict (Ioi 0))) :=
  (measurable_setLen₂ γ s).comp_aemeasurable ((aem_shape γ W).comp_fst.prodMk measurable_snd.aemeasurable)

theorem aem_len_pow (γ W : ℝ) (s : Side) (r : ℝ) : AEMeasurable (fun ω => len γ s (beadShape γ W ω) ^ r) noise :=
  ((measurable_len γ s).comp_aemeasurable (aem_shape γ W)).pow_const r

theorem aem_setLen_dens (γ W : ℝ) (s : Side) (l r : ℝ) :
    AEMeasurable (fun ω => setLen γ s l (beadShape γ W ω)) (noise.withDensity fun ω => len γ s (beadShape γ W ω) ^ r) :=
  ((measurable_setLen γ s l).comp_aemeasurable (aem_shape γ W)).mono_ac (withDensity_absolutelyContinuous _ _)

theorem lint_beadBy (γ W : ℝ) (s : Side) (l : ℝ) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂beadBy γ W s l = ENNReal.ofReal (2 / γ * l ^ (-1 - rate γ W)) *
      ∫⁻ ω, len γ s (beadShape γ W ω) ^ rate γ W * F (setLen γ s l (beadShape γ W ω)) ∂noise := by
  unfold beadBy
  rw [lintegral_smul_measure, lintegral_map' hF.aemeasurable (aem_setLen_dens γ W s l _), smul_eq_mul]
  congr 1
  exact lintegral_withDensity_eq_lintegral_mul₀ (aem_len_pow γ W s _)
    (hF.comp_aemeasurable ((measurable_setLen γ s l).comp_aemeasurable (aem_shape γ W)))

theorem Q3_lengths_of : CriticalFK.S41.Q3_lengths := by
  intro W hW γ hγ s
  have hg := near_pos hγ
  have hfine := fine_ae hW hγ
  have hmom := len_moment hW hγ s
  refine ⟨hfine.mono fun ω h => ⟨h.pos s, h.fin s⟩, (measurable_len γ s).aemeasurable, hmom, aem_setLen γ (W γ) s, fun l hl => ?_, fun F hF => ?_⟩
  · have hk : 0 < 2 / γ * l ^ (-1 - rate γ (W γ)) := by positivity
    have hd := aem_setLen_dens γ (W γ) s l (rate γ (W γ))
    have hfin : IsFiniteMeasure (noise.withDensity fun ω => len γ s (beadShape γ (W γ) ω) ^ rate γ (W γ)) := isFiniteMeasure_withDensity hmom.ne
    refine ⟨(measurable_setLen γ s l).comp_aemeasurable (aem_shape γ (W γ)), ?_, fun h0 => ?_, ?_⟩
    · unfold beadBy
      exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    · have h1 : ∫⁻ h, 1 ∂beadBy γ (W γ) s l = 0 := by rw [h0]; simp
      rw [lint_beadBy γ (W γ) s l measurable_const, mul_eq_zero] at h1
      have h2 := h1.resolve_left (ENNReal.ofReal_pos.2 hk).ne'
      simp only [mul_one] at h2
      obtain ⟨ω, h3, h4⟩ := (((lintegral_eq_zero_iff' (aem_len_pow γ (W γ) s _)).1 h2).and hfine).exists
      exact (ENNReal.rpow_pos (h4.pos s) (h4.fin s).ne).ne' h3
    · have hS : MeasurableSet {h : HField | len γ s h = ENNReal.ofReal l ∧ 0 < len γ s.opp h ∧ len γ s.opp h < ⊤} :=
        ((measurable_len γ s) (measurableSet_singleton _)).inter ((measurableSet_lt measurable_const (measurable_len γ _)).inter
          (measurableSet_lt (measurable_len γ _) measurable_const))
      unfold beadBy
      refine Measure.ae_smul_measure ((ae_map_iff hd hS).2 ?_) _
      refine (withDensity_absolutelyContinuous _ _).ae_le (hfine.mono fun ω h => ?_)
      have hL := ENNReal.toReal_pos (h.pos s).ne' (h.fin s).ne
      refine ⟨len_setLen_self hg (h.pos s) (h.fin s) hl, ?_, ?_⟩ <;> rw [len_setLen hg (h.pos s) (h.fin s) hl]
      · exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (div_pos hl hL)).ne' (h.pos _).ne'
      · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.fin _)
  · rw [lint_bead hW hγ s hF, lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun l _ => ?_
      try simp only
      rw [lint_beadBy γ (W γ) s l hF, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · have m1 : Measurable fun p : Noise × ℝ => ENNReal.ofReal (2 / γ * p.2 ^ (-1 - rate γ (W γ))) :=
        ((measurable_snd.pow_const _).const_mul _).ennreal_ofReal
      exact m1.aemeasurable.mul ((aem_len_pow γ (W γ) s _).comp_fst.mul (hF.comp_aemeasurable (aem_setLen γ (W γ) s)))

end CriticalFK.P280
