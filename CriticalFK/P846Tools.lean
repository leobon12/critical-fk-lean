import CriticalFK.P604Defs
import CriticalFK.P604Harm
import CriticalFK.P43Cylinder
import CriticalFK.P98FreeArea
import MoT.S03S2H
import MoT.S08K

/-! P846, tools: the area of a field after a bounded continuous addition; the bands away from the circle. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P846
open MoT MoT.S03A5 MoT.Sk03 CriticalFK.S49 CriticalFK.P603 CriticalFK.P604

abbrev nC (γ : ℝ) {U : Window} (h : Fld U) (S : Set ℂ) : ℝ≥0∞ := S01.normalizedChaos γ h S

theorem measurable_nC (γ : ℝ) (U : Window) {S : Set ℂ} (hS : MeasurableSet S) : Measurable fun h : Fld U => nC γ h S :=
  ((Measure.measurable_coe hS).comp (S03A2M.area_borel γ U).1).const_mul _

/-- The area is a limit: a Borel event. -/
def LimA (γ : ℝ) {U : Window} (h : Fld U) : Prop := QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)

theorem measurableSet_lim (γ : ℝ) (U : Window) : MeasurableSet {h : Fld U | LimA γ h} := (S03A2M.area_borel γ U).2

/-- The rule for continuous additions needs only the limit. -/
theorem lim_add {γ : ℝ} {U : Window} {h : Fld U} (H : LimA γ h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    LimA γ (h + regular U u) ∧ qArea γ (h + regular U u) = (qArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z)) := by
  have h1 : S03A2.Vg (points U) (areaSeq γ (h + regular U u))
      ((qArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z))) :=
    S03A2.Rep.weyl (S03A2.areaS_fits γ U) (S03A2.area_u hu) (S03A2.area_rep γ h) (S03A2.area_rep γ _) H
  have he := S03A2.qArea_unique h1
  exact ⟨by unfold LimA; rw [he]; exact h1, he⟩

theorem nC_points {U : Window} (γ : ℝ) (h : Fld U) (S : Set ℂ) : nC γ h S = nC γ h (S ∩ points U) :=
  congrArg (fun x => (ENNReal.ofReal (2 * (2 - γ)))⁻¹ * x) (P98.area_points γ h S)

theorem nC_add_le {γ : ℝ} (hγ : 0 ≤ γ) {U : Window} {h : Fld U} (H : LimA γ h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) {S : Set ℂ}
    (hS : MeasurableSet S) {a : ℝ} (ha : ∀ z ∈ S, z ∈ points U → u z ≤ a) : nC γ (h + regular U u) S ≤ ex (γ * a) * nC γ h S := by
  rw [nC_points γ (h + regular U u), nC_points γ h]
  have h1 : qArea γ (h + regular U u) (S ∩ points U) ≤ ex (γ * a) * qArea γ h (S ∩ points U) := by
    rw [(lim_add H hu).2]
    exact S03A6B.dens_le (hS.inter U.isOpen.measurableSet) fun z hz => ex_mono (mul_le_mul_of_nonneg_left (ha z hz.1 hz.2) hγ)
  calc _ ≤ (ENNReal.ofReal (2 * (2 - γ)))⁻¹ * (ex (γ * a) * qArea γ h (S ∩ points U)) := mul_le_mul_right h1 _
    _ = _ := mul_left_comm _ _ _

theorem nC_le_add {γ : ℝ} (hγ : 0 ≤ γ) {U : Window} {h : Fld U} (H : LimA γ h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) {S : Set ℂ}
    (hS : MeasurableSet S) {a : ℝ} (ha : ∀ z ∈ S, z ∈ points U → -a ≤ u z) : nC γ h S ≤ ex (γ * a) * nC γ (h + regular U u) S := by
  have h1 := nC_add_le hγ (lim_add H hu).1 (u := fun z => -u z) hu.neg hS (a := a) fun z hz hz' => by linarith [ha z hz hz']
  have e : h + regular U u + regular U (fun z => -u z) = h := by
    rw [S03S2.reg_neg (S03S2.loc_cont hu), add_neg_cancel_right]
  rwa [e] at h1

theorem nC_shift {γ : ℝ} {U : Window} {h : Fld U} (H : LimA γ h) (u : ℝ) (S : Set ℂ) :
    nC γ (shift h u) S = ex (γ * u) * nC γ h S := by
  have h1 : qArea γ (shift h u) = ex (γ * u) • qArea γ h :=
    ((lim_add H (u := fun _ => u) continuousOn_const).2).trans (withDensity_const _)
  show _ * qArea γ (shift h u) S = _
  rw [h1, Measure.smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

theorem Q_eq (γ : ℝ) : ST2.QGamma γ = Q γ := rfl

theorem gQ_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : 0 ≤ Q γ ∧ γ * Q γ ≤ 4 := by
  refine ⟨by unfold Q QuantumZipper.Qc; have := hγ.1; positivity, ?_⟩
  have h : γ * Q γ = 2 + γ ^ 2 / 2 := by unfold Q QuantumZipper.Qc; have := hγ.1.ne'; field_simp
  rw [h]; nlinarith [hγ.1, hγ.2]

theorem p_le_del : pWin ≤ deletedPlane := fun _ hu => S08K.mem_del.2 (p_ne hu)

theorem measurable_reg_const {Ω : Type} [MeasurableSpace Ω] (r : PField) : Measurable fun _ : Ω => r := measurable_const

theorem measurable_charged (γ : ℝ) : Measurable (charged γ) := S03S2.meas_add measurable_id measurable_const

theorem cont_Ql (γ : ℝ) : ContinuousOn (fun u : ℂ => -(Q γ * Real.log ‖u‖)) (points pWin) := (cont_logp.const_mul _).neg

/-! ## Bands away from the circle -/

theorem lat_good {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ p ∂latSampleLaw, AreaGood γ (restrictField deletedPlane p.1) := by
  have hg : ∀ᵐ h ∂S01.lateralLaw, AreaGood γ (restrictField deletedPlane h) :=
    ae_of_ae_map S03A6B.meas_rest.aemeasurable (S03A9A.area_good hγ S03A6B.loc_latD)
  exact Measure.quasiMeasurePreserving_fst.ae hg

theorem latp_good {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ p ∂latSampleLaw, AreaGood γ (restrictField pWin p.1) := by
  have h1 : S01.lateralLaw.map (restrictField pWin) = S03A6B.latD.map (restrictField pWin) := by
    unfold S03A6B.latD
    rw [Measure.map_map (Lib.N2_3R.measurable_restrictField p_le_del) S03A6B.meas_rest]
    exact congrArg (fun f => Measure.map f S01.lateralLaw) (funext fun h => (S03S2.rest_rest p_le_del le_top h).symm)
  have hg : ∀ᵐ h ∂S01.lateralLaw, AreaGood γ (restrictField pWin h) := by
    refine ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable (S03A9A.area_good hγ ?_)
    rw [h1]
    exact S03S2.loc_rest p_le_del S03A6B.loc_latD
  exact Measure.quasiMeasurePreserving_fst.ae hg

/-- The lateral field of the disk is good on the sample space. -/
theorem latG_good {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ p ∂latSampleLaw, AreaGood γ (latG p) :=
  (latp_good hγ).mono fun p hp => (S03A2M.area_add hγ hp (cont_harm_p p.2)).1

theorem lat_lim {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ G ∂halfLat, LimA γ G := by
  rw [← latG_law]
  exact (ae_map_iff measurable_latG.aemeasurable (measurableSet_lim γ pWin)).2 ((latG_good hγ).mono fun _ h => h.lim)

theorem measurableSet_band (s : ℝ) : MeasurableSet (band s) := by
  have h1 : Measurable fun u : ℂ => -Real.log ‖u‖ := (Real.measurable_log.comp measurable_norm).neg
  exact (measurableSet_singleton (0 : ℂ)).compl.inter ((measurableSet_lt measurable_norm measurable_const).inter
    ((measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)))

theorem measurableSet_disc (r : ℝ) : MeasurableSet {u : ℂ | ‖u‖ ≤ r} := measurableSet_le measurable_norm measurable_const

/-- One sample: the area of the band is at most the one of the lateral field of the plane, times the exponential of the harmonic part. -/
theorem band_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (n k : ℕ) {p : LatSample} (H : AreaGood γ (restrictField deletedPlane p.1)) :
    nC γ (charged γ (latG p)) (band k ∩ {u | ‖u‖ ≤ rad n}) ≤
      ex (2 * (absSum (bnd (rad n)) p.2).toReal) *
        S01.cylinderChaos γ (restrictField deletedPlane p.1) (S01.cylinderSlab ((-(k + 1 : ℤ) : ℤ)) ((-(k + 1 : ℤ) : ℤ) + 1)) := by
  set S := (absSum (bnd (rad n)) p.2).toReal
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hS := (measurableSet_band k).inter (measurableSet_disc (rad n))
  set X : S01.CylinderField := restrictField deletedPlane p.1
  have cl' : ContinuousOn (fun u : ℂ => Q γ * Real.log ‖u‖) (points deletedPlane) :=
    (continuous_norm.continuousOn.log fun _ hu => norm_ne_zero_iff.2 (S08K.mem_del.1 hu)).const_mul _
  have cl : ContinuousOn (fun u : ℂ => -(Q γ * Real.log ‖u‖)) (points deletedPlane) := cl'.neg
  have eX : S01.chargedCylinder (ST2.QGamma γ) X = X + regular deletedPlane fun u => -(Q γ * Real.log ‖u‖) := by
    rw [S03S2.reg_neg (S03S2.loc_cont cl'), ← sub_eq_add_neg]; rfl
  have HX := (S03A2M.area_add hγ H cl).1
  rw [← eX] at HX
  obtain ⟨r1, r2⟩ := S03A4.area_restrict p_le_del HX.lim
  have e : charged γ (latG p) = restrictField pWin (S01.chargedCylinder (ST2.QGamma γ) X) + regular pWin (harm p.2) := by
    rw [eX, S03S2.rest_add p_le_del, S03S2.rest_reg p_le_del (S03S2.loc_cont cl), S03S2.rest_rest p_le_del le_top]
    exact add_right_comm _ _ _
  rw [e]
  refine (nC_add_le hγ.1.le r1 (cont_harm_p p.2) hS (a := S) fun z hz _ => (le_abs_self _).trans (harm_le p.2 hz.2)).trans ?_
  refine mul_le_mul' (ex_mono (mul_le_mul_of_nonneg_right hγ.2.le hS0)) ?_
  refine mul_le_mul_right ?_ _
  rw [r2]
  refine (Measure.restrict_apply_le _ _).trans (measure_mono fun z hz => ⟨hz.1.1, ?_, ?_⟩)
  · push_cast; linarith [hz.1.2.2.2]
  · push_cast; linarith [hz.1.2.2.1]

theorem inner (hL : S01.L2_4) : ∃ s γ₀ : ℝ, 0 < s ∧ s ≤ 1 ∧ γ₀ ∈ Ico (0 : ℝ) 2 ∧ ∀ n : ℕ, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2, ∀ k : ℕ,
    ∫⁻ G, nC γ (charged γ G) (band k ∩ {u | ‖u‖ ≤ rad n}) ^ s ∂halfLat ≤ C := by
  obtain ⟨γ₀, h0, s, hs, C, -, h⟩ := hL
  have h00 : 0 ≤ γ₀ := (Real.sqrt_nonneg 2).trans h0.1.le
  refine ⟨s, γ₀, hs.1, hs.2.le, ⟨h00, h0.2⟩, fun n => ⟨(∫⁻ ξ, ex (2 * s * (absSum (bnd (rad n)) ξ).toReal) ∂coefLaw) * ENNReal.ofReal C,
    ENNReal.mul_lt_top (absSum_exp (bnd_nonneg (rad_mem n).1.le) (sum_bnd (rad_mem n)) (by linarith [hs.1])) ENNReal.ofReal_lt_top, fun γ hγ k => ?_⟩⟩
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨h00.trans_lt hγ.1, hγ.2⟩
  have hS := (measurableSet_band k).inter (measurableSet_disc (rad n))
  have hm : Measurable fun G : PField => nC γ (charged γ G) (band k ∩ {u | ‖u‖ ≤ rad n}) ^ s :=
    ((measurable_nC γ pWin hS).comp (measurable_charged γ)).pow_const s
  rw [← latG_law, lintegral_map hm measurable_latG]
  let T : Set ℂ := S01.cylinderSlab ((-(k + 1 : ℤ) : ℤ)) ((-(k + 1 : ℤ) : ℤ) + 1)
  let g : PlaneField → ℝ≥0∞ := fun Y => S01.cylinderChaos γ (restrictField deletedPlane Y) T ^ s
  have hT : MeasurableSet T := by
    have h1 : Measurable fun u : ℂ => Real.log ‖u‖ := Real.measurable_log.comp measurable_norm
    exact (measurableSet_singleton (0 : ℂ)).compl.inter (h1 measurableSet_Icc)
  have hg : Measurable g :=
    ((measurable_nC γ deletedPlane hT).comp (f := fun Y : PlaneField => S01.chargedCylinder (ST2.QGamma γ) (restrictField deletedPlane Y)) (by
      simp only [S01.chargedCylinder, sub_eq_add_neg]
      exact S03S2.meas_add S03A6B.meas_rest measurable_const)).pow_const s
  have hg1 : ∫⁻ Y, g Y ∂gaussField ⊤ latC ≤ ENNReal.ofReal C := by
    have h1 := (h γ hγ).2 (-(k + 1 : ℤ))
    have h2 : MeasurePreserving (fun ω : S01.ShapeSample => ω.2.2) S01.shapeLaw S01.lateralLaw :=
      (measurePreserving_snd (μ := S01.vectorWiener) (ν := S01.lateralLaw)).comp measurePreserving_snd
    exact (h2.lintegral_comp hg).symm.trans_le h1
  have me : Measurable fun ξ : Coef => ex (2 * s * (absSum (bnd (rad n)) ξ).toReal) :=
    measurable_ex.comp ((measurable_absSum _).ennreal_toReal.const_mul _)
  calc _ ≤ ∫⁻ p, g p.1 * ex (2 * s * (absSum (bnd (rad n)) p.2).toReal) ∂latSampleLaw := by
        refine lintegral_mono_ae ((lat_good hγ').mono fun p hp => ?_)
        refine (ENNReal.rpow_le_rpow (band_le hγ' n k hp) hs.1.le).trans (le_of_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs.1.le, ex_rpow, mul_comm]
        congr 2; ring
    _ = (∫⁻ Y, g Y ∂gaussField ⊤ latC) * ∫⁻ ξ, ex (2 * s * (absSum (bnd (rad n)) ξ).toReal) ∂coefLaw :=
        lintegral_prod_mul hg.aemeasurable me.aemeasurable
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_right hg1 _

end CriticalFK.P846
