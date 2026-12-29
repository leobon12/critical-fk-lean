import CriticalFK.P129LatMom

/-! Moments of the functional: from the lateral field to the pinned field of the model. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.S04

/-- The free field of the half-plane, pinned on the unit semicircle. -/
abbrev semLaw : Measure HField := gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)
theorem sem_gauss : S03F1.IsGauss hWin (S03F1.pinKer S03F1.kerH S03F1.semi) semLaw id := (S03S2.free_pinned .half S03F1.semi_pin.1).1
instance : IsProbabilityMeasure semLaw := sem_gauss.prob

theorem exp_rpow' (c q : ℝ) (hq : 0 ≤ q) (x : ℝ≥0∞) :
    (ENNReal.ofReal (Real.exp c) * x) ^ q = ENNReal.ofReal (Real.exp (q * c)) * x ^ q := exp_rpow c q hq x

/-- A continuous random function of an expansion, on the closed half disk. -/
theorem noise_local {ι : Type} [Countable ι] (E : Expn Vb ι) (b : Bool) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Fld Vw} (hX : Measurable X) (L : LocGFF Vw (P.map X)) (H : LocGFFEdge Vw Jw (P.map X)) :
    Measurable (fun p : Ω × (ι → ℝ) => X p.1 + regular Vw (E.fn b p.2)) ∧
    LocGFF Vw ((P.prod (noise ι)).map fun p => X p.1 + regular Vw (E.fn b p.2)) ∧
    LocGFFEdge Vw Jw ((P.prod (noise ι)).map fun p => X p.1 + regular Vw (E.fn b p.2)) ∧
    LocGFF Vw ((P.prod (noise ι)).map fun p => X p.1) ∧ LocGFFEdge Vw Jw ((P.prod (noise ι)).map fun p => X p.1) := by
  classical
  have hadd : Measurable fun p : Fld Vw × Fld Vw => p.1 + p.2 := S03S2.meas_add measurable_fst measurable_snd
  have m1 : Measurable (fun p : Ω × (ι → ℝ) => X p.1 + regular Vw (E.fn b p.2)) :=
    hadd.comp ((hX.comp measurable_fst).prodMk (((E.mono Vw_le_Vb).reg_meas b).comp measurable_snd))
  have m0 : Measurable fun p : Ω × (ι → ℝ) => X p.1 := hX.comp measurable_fst
  have e0 : (P.prod (noise ι)).map (fun p => X p.1) = P.map X := by
    rw [show (fun p : Ω × (ι → ℝ) => X p.1) = X ∘ Prod.fst from rfl, ← Measure.map_map hX measurable_fst, Measure.map_fst_prod]
    simp
  have e : (fun p : Ω × (ι → ℝ) => X p.1 + regular Vw (E.fn b p.2)) =
      fun p => X p.1 + regular Vw (fun z => if z ∈ points Vb then E.fn b p.2 z else 0) := by
    funext p
    rw [S03S2.reg_congr (W := Vw) (f := E.fn b p.2) (g := fun z => if z ∈ points Vb then E.fn b p.2 z else 0)
      fun z hz => (ite_eq_left (Vw_le_Vb hz)).symm]
  have mu : ∀ z, Measurable fun p : Ω × (ι → ℝ) => if z ∈ points Vb then E.fn b p.2 z else 0 := fun z => by
    by_cases hz : z ∈ points Vb
    · simp only [hz, ite_true]; exact (E.fn_meas b hz).comp measurable_snd
    · simp only [hz, ite_false]; exact measurable_const
  have cu : ∀ p : Ω × (ι → ℝ), ContinuousOn (fun z => if z ∈ points Vb then E.fn b p.2 z else 0) (points Vw ∪ onLine Jw) := fun p =>
    ((E.fn_cont b p.2).mono Vw_Vb).congr fun z hz => ite_eq_left (Vw_Vb hz)
  refine ⟨m1, ?_, ?_, e0 ▸ L, e0 ▸ H⟩
  · rw [e]; exact S03S2.locGFF_add m0.aemeasurable mu (ae_of_all _ fun p => (cu p).mono subset_union_left) (e0 ▸ L)
  · rw [e]; exact S03S2.locGFFEdge_add Vw_flat.1 m0.aemeasurable mu (ae_of_all _ cu) (e0 ▸ H)

/-- **From the semicircle pin to the pin of the model.** -/
theorem sem_moment {θ q : ℝ} (hq : 0 ≤ q) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ γ ∈ Ioc (0 : ℝ) 2, 0 ≤ alpha γ θ →
    ∫⁻ k, tS γ θ (S03F1.comp Vw Complex.exp k) ^ q ∂semLaw ≤ C * ∫⁻ h, tS γ θ (restrictField Vw h) ^ q ∂pinnedLaw := by
  obtain ⟨ι, _, E, hE⟩ := dK_expn
  refine ⟨fac E.a (q * ((1 + θ) * xi0)), fac_ne_top E.nonneg E.summ _, fun γ hγ hα => ?_⟩
  have hP := P128.pinned_gauss.prob
  have hV : Vw ≤ (⊤ : Window) := fun _ _ => mem_univ _
  have hr := Lib.N2_3R.measurable_restrictField hV
  have hc := S03F1.measurable_comp exp_conf
  have g1 := S03F3.comp_gauss (K' := fun z w => S03F1.pinKer S03F1.kerH S03F1.semi (Complex.exp z) (Complex.exp w)) exp_conf
    (fun _ _ _ _ _ _ _ => rfl) sem_gauss
  have g2 := P128.pinned_gauss.restrict hV
  obtain ⟨L1, E1⟩ := exp_local (μ := semLaw) (S03S2.loc_pinned .half S03F1.semi_pin.1) (S03S2.edge_pinned S03F1.semi_pin.1 _)
  obtain ⟨L2, E2⟩ := pinned_Vw
  obtain ⟨a1, a2, a3, a4, a5⟩ := noise_local E false hc L1 E1
  obtain ⟨b1, b2, b3, b4, b5⟩ := noise_local E true hr L2 E2
  have hfc : ∀ (b : Bool) (x : ι → ℝ), ContinuousOn (E.fn b x) (points Vw ∪ onLine Jw) := fun b x => (E.fn_cont b x).mono Vw_Vb
  have hfb : ∀ (b : Bool) (x : ι → ℝ), ∀ z ∈ points Vw ∪ onLine Jw, |E.fn b x z| ≤ tot E.a x := fun b x z hz => E.fn_abs b x (Vw_Vb hz)
  have l1 : ∀ᵐ p ∂semLaw.prod (noise ι), tS γ θ (S03F1.comp Vw Complex.exp p.1) ≤
      ENNReal.ofReal (Real.exp ((1 + θ) * xi0 * tot E.a p.2)) * tS γ θ (S03F1.comp Vw Complex.exp p.1 + regular Vw (E.fn false p.2)) :=
    tS_change (f := fun p z => -E.fn false p.2 z) (hc.comp measurable_fst) a1 a4 a2 a3
      (ae_of_all _ fun p => ⟨(hfc _ _).neg, reg_cancel _ ((hfc _ _).mono subset_union_left)⟩)
      (ae_of_all _ fun p z hz => by rw [abs_neg]; exact hfb _ _ z hz) hγ hα
  have l2 : ∀ᵐ p ∂pinnedLaw.prod (noise ι), tS γ θ (restrictField Vw p.1 + regular Vw (E.fn true p.2)) ≤
      ENNReal.ofReal (Real.exp ((1 + θ) * xi0 * tot E.a p.2)) * tS γ θ (restrictField Vw p.1) :=
    tS_change (f := fun p z => E.fn true p.2 z) b1 (hr.comp measurable_fst) b2 b4 b5
      (ae_of_all _ fun p => ⟨hfc _ _, rfl⟩) (ae_of_all _ fun p z hz => hfb _ _ z hz) hγ hα
  have pm : IsProbabilityMeasure ((semLaw.prod (noise ι)).map fun p => S03F1.comp Vw Complex.exp p.1 + regular Vw (E.fn false p.2)) :=
    (Measure.isProbabilityMeasure_map_iff a1.aemeasurable).2 inferInstance
  have m3 : AEMeasurable (tS γ θ) ((semLaw.prod (noise ι)).map fun p => S03F1.comp Vw Complex.exp p.1 + regular Vw (E.fn false p.2)) :=
    aem_tS (g := id) measurable_id (by rw [Measure.map_id]; exact a2) γ θ
  exact transfer (E.mono Vw_le_Vb) g1 g2 (ker_mono ker_pinned Vw_half)
    (fun z hz w hw h => by rw [kernel_exp hz hw h, Expn.mono_ker, hE z (Vw_le_Vb hz) w (Vw_le_Vb hw)]) (T := tS γ θ) hq
    (aem_tS hc L1 γ θ) (aem_tS hr L2 γ θ) m3 l1 l2

/-! ### The radial part -/

instance : IsProbabilityMeasure (S03F3.radLaw 2) := (S03F3.radLaw_spec zero_le_two).1

/-- The size of a path on the observed interval. -/
def sz (w : C(ℝ, ℝ)) : ℝ := ‖w.restrict (Icc (-2 : ℝ) 3)‖

theorem sz_meas : Measurable sz := (continuous_norm.comp (ContinuousMap.continuous_restrict _)).measurable

theorem sz_le (w : C(ℝ, ℝ)) {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 3) : |w x| ≤ sz w :=
  (w.restrict (Icc (-2 : ℝ) 3)).norm_coe_le_norm ⟨x, hx⟩

theorem Vw_re {z : ℂ} (hz : z ∈ points Vw ∪ onLine Jw) : z.re ∈ Icc (-2 : ℝ) 3 := by
  have h1 : dist z ((1 / 2 : ℝ) : ℂ) < 19 / 10 := Vw_Vb hz
  rw [dist_eq_norm] at h1
  have := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)
  rw [Complex.sub_re, Complex.ofReal_re] at this
  constructor <;> linarith [this.1, this.2]

/-- **From the lateral field to the semicircle pin.** -/
theorem lat_moment {θ q : ℝ} (hθ : 0 ≤ θ) (hq : 0 ≤ q) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ γ ∈ Ioc (0 : ℝ) 2, 0 ≤ alpha γ θ →
    ∫⁻ h, tS γ θ (S03F1.comp Vw Complex.exp h) ^ q ∂latLaw ≤ C * ∫⁻ k, tS γ θ (S03F1.comp Vw Complex.exp k) ^ q ∂semLaw := by
  set c : ℝ := -(q * ((1 + θ) * xi0))
  have mw : Measurable fun w : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (c * sz w)) := (Real.measurable_exp.comp (sz_meas.const_mul c)).ennreal_ofReal
  set A := ∫⁻ w, ENNReal.ofReal (Real.exp (c * sz w)) ∂S03F3.radLaw 2 with hA
  have hA0 : A ≠ 0 := by
    rw [hA, Ne, lintegral_eq_zero_iff mw]
    intro h
    obtain ⟨x, hx⟩ := h.exists
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hx
  refine ⟨A⁻¹, ENNReal.inv_ne_top.2 hA0, fun γ hγ hα => ?_⟩
  have hc := S03F1.measurable_comp exp_conf
  obtain ⟨L1, E1⟩ := exp_local (μ := semLaw) (S03S2.loc_pinned .half S03F1.semi_pin.1) (S03S2.edge_pinned S03F1.semi_pin.1 _)
  obtain ⟨L2, E2⟩ := exp_local (μ := latLaw) S03S2.loc_latH S03S2.edge_latH
  obtain ⟨R, mR, hR⟩ := S03F3.radial_half
  obtain ⟨⟨h1, h2⟩, -⟩ := hR sem_gauss
  simp only [id] at h1 h2
  have hadd : Measurable fun p : HField × HField => p.1 + p.2 := S03S2.meas_add measurable_fst measurable_snd
  have ma : Measurable fun p : C(ℝ, ℝ) × HField => p.2 + S03F3.radFld hWin p.1 :=
    hadd.comp (measurable_snd.prodMk (S03TW.meas_radFld.comp measurable_fst))
  set Y : C(ℝ, ℝ) × HField → Fld Vw := fun p => S03F1.comp Vw Complex.exp (p.2 + S03F3.radFld hWin p.1) with hY
  have mY : Measurable Y := hc.comp ma
  have eY : ((S03F3.radLaw 2).prod latLaw).map Y = semLaw.map (S03F1.comp Vw Complex.exp) := by
    rw [← h2, AEMeasurable.map_map_of_aemeasurable mY.aemeasurable h1]
    congr 1
    funext k
    show S03F1.comp Vw Complex.exp (k - S03F3.radFld hWin (R k) + S03F3.radFld hWin (R k)) = _
    rw [sub_add_cancel]
  have mX : Measurable fun p : C(ℝ, ℝ) × HField => S03F1.comp Vw Complex.exp p.2 := hc.comp measurable_snd
  have eX : ((S03F3.radLaw 2).prod latLaw).map (fun p => S03F1.comp Vw Complex.exp p.2) = latLaw.map (S03F1.comp Vw Complex.exp) := by
    rw [show (fun p : C(ℝ, ℝ) × HField => S03F1.comp Vw Complex.exp p.2) = S03F1.comp Vw Complex.exp ∘ Prod.snd from rfl,
      ← Measure.map_map hc measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have cw : ∀ w : C(ℝ, ℝ), Continuous fun z : ℂ => w z.re := fun w => w.continuous.comp Complex.continuous_re
  have hXY : ∀ p : C(ℝ, ℝ) × HField, S03F1.comp Vw Complex.exp p.2 = Y p + regular Vw fun z => -p.1 z.re := fun p => by
    have e : Y p = S03F1.comp Vw Complex.exp p.2 + regular Vw fun z => p.1 z.re := by
      rw [hY]
      show S03F1.comp Vw Complex.exp (p.2 + regular hWin fun z => p.1 (Real.log ‖z‖)) = _
      rw [S03S2.comp_add exp_conf _ ((S03S2.log_cont p.1).mono fun z hz => S03S2.half_nz hz)]
      congr 2
      funext z
      rw [Complex.norm_exp, Real.log_exp]
    rw [e]
    exact reg_cancel _ (cw p.1).continuousOn
  have key := tS_change (P := (S03F3.radLaw 2).prod latLaw) (X := fun p => S03F1.comp Vw Complex.exp p.2) (Y := Y) (f := fun p z => -p.1 z.re)
    (S := fun p => sz p.1) (θ := θ) mX mY (eX ▸ L2) (eY ▸ L1) (eY ▸ E1) (ae_of_all _ fun p => ⟨(cw p.1).neg.continuousOn, hXY p⟩)
    (ae_of_all _ fun p z hz => by rw [abs_neg]; exact sz_le p.1 (Vw_re hz)) hγ hα
  have mT := aem_tS hc L2 γ θ
  have main : A * ∫⁻ h, tS γ θ (S03F1.comp Vw Complex.exp h) ^ q ∂latLaw ≤ ∫⁻ k, tS γ θ (S03F1.comp Vw Complex.exp k) ^ q ∂semLaw := by
    rw [hA, ← lintegral_prod_mul mw.aemeasurable (mT.pow_const q)]
    calc _ ≤ ∫⁻ p, tS γ θ (Y p) ^ q ∂(S03F3.radLaw 2).prod latLaw := by
          refine lintegral_mono_ae ?_
          filter_upwards [key] with p hp
          have := ENNReal.rpow_le_rpow hp hq
          rw [exp_rpow _ _ hq] at this
          calc _ ≤ ENNReal.ofReal (Real.exp (c * sz p.1)) * (ENNReal.ofReal (Real.exp (q * ((1 + θ) * xi0 * sz p.1))) * tS γ θ (Y p) ^ q) :=
                mul_le_mul_right this _
            _ = _ := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
                  show c * sz p.1 + q * ((1 + θ) * xi0 * sz p.1) = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ = ∫⁻ g, tS γ θ g ^ q ∂((S03F3.radLaw 2).prod latLaw).map Y := by
          have pm : IsProbabilityMeasure (((S03F3.radLaw 2).prod latLaw).map Y) := (Measure.isProbabilityMeasure_map_iff mY.aemeasurable).2 inferInstance
          have : AEMeasurable (tS γ θ) (((S03F3.radLaw 2).prod latLaw).map Y) :=
            aem_tS (g := id) measurable_id (by rw [Measure.map_id, eY]; exact L1) γ θ
          exact (lintegral_map' (this.pow_const q) mY.aemeasurable).symm
      _ = _ := by
          rw [eY]
          have pm : IsProbabilityMeasure (semLaw.map (S03F1.comp Vw Complex.exp)) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
          have : AEMeasurable (tS γ θ) (semLaw.map (S03F1.comp Vw Complex.exp)) :=
            aem_tS (g := id) measurable_id (by rw [Measure.map_id]; exact L1) γ θ
          exact lintegral_map' (this.pow_const q) hc.aemeasurable
  have hAt : A ≠ ⊤ := by
    have hx := gamma0_spec.2.2.1.le
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun w => ?_).trans (by rw [lintegral_one, measure_univ]))
    show _ ≤ (1 : ℝ≥0∞)
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
    have h1 : 0 ≤ q * ((1 + θ) * xi0) := by positivity
    have h2 : 0 ≤ sz w := norm_nonneg _
    show -(q * ((1 + θ) * xi0)) * sz w ≤ 0
    nlinarith [mul_nonneg h1 h2]
  calc _ = A⁻¹ * (A * ∫⁻ h, tS γ θ (S03F1.comp Vw Complex.exp h) ^ q ∂latLaw) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hA0 hAt, one_mul]
    _ ≤ _ := mul_le_mul_right main _

end CriticalFK.P129
