import CriticalFK.P603Slab

/-! P603, the mean of the length on the circle is the Lebesgue measure in the angle (free field with mean zero on the circle). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.Anc MoT.S03F1 MoT.S03F3 MoT.S03A5 CriticalFK.S49

variable {γ : ℝ}

/-- The integral over the shifts with the weight `exp(-γu/2)` gives back the mean length. -/
theorem unshift {μ : Measure PField} [SFinite μ] (H : ∀ᵐ h ∂μ, GoodL γ h) (ρ : Test pWin) (hρ : ∫ z, ρ z = 1)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ u : ℝ, ex (-(γ / 2) * u) * ∫⁻ h, ML γ (shift h u) B * (Icc (0 : ℝ) 1).indicator 1 (shift h u ρ) ∂μ = ∫⁻ h, ML γ h B ∂μ := by
  have mB : Measurable fun h => ML γ h B := (Measure.measurable_coe hB).comp (measurable_ML γ)
  have mI : Measurable fun q : ℝ × PField => (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) (q.2 ρ + q.1) :=
    (measurable_one.indicator measurableSet_Icc).comp (((measurable_eval ρ).comp measurable_snd).add measurable_fst)
  have e : ∀ u : ℝ, ex (-(γ / 2) * u) * ∫⁻ h, ML γ (shift h u) B * (Icc (0 : ℝ) 1).indicator 1 (shift h u ρ) ∂μ =
      ∫⁻ h, ML γ h B * (Icc (0 : ℝ) 1).indicator 1 (h ρ + u) ∂μ := fun u => by
    rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
    refine lintegral_congr_ae ?_
    filter_upwards [H] with h hh
    rw [(good_shift hh u).2, Measure.smul_apply, smul_eq_mul, shift_eval, hρ, mul_one, ← mul_assoc, ← mul_assoc, ← ex_add]
    rw [show -(γ / 2) * u + γ / 2 * u = 0 by ring, ex_zero, one_mul]
  simp only [e]
  rw [lintegral_lintegral_swap ((mB.comp measurable_snd).mul mI).aemeasurable]
  refine lintegral_congr fun h => ?_
  have mI' : Measurable fun u : ℝ => (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) (h ρ + u) := mI.comp measurable_prodMk_right
  rw [lintegral_const_mul _ mI']
  have : ∫⁻ u : ℝ, (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) (h ρ + u) = 1 := by
    rw [lintegral_add_left_eq_self (fun u => (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) u) (h ρ), lintegral_indicator_one measurableSet_Icc]
    simp
  rw [this, mul_one]

/-- The density which the chart brings. -/
def wi (γ : ℝ) (x : ℝ) : ℝ := γ / 2 * (γ / 2 * pw Complex.I (E x))

theorem cont_wi (γ : ℝ) : Continuous (wi γ) :=
  (((continuous_pw Iim).comp (continuous_E.comp Complex.continuous_ofReal)).const_mul _).const_mul _

theorem mean_step (hγ : γ ∈ Ioo 0 2) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ G, ML γ (comp pWin fi G) B ∂S24N8A.fr = ∫⁻ h, ∫⁻ x in B, ex (wi γ x) ∂ML γ h ∂freeP := by
  obtain ⟨ρ, hρ⟩ := mass_p
  have mc : Measurable (comp pWin fi : HField → PField) := measurable_comp (conf_rootH Iim)
  have mB : Measurable fun h => ML γ h B := (Measure.measurable_coe hB).comp (measurable_ML γ)
  have mΨ : Measurable fun h : PField => ML γ h B * (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) (h ρ) :=
    mB.mul ((measurable_one.indicator measurableSet_Icc).comp (measurable_eval ρ))
  have mS := fun u : ℝ => mΨ.comp (measurable_shift2.comp (measurable_id.prodMk (measurable_const (a := u))))
  have cp : ContinuousOn (fun z => -(-(γ / 2)) * pw Complex.I z) (Sc Jc) := (continuous_pw Iim).continuousOn.const_mul _
  have e := exchange Iim (-(γ / 2)) mΨ
  have g1 : ∀ᵐ k ∂S24N8A.fr.map (comp pWin fi), GoodL γ k := (ae_map_iff mc.aemeasurable (meas_good γ)).2
    ((good_fr hγ).mono fun G hG => (good_comp hγ hG).1)
  have mr := Lib.N25_2.measurable_add_fld (regular pWin fun z => -(-(γ / 2)) * pw Complex.I z)
  have g2 : ∀ᵐ k ∂freeP.map (fun h => h + regular pWin fun z => -(-(γ / 2)) * pw Complex.I z), GoodL γ k :=
    (ae_map_iff mr.aemeasurable (meas_good γ)).2 ((good_free hγ).mono fun h hh => (good_add hh cp).1)
  have u1 := unshift g1 ρ hρ hB
  have u2 := unshift g2 ρ hρ hB
  rw [lintegral_map mB mc] at u1
  rw [lintegral_map mB mr] at u2
  have s1 : ∀ u : ℝ, ∫⁻ h, ML γ (shift h u) B * (Icc (0 : ℝ) 1).indicator 1 (shift h u ρ) ∂S24N8A.fr.map (comp pWin fi) =
      ∫⁻ G, ML γ (shift (comp pWin fi G) u) B * (Icc (0 : ℝ) 1).indicator 1 (shift (comp pWin fi G) u ρ) ∂S24N8A.fr :=
    fun u => lintegral_map (mS u) mc
  have s2 : ∀ u : ℝ, ∫⁻ h, ML γ (shift h u) B * (Icc (0 : ℝ) 1).indicator 1 (shift h u ρ)
        ∂freeP.map (fun h => h + regular pWin fun z => -(-(γ / 2)) * pw Complex.I z) =
      ∫⁻ h, ML γ (shift (h + regular pWin fun z => -(-(γ / 2)) * pw Complex.I z) u) B *
        (Icc (0 : ℝ) 1).indicator 1 (shift (h + regular pWin fun z => -(-(γ / 2)) * pw Complex.I z) u ρ) ∂freeP :=
    fun u => lintegral_map (mS u) mr
  simp only [s1] at u1
  simp only [s2] at u2
  rw [← u1]
  refine Eq.trans e (u2.trans (lintegral_congr_ae ?_))
  filter_upwards [good_free hγ] with h hh
  rw [(good_add hh cp).2, withDensity_apply _ hB]
  refine lintegral_congr fun x => ?_
  unfold ex wi; congr 2; ring

/-! ## The half-plane side -/

theorem gi_deriv {x : ℝ} (hx : x ∈ Jc) : ∃ d : ℝ, |d| = ‖deriv fi (E x)‖ ∧ HasDerivAt gi d x := by
  have h1 := rootH_deriv (den_E hx)
  have h2 : HasDerivAt (fun y : ℝ => fi (E y)) (deriv fi (E x) * (E x * Complex.I)) x := by
    have h3 : HasDerivAt fi (deriv fi (E x)) (E x) := h1.differentiableAt.hasDerivAt
    exact (h3.comp (x : ℂ) (E_deriv x)).comp_ofReal
  set d := deriv fi (E x) * (E x * Complex.I) with hd
  have h4 : HasDerivAt gi d.re x := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h2
    exact this
  have h5 : HasDerivAt (fun y : ℝ => (fi (E y)).im) d.im x := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h2
    exact this
  have h6 : (fun y : ℝ => (fi (E y)).im) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [fi_real hy, Complex.ofReal_im]
  have h7 : d.im = 0 := (h5.congr_of_eventuallyEq h6.symm).unique (hasDerivAt_const x 0)
  refine ⟨d.re, ?_, h4⟩
  have h8 : d = (d.re : ℂ) := Complex.ext rfl (by rw [h7, Complex.ofReal_im])
  have h9 : ‖d‖ = |d.re| := by rw [h8, Complex.norm_real, Complex.ofReal_re]; rfl
  rw [← h9, hd, norm_mul, norm_mul, norm_Er, Complex.norm_I, mul_one, mul_one]

theorem weight_id (hγ : γ ∈ Ioo 0 2) {x d : ℝ} (hx : x ∈ Jc) (hd : |d| = ‖deriv fi (E x)‖) :
    ex (-(γ / 2 * ci γ (E x))) * (ENNReal.ofReal |d| * ENNReal.ofReal (Real.exp ((γ / 2) ^ 2 * S24N8A.gp (gi x) (gi x) / 2))) = ex (wi γ x) := by
  have hS : E x ∈ Sc Jc := Or.inr ⟨x, hx, rfl⟩
  have hp : 0 < ‖deriv fi (E x)‖ := by
    rw [norm_fi hS]; have := norm_pos_iff.2 (Sc_ne hS); positivity
  have h1 : ENNReal.ofReal |d| = ex (Real.log ‖deriv fi (E x)‖) := by unfold ex; rw [hd, Real.exp_log hp]
  have h2 : ci γ (E x) = Q γ * Real.log ‖deriv fi (E x)‖ := by unfold ci; rw [norm_fi hS]
  have h3 := pw_eq Iim (den_E hx)
  rw [show rootH Complex.I (E x) = (gi x : ℂ) from fi_real hx] at h3
  have h0 : γ ≠ 0 := hγ.1.ne'
  have hQ : γ / 2 * Q γ = 1 + (γ / 2) ^ 2 := by unfold Q QuantumZipper.Qc; field_simp
  rw [h1, show ENNReal.ofReal (Real.exp ((γ / 2) ^ 2 * S24N8A.gp (gi x) (gi x) / 2)) = ex ((γ / 2) ^ 2 * S24N8A.gp (gi x) (gi x) / 2) from rfl,
    ← ex_add, ← ex_add]
  congr 1
  unfold wi S24N8A.gp
  rw [h3, h2]
  show _ = γ / 2 * (γ / 2 * (2 * Real.posLog ‖(gi x : ℂ)‖ - Real.log ‖deriv fi (E x)‖))
  linear_combination (-Real.log ‖deriv fi (E x)‖) * hQ

theorem mean_half (hγ : γ ∈ Ioo 0 2) {B : Set ℝ} (hBJ : B ⊆ Jc) (hB : MeasurableSet B) :
    ∫⁻ G, ML γ (comp pWin fi G) B ∂S24N8A.fr = ∫⁻ x in B, ex (wi γ x) := by
  let N : HField → Measure ℝ := fun G => edgeLen γ Jc (chg γ (slab 0) (fi ∘ E) G)
  have mN : Measurable N := ((S03A2M.choice_borel γ).2 _ _ flat_J).1.comp (measurable_chg γ chart_fi.1)
  let m : Measure ℝ := S24N8A.fr.bind N
  have hinj : InjOn gi Jc := by
    obtain ⟨G, hG⟩ := (good_fr hγ).exists
    exact (S03A4.edge_chart hγ (S08L.flat_open isOpen_univ) hG chart_fi).2.1
  have ci' : ContinuousOn gi Jc := by
    obtain ⟨G, hG⟩ := (good_fr hγ).exists
    exact (S03A4.edge_chart hγ (S08L.flat_open isOpen_univ) hG chart_fi).1
  have hgp : Cont2 S24N8A.gp (points hWin ∪ onLine univ) := by
    have h := Real.continuous_posLog
    unfold Cont2 S24N8A.gp; fun_prop
  have hd0 : ∀ x : ℝ, ∃ d : ℝ, x ∈ Jc → |d| = ‖deriv fi (E x)‖ ∧ HasDerivAt gi d x := fun x => by
    by_cases hx : x ∈ Jc
    · obtain ⟨d, h⟩ := gi_deriv hx
      exact ⟨d, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose d hd using hd0
  have c1 : ContinuousOn (fun x : ℝ => ci γ (E x)) Jc :=
    (cont_ci γ).comp (continuous_E.comp Complex.continuous_ofReal).continuousOn fun x hx => Or.inr ⟨x, hx, rfl⟩
  let w : ℝ → ℝ≥0∞ := fun x => ex (S03A12.on Jc (fun x => -(γ / 2 * ci γ (E x))) x)
  have mw : Measurable w := measurable_ex.comp (S03A12.measurable_on isOpen_Ioo (c1.const_mul _).neg)
  let D : ℝ → ℝ≥0∞ := fun x => ex (S03A12.on Jc (fun x => γ / 2 * ci γ (E x)) x) * ex (wi γ x)
  have mD : Measurable D := (measurable_ex.comp (S03A12.measurable_on isOpen_Ioo (c1.const_mul _))).mul (measurable_ex.comp (cont_wi γ).measurable)
  have hD : ∀ x ∈ Jc, ENNReal.ofReal |d x| * ENNReal.ofReal (Real.exp ((γ / 2) ^ 2 * S24N8A.gp (gi x) (gi x) / 2)) = D x := fun x hx => by
    simp only [D]
    rw [S03A12.on_mem _ hx, ← weight_id hγ hx (hd x hx).1, ← mul_assoc (ex _) (ex _), ← ex_add, add_neg_cancel, ex_zero, one_mul]
  have hm : ∀ A ⊆ Jc, MeasurableSet A → m A = ∫⁻ x in A, D x := fun A hAJ hA => by
    show S24N8A.fr.bind N A = _
    rw [Measure.bind_apply hA mN.aemeasurable]
    have h1 : ∫⁻ G, N G A ∂S24N8A.fr = ∫⁻ G, edgeLen γ univ G (gi '' A) ∂S24N8A.fr := by
      refine lintegral_congr_ae ?_
      filter_upwards [good_fr hγ] with G hG
      exact (S03A4.edge_chart hγ (S08L.flat_open isOpen_univ) hG chart_fi).2.2.2 A hAJ hA
    have mi : MeasurableSet (gi '' A) := hA.image_of_continuousOn_injOn (ci'.mono hAJ) (hinj.mono hAJ)
    have hg : IsGaussField hWin (edgeKer S24N8A.gp) S24N8A.fr := by rw [S24N8A.ker_gp]; exact gauss_fr
    rw [h1, (S03A5.mean hγ).2 hWin univ S24N8A.gp S24N8A.fr (S08L.flat_open isOpen_univ) hgp hg ((S03S2.fields hγ).2.1 _ semi_pin.1) _ (subset_univ _) mi]
    exact (lintegral_image_eq_lintegral_abs_deriv_mul hA (fun x hx => (hd x (hAJ hx)).2.hasDerivWithinAt) (hinj.mono hAJ) _).trans
      (setLIntegral_congr_fun hA fun x hx => hD x (hAJ hx))
  have hr : m.restrict B = (volume.restrict B).withDensity D := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA, withDensity_apply _ hA, Measure.restrict_restrict hA]
    exact hm _ (inter_subset_right.trans hBJ) (hA.inter hB)
  have e1 : ∫⁻ G, ML γ (comp pWin fi G) B ∂S24N8A.fr = ∫⁻ G, ∫⁻ x in B, w x ∂N G ∂S24N8A.fr := by
    refine lintegral_congr_ae ?_
    filter_upwards [good_fr hγ] with G hG
    rw [(good_comp hγ hG).2 B hBJ hB]
    exact setLIntegral_congr_fun hB fun x hx => by simp only [w]; rw [S03A12.on_mem _ (hBJ hx)]
  have e2 : ∫⁻ G, ∫⁻ x in B, w x ∂N G ∂S24N8A.fr = ∫⁻ x in B, w x ∂m := by
    have : ∀ ν : Measure ℝ, ∫⁻ x in B, w x ∂ν = ∫⁻ x, B.indicator w x ∂ν := fun ν => (lintegral_indicator hB _).symm
    simp only [this]
    exact (Measure.lintegral_bind mN.aemeasurable (mw.indicator hB).aemeasurable).symm
  rw [e1, e2, hr, lintegral_withDensity_eq_lintegral_mul _ mD mw]
  refine setLIntegral_congr_fun hB fun x hx => ?_
  simp only [w, D, Pi.mul_apply]
  rw [S03A12.on_mem _ (hBJ hx), S03A12.on_mem _ (hBJ hx), mul_right_comm, ← ex_add, add_neg_cancel, ex_zero, one_mul]

/-- **The mean**: the length on the circle has the mean `dx`. -/
theorem mean_free (hγ : γ ∈ Ioo 0 2) {B : Set ℝ} (hBJ : B ⊆ Jc) (hB : MeasurableSet B) : ∫⁻ h, ML γ h B ∂freeP = volume B := by
  let N : Measure ℝ := freeP.bind (ML γ)
  have mE : Measurable fun x => ex (wi γ x) := measurable_ex.comp (cont_wi γ).measurable
  have h1 : (N.restrict B).withDensity (fun x => ex (wi γ x)) = (volume.restrict B).withDensity fun x => ex (wi γ x) := by
    refine Measure.ext fun A hA => ?_
    rw [withDensity_apply _ hA, withDensity_apply _ hA, Measure.restrict_restrict hA, Measure.restrict_restrict hA]
    have hAB : A ∩ B ⊆ Jc := inter_subset_right.trans hBJ
    have mA := hA.inter hB
    rw [← mean_half hγ hAB mA, mean_step hγ mA]
    have : ∀ ν : Measure ℝ, ∫⁻ x in A ∩ B, ex (wi γ x) ∂ν = ∫⁻ x, (A ∩ B).indicator (fun x => ex (wi γ x)) x ∂ν := fun ν => (lintegral_indicator mA _).symm
    simp only [this]
    exact Measure.lintegral_bind (measurable_ML γ).aemeasurable (mE.indicator mA).aemeasurable
  have h2 : ∀ ν : Measure ℝ, (ν.withDensity fun x => ex (wi γ x)).withDensity (fun x => (ex (wi γ x))⁻¹) = ν := fun ν =>
    withDensity_inv_same mE (Eventually.of_forall fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') (Eventually.of_forall fun x => ex_ne_top _)
  have h3 : N.restrict B = volume.restrict B := by rw [← h2 (N.restrict B), h1, h2]
  have h4 : N B = volume B := by
    have := congrArg (fun ν : Measure ℝ => ν univ) h3
    simpa using this
  rw [← h4]
  exact (Measure.bind_apply hB (measurable_ML γ).aemeasurable).symm

end CriticalFK.P603
