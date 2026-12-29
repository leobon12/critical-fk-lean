import CriticalFK.P604Asm
import CriticalFK.P603Slab
import CriticalFK.P47Vague

/-! P851: the law below 2 as an integral over the height `M`, and the limit `γ → 2` of the part `M ≤ m`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P851
open S49 P604

/-! ## Measurability -/

theorem meas_mass {γ : ℝ} (hγ : γ ≠ 2) : Measurable (mass γ : PField → ℝ≥0∞) := by
  unfold S49.mass S41.area
  simp only [hγ, ite_false]
  exact (Measure.measurable_coe MeasurableSet.univ).comp (P47.measurable_normalizedChaos γ pWin)

theorem meas_perim {γ : ℝ} (hγ : γ ≠ 2) : Measurable fun h : PField => perim γ h := by
  have e : ∀ h : PField, perim γ h = ENNReal.ofReal (S04.boundaryScale γ) * (ENNReal.ofReal (S04.gap γ))⁻¹ * P603.ML γ h univ := fun h => by
    have mE : Measurable fun x : ℝ => Complex.exp (Complex.I * x) := by fun_prop
    unfold perim circleLen S04.boundaryInitial S04.boundaryBelow
    rw [ite_eq_right hγ, Measure.smul_apply, Measure.map_apply mE MeasurableSet.univ, preimage_univ, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    rfl
  simp only [e]
  exact ((Measure.measurable_coe MeasurableSet.univ).comp (P603.measurable_ML γ)).const_mul _

theorem meas_wgt {γ : ℝ} (hγ : γ ≠ 2) : Measurable (wgt γ) := (meas_perim hγ).ennreal_toReal.pow_const _

instance : IsProbabilityMeasure halfLat := by unfold halfLat; infer_instance

/-- The two deficits and the lateral field. -/
def PP : Measure (Two × PField) := twoLaw.prod halfLat
instance : IsProbabilityMeasure PP := by unfold PP; infer_instance

/-- The disk over `(x, M)`. -/
def bl (γ l : ℝ) (y : (Two × PField) × ℝ) : PField := below γ l (y.1.1, y.1.2, y.2)

theorem mp_assoc : MeasurePreserving (MeasurableEquiv.prodAssoc : (Two × PField) × ℝ ≃ᵐ Two × PField × ℝ)
    (PP.prod (volume.restrict (Ioi (0 : ℝ)))) polarLaw :=
  measurePreserving_prodAssoc twoLaw halfLat (volume.restrict (Ioi (0 : ℝ)))

theorem bl_meas {γ l : ℝ} (hb : AEMeasurable (below γ l) polarLaw) : AEMeasurable (bl γ l) (PP.prod (volume.restrict (Ioi (0 : ℝ)))) :=
  hb.comp_quasiMeasurePreserving mp_assoc.quasiMeasurePreserving

theorem sect_eq {γ : ℝ} (hγ : γ ≠ 2) : sect γ = PP.withDensity fun x => ENNReal.ofReal (wgt γ x.2) :=
  prod_withDensity_right (meas_wgt hγ).ennreal_ofReal

theorem int_sect {γ : ℝ} (hγ : γ ≠ 2) (F : Two × PField → ℝ≥0∞) : ∫⁻ x, F x ∂sect γ = ∫⁻ x, ENNReal.ofReal (wgt γ x.2) * F x ∂PP := by
  rw [sect_eq hγ]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ ((meas_wgt hγ).ennreal_ofReal.comp measurable_snd) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _

/-- The factor `e^{-2aM}`. -/
def ee (γ M : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(2 * dr γ * M)))
theorem ee_meas (γ : ℝ) : Measurable (ee γ) := by unfold ee; fun_prop
theorem ee_le {γ M : ℝ} (hγ : S04.Subcritical γ) (hM : 0 < M) : ee γ M ≤ 1 := by
  have := dr_pos hγ
  exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by have := mul_pos (mul_pos two_pos this) hM; linarith))

theorem ne_two {γ : ℝ} (hγ : S04.Subcritical γ) : γ ≠ 2 := hγ.2.ne

/-- **The law below 2, height by height.** -/
theorem rep {γ l : ℝ} (hγ : S04.Subcritical γ) (hb : AEMeasurable (below γ l) polarLaw) {F : PField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂belowLaw γ l = ∫⁻ M in Ioi (0 : ℝ), ee γ M * ∫⁻ x, F (bl γ l (x, M)) ∂sect γ := by
  have mw := (meas_wgt (ne_two hγ)).ennreal_ofReal
  have mD : Measurable fun p : PolarSample => ENNReal.ofReal (Real.exp (-(2 * dr γ * p.2.2))) * ENNReal.ofReal (wgt γ p.2.1) :=
    (by fun_prop : Measurable fun p : PolarSample => ENNReal.ofReal (Real.exp (-(2 * dr γ * p.2.2)))).mul (mw.comp (measurable_fst.comp measurable_snd))
  unfold belowLaw
  rw [lintegral_map' hF.aemeasurable (hb.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ mD.aemeasurable (show AEMeasurable (fun p => F (below γ l p)) polarLaw from hF.comp_aemeasurable hb), ← mp_assoc.map_eq, lintegral_map_equiv, lintegral_prod_symm]
  · refine lintegral_congr fun M => ?_
    rw [int_sect (ne_two hγ), ← lintegral_const_mul' (ee γ M) _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => mul_assoc _ _ _
  · exact (mD.comp mp_assoc.measurable).aemeasurable.mul (hF.comp_aemeasurable (bl_meas hb))

/-! ## The limit -/

theorem sub_ev : ∀ᶠ γ in 𝓝[<] (2 : ℝ), S04.Subcritical γ := by
  have h : Real.sqrt (8 / 3) < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h), self_mem_nhdsWithin] with γ h1 h2 using ⟨h1, h2⟩

theorem dr_lim : Tendsto dr (𝓝[<] (2 : ℝ)) (𝓝 0) := by
  have : ContinuousAt dr 2 := by
    unfold dr MoT.Q QuantumZipper.Qc
    fun_prop (disch := norm_num)
  have h := this.tendsto
  rw [dr_two] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- The error of the weight. -/
def dl (γ : ℝ) : ℝ≥0∞ := ∫⁻ G, ENNReal.ofReal |wgt γ G - 1| ∂halfLat

theorem dl_PP {γ : ℝ} (hγ : γ ≠ 2) : ∫⁻ x, ENNReal.ofReal |wgt γ x.2 - 1| ∂PP = dl γ := by
  have hp : MeasurePreserving (Prod.snd : Two × PField → PField) PP halfLat := measurePreserving_snd
  exact hp.lintegral_comp ((meas_wgt hγ).sub_const 1).abs.ennreal_ofReal

theorem sect_up {γ : ℝ} (hγ : γ ≠ 2) {F : Two × PField → ℝ≥0∞} (h1 : ∀ x, F x ≤ 1) : ∫⁻ x, F x ∂sect γ ≤ ∫⁻ x, F x ∂PP + dl γ := by
  have m1 : Measurable fun x : Two × PField => ENNReal.ofReal |wgt γ x.2 - 1| := (((meas_wgt hγ).comp measurable_snd).sub_const 1).abs.ennreal_ofReal
  rw [int_sect hγ, ← dl_PP hγ, ← lintegral_add_right _ m1]
  refine lintegral_mono fun x => ?_
  have h2 : ENNReal.ofReal (wgt γ x.2) ≤ 1 + ENNReal.ofReal |wgt γ x.2 - 1| := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (wgt γ x.2 - 1)])
  calc _ ≤ (1 + ENNReal.ofReal |wgt γ x.2 - 1|) * F x := by gcongr
    _ = F x + ENNReal.ofReal |wgt γ x.2 - 1| * F x := by ring
    _ ≤ _ := by gcongr; exact mul_le_of_le_one_right' (h1 x)

theorem sect_low {γ : ℝ} (hγ : γ ≠ 2) {F : Two × PField → ℝ≥0∞} (h1 : ∀ x, F x ≤ 1) : ∫⁻ x, F x ∂PP ≤ ∫⁻ x, F x ∂sect γ + dl γ := by
  have m1 : Measurable fun x : Two × PField => ENNReal.ofReal |wgt γ x.2 - 1| := (((meas_wgt hγ).comp measurable_snd).sub_const 1).abs.ennreal_ofReal
  rw [int_sect hγ, ← dl_PP hγ, ← lintegral_add_right _ m1]
  refine lintegral_mono fun x => ?_
  have h2 : 1 ≤ ENNReal.ofReal (wgt γ x.2) + ENNReal.ofReal |wgt γ x.2 - 1| := by
    refine le_trans ?_ ENNReal.ofReal_add_le
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (wgt γ x.2 - 1)])
  calc F x = 1 * F x := (one_mul _).symm
    _ ≤ (ENNReal.ofReal (wgt γ x.2) + ENNReal.ofReal |wgt γ x.2 - 1|) * F x := by gcongr
    _ = ENNReal.ofReal (wgt γ x.2) * F x + ENNReal.ofReal |wgt γ x.2 - 1| * F x := by ring
    _ ≤ _ := by gcongr; exact mul_le_of_le_one_right' (h1 x)

variable {l : ℝ} {n : ℕ} {φ : Fin n → Test pWin} {f : (Fin n → ℝ) → ℝ}

/-- The test on the disk over `(x, M)`. -/
def tst (φ : Fin n → Test pWin) (f : (Fin n → ℝ) → ℝ) (h : PField) : ℝ≥0∞ := ENNReal.ofReal (f fun i => h (φ i))

theorem tst_le (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (h : PField) : tst φ f h ≤ 1 := ENNReal.ofReal_le_one.2 (h01 _).2
theorem tst_meas (hf : Continuous f) : Measurable (tst φ f) :=
  (hf.measurable.comp (measurable_pi_iff.2 fun i => LQGMetric.measurable_distOn_apply _)).ennreal_ofReal

/-- Convergence in measure of finitely many values gives convergence of the integrals. -/
theorem conv_test {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → Fin n → ℝ} {Y : Ω → Fin n → ℝ}
    (hX : ∀ᶠ k in atTop, AEMeasurable (X k) μ) (hc : ∀ i, TendstoInMeasure μ (fun k ω => X k ω i) atTop fun ω => Y ω i)
    (hf : Continuous f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun k => ∫⁻ ω, ENNReal.ofReal (f (X k ω)) ∂μ) atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (f (Y ω)) ∂μ)) := by
  have hv : TendstoInMeasure μ X atTop Y := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have h1 := fun i => (tendstoInMeasure_iff_dist.1 (hc i)) ε hε
    have h2 : Tendsto (fun k => ∑ i, μ {ω | ε ≤ dist (X k ω i) (Y ω i)}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => h1 i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun k => ?_
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le μ _)
    by_contra hn
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hn
    exact absurd ((dist_pi_lt_iff hε).2 hn) (not_lt.2 hω)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, hms, hae⟩ := (hv.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_lintegral_filter_of_dominated_convergence' (fun _ => 1) ?_ ?_ (by simp) ?_⟩
  · filter_upwards [(hns.comp hms.tendsto_atTop).eventually hX] with k hk
    exact (hf.measurable.comp_aemeasurable hk).ennreal_ofReal
  · exact .of_forall fun k => .of_forall fun ω => ENNReal.ofReal_le_one.2 (h01 _).2
  · filter_upwards [hae] with ω hω
    exact ENNReal.tendsto_ofReal ((hf.tendsto _).comp hω)

/-- The part `M ≤ m` below 2, and at 2. -/
def Jb (γ l m : ℝ) (φ : Fin n → Test pWin) (f : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  ∫⁻ M in Ioc 0 m, ee γ M * ∫⁻ x, tst φ f (bl γ l (x, M)) ∂sect γ
def J2 (l m : ℝ) (φ : Fin n → Test pWin) (f : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  ∫⁻ M in Ioc 0 m, ∫⁻ x, tst φ f (bl 2 l (x, M)) ∂PP

theorem bl_slice {γ : ℝ} (hb : AEMeasurable (below γ l) polarLaw) (ψ : Test pWin) :
    ∀ᵐ M ∂volume.restrict (Ioi (0 : ℝ)), AEMeasurable (fun x => bl γ l (x, M) ψ) PP := by
  have h := ((LQGMetric.measurable_distOn_apply ψ).comp_aemeasurable (bl_meas hb)).aestronglyMeasurable.prodMk_right
  filter_upwards [h] with M hM using hM.aemeasurable

/-- **`γ → 2` on `M ≤ m`.** -/
theorem lim_J (h0 : Tendsto dl (𝓝[<] (2 : ℝ)) (𝓝 0)) (hb : ∀ γ, S04.Subcritical γ → AEMeasurable (below γ l) polarLaw)
    (hc : ∀ ψ : Test pWin, ∀ᵐ M ∂volume.restrict (Ioi (0 : ℝ)),
      TendstoInMeasure PP (fun γ x => bl γ l (x, M) ψ) (𝓝[<] (2 : ℝ)) fun x => bl 2 l (x, M) ψ)
    (hf : Continuous f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (m : ℝ) :
    Tendsto (fun γ => Jb γ l m φ f) (𝓝[<] (2 : ℝ)) (𝓝 (J2 l m φ f)) := by
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have hs := hu.eventually sub_ev
  have hd := h0.comp hu
  have sub : (volume.restrict (Ioc (0 : ℝ) m)) ≤ volume.restrict (Ioi 0) := Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  have hd1 : ∀ᶠ k in atTop, dl (u k) ≤ 1 := hd.eventually (ge_mem_nhds one_pos)
  refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ => 2) ?_ ?_ ?_ ?_
  · filter_upwards [hs] with k hk
    have m1 : AEMeasurable (fun y : (Two × PField) × ℝ => ENNReal.ofReal (wgt (u k) y.1.2) * tst φ f (bl (u k) l y))
        (PP.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      ((meas_wgt (ne_two hk)).ennreal_ofReal.comp (measurable_snd.comp measurable_fst)).aemeasurable.mul
        ((tst_meas hf).comp_aemeasurable (bl_meas (hb _ hk)))
    have m2 := (ee_meas (u k)).aemeasurable.mul m1.lintegral_prod_left'
    refine AEMeasurable.mono_measure ?_ sub
    refine m2.congr (.of_forall fun M => ?_)
    exact congrArg (ee (u k) M * ·) (int_sect (ne_two hk) _).symm
  · filter_upwards [hs, hd1] with k hk hk1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with M hM
    calc _ ≤ 1 * (∫⁻ x, tst φ f (bl (u k) l (x, M)) ∂PP + dl (u k)) :=
          mul_le_mul' (ee_le hk hM.1) (sect_up (ne_two hk) fun x => tst_le h01 _)
      _ ≤ 1 * (∫⁻ x, 1 ∂PP + 1) := by gcongr; exact tst_le h01 _
      _ = 2 := by simp [one_add_one_eq_two]
  · simp [ENNReal.mul_eq_top]
  · have h1 : ∀ᵐ M ∂volume.restrict (Ioi (0 : ℝ)), ∀ k, S04.Subcritical (u k) → ∀ i, AEMeasurable (fun x => bl (u k) l (x, M) (φ i)) PP :=
      ae_all_iff.2 fun k => by
        by_cases hk : S04.Subcritical (u k)
        · filter_upwards [ae_all_iff.2 fun i => bl_slice (hb _ hk) (φ i)] with M hM _ using hM
        · exact .of_forall fun M h => absurd h hk
    have h2 := ae_all_iff.2 fun i => hc (φ i)
    filter_upwards [ae_mono sub h1, ae_mono sub h2] with M h1 h2
    have c1 : Tendsto (fun k => ∫⁻ x, tst φ f (bl (u k) l (x, M)) ∂PP) atTop (𝓝 (∫⁻ x, tst φ f (bl 2 l (x, M)) ∂PP)) :=
      conv_test (X := fun k x i => bl (u k) l (x, M) (φ i)) (Y := fun x i => bl 2 l (x, M) (φ i))
        (by filter_upwards [hs] with k hk using aemeasurable_pi_iff.2 (h1 k hk)) (fun i => (h2 i).comp hu) hf h01
    have fin : ∫⁻ x, tst φ f (bl 2 l (x, M)) ∂PP ≠ ⊤ :=
      ((lintegral_mono fun x => tst_le h01 _).trans_lt (by simp : ∫⁻ _, (1 : ℝ≥0∞) ∂PP < ⊤)).ne
    have c2 : Tendsto (fun k => ∫⁻ x, tst φ f (bl (u k) l (x, M)) ∂sect (u k)) atTop (𝓝 (∫⁻ x, tst φ f (bl 2 l (x, M)) ∂PP)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ENNReal.Tendsto.sub c1 hd (Or.inl fin)) (by simpa using c1.add hd) ?_ ?_
      · filter_upwards [hs] with k hk using tsub_le_iff_right.2 (sect_low (ne_two hk) fun x => tst_le h01 _)
      · filter_upwards [hs] with k hk using sect_up (ne_two hk) fun x => tst_le h01 _
    have c3 : Tendsto (fun k => ee (u k) M) atTop (𝓝 1) := by
      have : Tendsto (fun k => Real.exp (-(2 * dr (u k) * M))) atTop (𝓝 (Real.exp (-(2 * 0 * M)))) :=
        (Real.continuous_exp.tendsto _).comp (((dr_lim.comp hu).const_mul 2).mul_const M).neg
      simpa [ee] using ENNReal.tendsto_ofReal this
    simpa using ENNReal.Tendsto.mul c3 (Or.inl one_ne_zero) c2 (Or.inr ENNReal.one_ne_top)

end CriticalFK.P851
