import CriticalFK.P1188Read
import CriticalFK.P1210Green
import CriticalFK.P206FibreCriterion
import CriticalFK.P206PlaneNoiseLaw
import CriticalFK.P801Defs

/-! P1252, probabilistic part. The residual of a full record on the whole plane is a centred
Gaussian field; on almost every fibre of one mark (the other wall) it has the reading zero
along countably many sleeves in the FIXED chart of that mark. No measurable family of charts
is needed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1252
open S10 P205 P801 P1188 IGBlueprint.Lib

/-- Characters of the residual on recorded events. -/
theorem residual_chars {Ω : Type} {𝒜 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Set Ω} {h g : Ω → PlaneField} {O : Ω → Window}
    (hr : FullRecordOn 𝒜 P ⊤ G h g O)
    (hA : ∀ᵐ ω ∂P, ω ∈ G → LQGMetric.ZBAdmissible (O ω))
    {E : Set Ω} (hE : MeasurableSet[𝒜] E) (φ : PlaneTest) :
    (∫ ω in E, cis ((h ω - g ω) φ) ∂P.restrict G) =
      ∫ ω in E, charGaussian 0 (greenCov (points (O ω)) φ φ) ∂P.restrict G := by
  have hG : MeasurableSet G := hr.le _ hr.success
  have ev := LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) φ
  have hF : Measurable fun ω => h ω φ := ev.comp hr.hm
  have ha : Measurable[𝒜] fun ω => g ω φ := ev.comp hr.gm
  have hv : Measurable[𝒜] fun ω => greenCov (points (O ω)) φ φ :=
    (P1210.measurable_green φ φ).comp hr.om
  have hcm : Measurable[𝒜] fun ω => charGaussian (g ω φ) (greenCov (points (O ω)) φ φ) :=
    @N30_4Fin.measurable_charGaussian Ω 𝒜 _ _ ha hv
  have hci : Integrable (fun ω => cis (h ω φ)) (P.restrict G) :=
    Integrable.of_bound (N27_1Fin.cis_cont.measurable.comp hF).aestronglyMeasurable 1
      (ae_of_all _ fun _ => (N27_1Fin.norm_cis_one _).le)
  have hgi : Integrable (fun ω => charGaussian (g ω φ) (greenCov (points (O ω)) φ φ))
      (P.restrict G) := by
    refine Integrable.of_bound (hcm.mono hr.le le_rfl).aestronglyMeasurable 1 ?_
    filter_upwards [(ae_restrict_iff' hG).2 hA] with ω hω
    exact P202.norm_charGaussian_le _ (P1210.green_nonneg (P1210.anch_of_le hω le_rfl) φ)
  have hc : ((P.restrict G)[fun ω => cis (h ω φ) | 𝒜]) =ᵐ[P.restrict G]
      fun ω => charGaussian (g ω φ) (greenCov (points (O ω)) φ φ) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hr.le hci (fun _ _ _ => hgi.integrableOn)
      (fun S hS _ => ?_) hcm.stronglyMeasurable.aestronglyMeasurable).symm
    rw [Measure.restrict_restrict (hr.le _ hS)]
    exact (hr.cond _ (hS.inter hr.success) inter_subset_right φ).symm
  have h1 := P206.condExp_centered_gaussian hr.le hF.aemeasurable ha hc
  have hi : Integrable (fun ω => cis (h ω φ - g ω φ)) (P.restrict G) :=
    Integrable.of_bound (N27_1Fin.cis_cont.measurable.comp
      (hF.sub (ha.mono hr.le le_rfl))).aestronglyMeasurable 1
      (ae_of_all _ fun _ => (N27_1Fin.norm_cis_one _).le)
  have h2 := setIntegral_condExp hr.le hi hE
  rw [setIntegral_congr_ae (hr.le _ hE) (h1.mono fun _ h _ => h)] at h2
  exact h2.symm

/-- The conditional law of a centred field with these characters. -/
theorem noise_kernel {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω}
    [IsFiniteMeasure μ] [StandardBorelSpace PlaneField] [Nonempty PlaneField]
    {N : Ω → PlaneField} (hN : Measurable N) {R : Ω → X} (hR : Measurable R)
    {A : X → Window} (hA : Measurable A)
    (hadm : ∀ᵐ x ∂μ.map R, LQGMetric.ZBAdmissible (A x))
    (hc : ∀ B, MeasurableSet B → ∀ φ : PlaneTest, (∫ ω in R ⁻¹' B, cis (N ω φ) ∂μ) =
      ∫ ω in R ⁻¹' B, charGaussian 0 (greenCov (points (A (R ω))) φ φ) ∂μ) :
    ∀ᵐ x ∂μ.map R, ∀ φ : PlaneTest, (condDistrib N R μ x).map (fun T => T φ) =
      gaussianReal 0 (greenCov (points (A x)) φ φ).toNNReal := by
  set K := condDistrib N R μ
  have hj : μ.map (fun ω => (R ω, N ω)) = (μ.map R) ⊗ₘ K :=
    (compProd_map_condDistrib hR.aemeasurable hN.aemeasurable).symm
  have mc (φ : PlaneTest) : Measurable fun T : PlaneField => cis (T φ) :=
    N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)
  have key (φ : PlaneTest) : ∀ᵐ x ∂μ.map R, (∫ T, cis (T φ) ∂K x) =
      charGaussian 0 (greenCov (points (A x)) φ φ) := by
    have hcm : Measurable fun x => charGaussian 0 (greenCov (points (A x)) φ φ) :=
      N30_4Fin.measurable_charGaussian measurable_const ((P1210.measurable_green φ φ).comp hA)
    have msm : StronglyMeasurable fun x => ∫ T, cis (T φ) ∂K x :=
      ((mc φ).comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := K)
    have i1 : Integrable (fun x => ∫ T, cis (T φ) ∂K x) (μ.map R) :=
      Integrable.of_bound msm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
        refine (norm_integral_le_of_norm_le_const
          (ae_of_all _ fun T => (N27_1Fin.norm_cis_one _).le)).trans ?_
        simp)
    have i2 : Integrable (fun x => charGaussian 0 (greenCov (points (A x)) φ φ)) (μ.map R) := by
      apply Integrable.of_bound hcm.aestronglyMeasurable 1
      filter_upwards [hadm] with x hx
      exact P202.norm_charGaussian_le _ (P1210.green_nonneg (P1210.anch_of_le hx le_rfl) φ)
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ i1 i2 fun B hB _ => ?_
    rw [setIntegral_map hB hcm.aestronglyMeasurable hR.aemeasurable, ← hc B hB φ]
    have he : (∫ ω in R ⁻¹' B, cis (N ω φ) ∂μ) =
        ∫ z in B ×ˢ (univ : Set PlaneField), cis (z.2 φ) ∂(μ.map R) ⊗ₘ K := by
      rw [← hj, setIntegral_map (f := fun z : X × PlaneField => cis (z.2 φ))
        (hB.prod MeasurableSet.univ) ((mc φ).comp measurable_snd).aestronglyMeasurable
        (hR.prodMk hN).aemeasurable]
      refine setIntegral_congr_set (Eventually.of_forall fun ω => propext ?_)
      simp
    rw [he, Measure.setIntegral_compProd (f := fun z : X × PlaneField => cis (z.2 φ))
      hB MeasurableSet.univ (Integrable.of_bound
        ((mc φ).comp measurable_snd).aestronglyMeasurable
        1 (ae_of_all _ fun z => (N27_1Fin.norm_cis_one _).le)).integrableOn]
    simp only [Measure.restrict_univ]
  filter_upwards [hadm, ae_all_iff.2 fun c : LQGMetric.CoordJ => key (LQGMetric.comb ⊤ c)] with x hx hxc
  obtain ⟨ν, hν, hn, hνc⟩ := P206.exists_plane_noise_law hx
  have he : K x = ν := by
    apply N22_1.fld_measure_eq_of_comb_char
    intro c
    rw [hxc c, hνc]
  rw [he]
  exact P206.extended_gaussian_scalar hn

/-- The fields which have the reading zero in a fixed chart. -/
def Quiet (f : SphereMap) : Set PlaneField := {T | ∀ b : Bool, ∀ χ ∈ tests,
  Tendsto (fun n => T (transportedSleeve ⊤ f (if b then Real.pi else 0) n χ)) atTop (𝓝 0)}

theorem quiet_measurable (f : SphereMap) : MeasurableSet (Quiet f) := by
  have e : Quiet f = ⋂ b : Bool, ⋂ χ ∈ tests, {T : PlaneField | Tendsto (fun n =>
      T (transportedSleeve ⊤ f (if b then Real.pi else 0) n χ)) atTop (𝓝 0)} := by
    ext T; simp only [Quiet, mem_iInter, mem_ofPred_eq]
  rw [e]
  exact MeasurableSet.iInter fun b => MeasurableSet.biInter tests_countable fun χ _ =>
    measurableSet_tendsto _ fun n => LQGMetric.measurable_distOn_apply _

/-- **On almost every fibre of the mark `a ∘ R` the residual is quiet** in the chart of the
mark. -/
theorem noise_fibres {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {μ : Measure Ω} [IsFiniteMeasure μ]
    {N : Ω → PlaneField} (hN : Measurable N) {R : Ω → X} (hR : Measurable R)
    {a : X → Y} (ha : Measurable a) {A : X → Window} (hA : Measurable A)
    (hc : ∀ B, MeasurableSet B → ∀ φ : PlaneTest, (∫ ω in R ⁻¹' B, cis (N ω φ) ∂μ) =
      ∫ ω in R ⁻¹' B, charGaussian 0 (greenCov (points (A (R ω))) φ φ) ∂μ)
    {f : Y → SphereMap} {V : Y → Region} {W : Y → Window}
    (hgood : ∀ᵐ x ∂μ.map R, Extended (f (a x)) disc (V (a x)) ∧
      points (W (a x)) = flat (V (a x)) ∧ LQGMetric.ZBAdmissible (W (a x)) ∧ A x ≤ W (a x)) :
    ∀ᵐ y ∂μ.map (fun ω => a (R ω)), ∀ᵐ ω ∂condDistrib id (fun ω => a (R ω)) μ y,
      N ω ∈ Quiet (f y) := by
  let := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  let : Nonempty PlaneField := ⟨0⟩
  set K := condDistrib N R μ with hK
  have haR : Measurable fun ω => a (R ω) := ha.comp hR
  have hlaw := noise_kernel hN hR hA (hgood.mono fun x h =>
    InteractingSLE.GFF.zbAdmissible_mono h.2.2.2 h.2.2.1) hc
  -- the law of the residual on a fibre is a mixture
  have hmap : (μ.map R).map a = μ.map fun ω => a (R ω) := Measure.map_map ha hR
  have hj := P206.coarsen_kernel_joint (μ.map R) ha K
  rw [hK, compProd_map_condDistrib hR.aemeasurable hN.aemeasurable,
    Measure.map_map (f := fun ω => (R ω, N ω)) (g := fun x : X × PlaneField => (a x.1, x.2))
      ((ha.comp measurable_fst).prodMk measurable_snd) (hR.prodMk hN), hmap] at hj
  have hj' : (μ.map fun ω => a (R ω)) ⊗ₘ condDistrib N (fun ω => a (R ω)) μ =
      (μ.map fun ω => a (R ω)) ⊗ₘ (condDistrib N R μ ∘ₖ condDistrib id a (μ.map R)) := by
    rw [compProd_map_condDistrib haR.aemeasurable hN.aemeasurable]
    exact hj
  have h1 := Kernel.ae_eq_of_compProd_eq hj'
  have h2 := condDistrib_comp (μ := μ) (X := fun ω => a (R ω)) (Y := id) haR.aemeasurable
    aemeasurable_id hN
  rw [Function.comp_id] at h2
  have h3 := N27_4.ae_condDistrib_id_eq (P := μ.map R) ha (g := id) measurable_id
    Function.injective_id
  have h4 := N27_4.ae_ae_condDistrib_id (P := μ.map R) ha.aemeasurable (hgood.and hlaw)
  rw [hmap] at h3 h4
  filter_upwards [h1, h2, h3, h4] with y e1 e2 e3 e4
  have hS := quiet_measurable (f y)
  have h0 : condDistrib N (fun ω => a (R ω)) μ y (Quiet (f y))ᶜ = 0 := by
    rw [e1, Kernel.comp_apply' _ _ _ hS.compl]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [e3, e4] with x hx hx'
    obtain ⟨⟨hf, hW, hWa, hAW⟩, hn⟩ := hx'
    rw [hx] at hf hW hWa hAW
    have h5 : ∀ᵐ T ∂condDistrib N R μ x, T ∈ Quiet (f y) := by
      refine ae_all_iff.2 fun b => (ae_ball_iff tests_countable).2 fun χ hχ => ?_
      exact P206.gaussian_noise_transported_trace (X := id) aemeasurable_id hf hW hWa hAW hn _
        (tests_angular χ hχ)
    exact h5
  rw [e2, Kernel.map_apply' _ hN _ hS.compl] at h0
  exact h0

/-- Almost sure statements on fibres pass to a dominated law. -/
theorem fibres_mono {Ω Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Y] {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≪ ν) {F : Ω → Y} (hF : Measurable F) {p : Y → Ω → Prop}
    (hp : ∀ᵐ y ∂ν.map F, ∀ᵐ ω ∂condDistrib id F ν y, p y ω) :
    ∀ᵐ y ∂μ.map F, ∀ᵐ ω ∂condDistrib id F μ y, p y ω := by
  have h1 : (μ.map F) ⊗ₘ condDistrib id F μ ≪ (ν.map F) ⊗ₘ condDistrib id F ν := by
    rw [compProd_map_condDistrib hF.aemeasurable aemeasurable_id,
      compProd_map_condDistrib hF.aemeasurable aemeasurable_id]
    exact h.map (hF.prodMk measurable_id)
  filter_upwards [(h.map hF).ae_le hp, h1.kernel_of_compProd] with y h2 h3
  exact h3.ae_le h2

/-- A measurable statement on almost all fibres holds almost surely. -/
theorem ae_of_fibres {Ω Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Y] {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → Y} (hF : Measurable F)
    {C : Set Ω} (hC : MeasurableSet C)
    (hp : ∀ᵐ y ∂μ.map F, ∀ᵐ ω ∂condDistrib id F μ y, ω ∈ C) : ∀ᵐ ω ∂μ, ω ∈ C := by
  have h1 : ∀ᵐ x ∂(μ.map F) ⊗ₘ condDistrib id F μ, x.2 ∈ C :=
    (Measure.ae_compProd_iff (measurable_snd hC)).2 hp
  rw [compProd_map_condDistrib hF.aemeasurable aemeasurable_id] at h1
  exact ae_of_ae_map (hF.prodMk measurable_id).aemeasurable h1

end CriticalFK.P1252
