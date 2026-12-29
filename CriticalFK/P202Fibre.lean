import CriticalFK.P202OneLayer
import IGBlueprint.Lib.N25_1Positive
import IGBlueprint.Lib.N21_3Clopen

/-! P202: the law of the field in the cells of a two-valued set. The characteristic identity of
`TwoValuedCoupling` is read in the fibres of the set: in each cell the field is a free field with constant mean. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric
open scoped ENNReal

namespace CriticalFK.P202
open S10

theorem norm_charGaussian_le (m : ℝ) {v : ℝ} (hv : 0 ≤ v) : ‖charGaussian m v‖ ≤ 1 := by
  unfold charGaussian
  rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  simp
  linarith

/-- The conditional law of the field given the set. -/
def fibre (U : Window) (P : Measure (Fld U × Layer)) [IsFiniteMeasure P] : Kernel Layer (Fld U) :=
  haveI : Nonempty (Fld U) := ⟨0⟩
  condDistrib Prod.fst Prod.snd P

instance {U : Window} {P : Measure (Fld U × Layer)} [IsFiniteMeasure P] : IsMarkovKernel (fibre U P) := by
  unfold fibre; infer_instance

theorem fibre_joint {U : Window} {P : Measure (Fld U × Layer)} [IsFiniteMeasure P] :
    (P.map Prod.snd) ⊗ₘ fibre U P = P.map Prod.swap := by
  have : Nonempty (Fld U) := ⟨0⟩
  exact compProd_map_condDistrib (X := Prod.snd) (Y := Prod.fst) (μ := P) measurable_snd.aemeasurable measurable_fst.aemeasurable

theorem measurable_mean {U : Window} (φ : Test U) :
    Measurable fun A : Layer => ∫ z, layerMean U A z * φ z := by
  have h : StronglyMeasurable fun p : Layer × ℂ => layerMean U p.1 p.2 * φ p.2 :=
    ((measurable_layerMean.comp (Measurable.prodMk (Measurable.prodMk (measurable_const (a := U)) measurable_fst)
      measurable_snd)).mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume)).measurable

theorem aemeasurable_off {U : Window} (ν : Measure Layer) (φ : Test U) :
    AEMeasurable (fun A : Layer => greenCov (points U \ A.trace) φ φ) ν := by
  have h1 : Measurable fun A : Layer => offL U A := measurable_offL.comp (Measurable.prodMk measurable_const measurable_id)
  have h2 : ∀ᵐ W ∂ν.map (fun A => offL U A), W ≤ U :=
    (ae_map_iff h1.aemeasurable (Lib.N25_1.measurableSet_le_window U)).2 (ae_of_all _ fun A => offL_le U A)
  have h3 := (Lib.N25_1.aemeasurable_greenCov_window h2 φ).comp_measurable h1
  refine h3.congr (ae_of_all _ fun A => ?_)
  show greenCov (points (offL U A)) φ φ = _
  rw [points_offL]

theorem off_open (U : Window) (A : Layer) : IsOpen (points U \ A.trace) := U.isOpen.sdiff A.closed.isClosed

theorem fibre_one {U : Window} (hU : ZBAdmissible U) {c a b : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P) (φ : Test U) :
    ∀ᵐ A ∂P.map Prod.snd, ∫ T, cis (T φ) ∂fibre U P A =
      charGaussian (∫ z, layerMean U A z * φ z) (greenCov (points U \ A.trace) φ φ) := by
  have hcm : Measurable fun T : Fld U => cis (T φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)
  have : IsProbabilityMeasure (P.map (Prod.snd : Fld U × Layer → Layer)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  let G : Layer → ℂ := fun A => charGaussian (∫ z, layerMean U A z * φ z) (greenCov (points U \ A.trace) φ φ)
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have hG : AEStronglyMeasurable G (P.map Prod.snd) :=
    (hcc.measurable.comp_aemeasurable ((measurable_mean φ).aemeasurable.prodMk (aemeasurable_off _ φ))).aestronglyMeasurable
  have hGi : Integrable G (P.map Prod.snd) := Integrable.of_bound hG 1 (ae_of_all _ fun A =>
    norm_charGaussian_le _ (Lib.N22_1Fin.greenCov_nonneg hU A.closed.isClosed φ))
  let f : Layer → ℂ := fun A => ∫ T, cis (T φ) ∂fibre U P A
  have hfm : StronglyMeasurable f :=
    (hcm.comp (measurable_snd (α := Layer))).stronglyMeasurable.integral_kernel_prod_right' (κ := fibre U P)
  have hfi : Integrable f (P.map Prod.snd) := Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun A => by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)).trans ?_
    simp)
  refine Integrable.ae_eq_of_forall_setIntegral_eq f G hfi hGi fun B hB _ => ?_
  have hi : Integrable (fun x : Layer × Fld U => cis (x.2 φ)) ((P.map Prod.snd) ⊗ₘ fibre U P) :=
    Integrable.of_bound (hcm.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)
  have h1 : ∫ A in B, f A ∂P.map Prod.snd = ∫ x in B ×ˢ univ, cis (x.2 φ) ∂((P.map Prod.snd) ⊗ₘ fibre U P) := by
    rw [Measure.setIntegral_compProd hB MeasurableSet.univ hi.integrableOn]
    simp only [Measure.restrict_univ]
    rfl
  have h2 : ∫ x in B ×ˢ univ, cis (x.2 φ) ∂((P.map Prod.snd) ⊗ₘ fibre U P) = ∫ x in Prod.snd ⁻¹' B, cis (x.1 φ) ∂P := by
    rw [fibre_joint, setIntegral_map (f := fun x : Layer × Fld U => cis (x.2 φ)) (hB.prod MeasurableSet.univ)
      (hcm.comp measurable_snd).aestronglyMeasurable measurable_swap.aemeasurable]
    refine setIntegral_congr_set (Eventually.of_forall fun x => propext ?_)
    show x.swap ∈ B ×ˢ univ ↔ x.2 ∈ B
    simp
  rw [h1, h2, hP.2.2.2 B hB φ, setIntegral_map hB hG measurable_snd.aemeasurable]

theorem abs_layerMean_le {U : Window} {A : Layer} {c a b : ℝ}
    (hl : ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b) (z : ℂ) :
    |layerMean U A z| ≤ |c| + |a| + |b| := by
  by_cases h : ∃ n, z ∈ points (cell U A n)
  · obtain ⟨n, hn⟩ := h
    rw [layerMean_of_mem hn]
    have := abs_nonneg a
    have := abs_nonneg b
    rcases hl n (index_of_mem hn) with h | h <;> rw [h]
    · exact (abs_sub _ _).trans (by linarith)
    · exact (abs_add_le _ _).trans (by linarith)
  · rw [layerMean_of_notMem (not_exists.1 h), abs_zero]
    positivity

theorem locInt_layerMean {U : Window} {A : Layer} {c a b : ℝ}
    (hl : ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b) (s : Set ℂ) :
    LocallyIntegrableOn (layerMean U A) s := by
  refine LocallyIntegrable.locallyIntegrableOn ?_ s
  refine (locallyIntegrable_const (|c| + |a| + |b|)).mono (measurable_layerMean_z U A).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (abs_layerMean_le hl z).trans (le_abs_self _)

theorem fibre_char {U : Window} (hU : ZBAdmissible U) {c a b : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P) :
    ∀ᵐ x ∂P, ∀ φ : Test U, ∫ T, cis (T φ) ∂fibre U P x.2 =
      charGaussian (∫ z, layerMean U x.2 z * φ z) (greenCov (points U \ x.2.trace) φ φ) := by
  have h1 : ∀ᵐ x ∂P, ∀ j : ℕ × ℕ, ∫ T, cis (T (distGen U j)) ∂fibre U P x.2 =
      charGaussian (∫ z, layerMean U x.2 z * distGen U j z)
        (greenCov (points U \ x.2.trace) (distGen U j) (distGen U j)) :=
    ae_all_iff.2 fun j => ae_of_ae_map measurable_snd.aemeasurable (fibre_one hU hP _)
  filter_upwards [h1, hP.2.2.1] with x h2 h3 φ
  obtain ⟨j, hj⟩ := Lib.N27_1Fin.exists_seq_test φ
  let W : Window := ⟨points U \ x.2.trace, off_open U x.2⟩
  have hW : W ≤ U := fun w hw => hw.1
  have h5 := Lib.N27_1Fin.tendsto_cov (A := W) hU hW hj
  have hli := locInt_layerMean h3.2.2.2 (points U)
  have h6 : Tendsto (fun i => ∫ z, layerMean U x.2 z * distGen U (j i) z) atTop
      (𝓝 (∫ z, layerMean U x.2 z * φ z)) := by
    simp only [← Lib.N25_2.regular_apply hli]
    exact ((regular U (layerMean U x.2)).continuous.tendsto φ).comp hj
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have h7 := (hcc.tendsto _).comp (h6.prodMk_nhds h5)
  have h8 : Tendsto (fun i => ∫ T, cis (T (distGen U (j i))) ∂fibre U P x.2) atTop
      (𝓝 (∫ T, cis (T φ) ∂fibre U P x.2)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le) (ae_of_all _ fun T => ?_)
    · exact (Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable
    · exact (Lib.N27_1Fin.cis_cont.tendsto _).comp ((T.continuous.tendsto φ).comp hj)
  refine tendsto_nhds_unique h8 (h7.congr fun i => ?_)
  exact (h2 (j i)).symm

theorem isOpen_sdiff_component {V : Set ℂ} (hV : IsOpen V) (z : ℂ) : IsOpen (V \ connectedComponentIn V z) := by
  refine isOpen_iff_forall_mem_open.2 fun w hw => ⟨connectedComponentIn V w, fun u hu => ⟨?_, fun h => hw.2 ?_⟩,
    hV.connectedComponentIn, mem_connectedComponentIn hw.1⟩
  · exact connectedComponentIn_subset _ _ hu
  · rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hu]
    exact mem_connectedComponentIn hw.1

theorem points_cell {U : Window} {A : Layer} {i : ℕ} (hi : CellIndex U A i) :
    points (cell U A i) = connectedComponentIn (points U \ A.trace) (rationalPoint i) := by
  unfold cell
  rw [ite_eq_left hi]
  exact Lib.N27_1Fin.points_win (off_open U A).connectedComponentIn

/-- One cell. -/
theorem cell_law {U W : Window} (hU : ZBAdmissible U) (hWU : W ≤ U) {A : Layer} {l : ℝ} {z : ℂ}
    (hpW : points W = connectedComponentIn (points U \ A.trace) z) (hl : ∀ w ∈ points W, layerMean U A w = l)
    {Q : Measure (Fld U)} [IsProbabilityMeasure Q]
    (h1 : ∀ φ : Test U, ∫ T, cis (T φ) ∂Q =
      charGaussian (∫ z, layerMean U A z * φ z) (greenCov (points U \ A.trace) φ φ)) :
    Q.map (restrictField W) = gffLaw W (fun _ => l) := by
  have hWa := InteractingSLE.GFF.zbAdmissible_mono hWU hU
  refine Lib.N27_1Fin.map_eq_gff hWa (locInt_const _ _) (Lib.N26_1Fin.gff_of_char hWa (locInt_const _ _)
    (Lib.N2_3R.measurable_restrictField hWU) fun φ => ?_)
  have e : (asTest U φ : ℂ → ℝ) = φ := Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hWU)
  have h4 := h1 (asTest U φ)
  rw [e] at h4
  have h0 : ∀ z ∉ points W, φ z = 0 := fun z hz => by
    by_contra h
    exact hz (φ.tsupport_subset (subset_tsupport _ h))
  have h5 : greenCov (points U \ A.trace) φ φ = greenCov (points W) φ φ :=
    Lib.N21_3.zeroGFFTestCov_eq_of_isClopen_general W.isOpen
      (hpW.subset.trans (connectedComponentIn_subset _ _))
      (by show IsOpen (_ \ points W); rw [hpW]; exact isOpen_sdiff_component (off_open U A) _) h0
  have h6 : ∫ z, layerMean U A z * φ z = ∫ z, l * φ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show layerMean U A z * φ z = l * φ z
    by_cases hz : z ∈ points W
    · rw [hl z hz]
    · rw [h0 z hz, mul_zero, mul_zero]
  rw [h5, h6] at h4
  rw [← h4]
  refine integral_congr_ae (ae_of_all _ fun T => ?_)
  show cis (restrictField W T φ) = _
  rw [Lib.N2_3R.restrictField_apply hWU]

/-- The restriction of the field with law `Q` to `W` is a free field with mean `l`. -/
def FieldIn {U : Window} (Q : Measure (Fld U)) (W : Window) (l : ℝ) : Prop :=
  Q.map (restrictField W) = gffLaw W (fun _ => l)

/-- **The field in the cells**: given the set, a free field with the constant mean of the label. -/
theorem fibre_cell {U : Window} (hU : ZBAdmissible U) {c a b : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P) :
    ∀ᵐ x ∂P, ∀ i, CellIndex U x.2 i → FieldIn (fibre U P x.2) (cell U x.2 i) (x.2.label i) := by
  filter_upwards [fibre_char hU hP] with x h1 i hi
  exact cell_law hU (cell_le' U x.2 i) (points_cell hi) (fun w hw => layerMean_of_mem hw) h1

end CriticalFK.P202
