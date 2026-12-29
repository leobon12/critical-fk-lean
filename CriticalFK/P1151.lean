import CriticalFK.P1096Plan
import CriticalFK.P1128Scalar
import CriticalFK.P202SideLaw

/-! P1151: the restricted field of the addressed parent, conditional only on
the parent code, is a fresh field. The scalar identity over the addresses is
`P1128.integral_nodeGap`; here it is disintegrated for a countable family of
tests and extended to all tests of the random parent domain. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical
open InteractingSLE.GFF (testIncl coe_testIncl)
namespace CriticalFK.P1151
open S10 P801 P1096 P38

/-- The codes of active parents which contain the support of the test. -/
def good {U : Window} (φ : Test U) : Set ParentCode :=
  {p | p.2 = true ∧ p.1.1 ≤ U ∧ tsupport φ ⊆ points p.1.1}

theorem measurableSet_good {U : Window} (hU : Bornology.IsBounded (points U)) (φ : Test U) :
    MeasurableSet (good φ) :=
  (measurableSet_eq_fun measurable_snd measurable_const).inter
    ((measurable_fst.fst (Lib.N25_1.measurableSet_le_window U)).inter
      (measurable_fst.fst (P1128.measurableSet_support hU φ)))

def val {U : Window} (φ : Test U) (p : Window × ℝ) : ℂ :=
  charGaussian (p.2 * ∫ z, φ z) (greenCov (points p.1) φ φ)

/-- The scalar identity on the sample space of a marked parent. -/
theorem integral_parent (hF : S43.U6_1a) (X : ParentSample) (φ : Test X.U)
    {B : Set ParentCode} (hB : MeasurableSet B) :
    ∫ ω in X.parent ⁻¹' (B ∩ good φ), P1128.gap φ (X.parent ω).1 (X.h ω) ∂X.P = 0 := by
  let E : Set (Window × ℝ) := {q | (q, true) ∈ B}
  have hE : MeasurableSet E := (measurable_id.prodMk measurable_const) hB
  have h0 := P1128.integral_nodeGap hF.1 hE X.s X.U X.bounded X.c φ
  rw [← X.law_h, integral_map X.measurable_h.aemeasurable
    (P1128.aestronglyMeasurable_nodeGap hF.1 X.bounded.2 X.s hE φ X.c _)] at h0
  rw [← integral_indicator (X.measurable_parent_ambient
    (hB.inter (measurableSet_good X.bounded.2 φ))), ← h0]
  refine integral_congr_ae ?_
  filter_upwards [X.parent_spec, X.ae_parent_subset] with ω hω hle
  have h1 : (X.parent ω).1 = nodeState X.U X.c (X.h ω) X.s := by
    rw [hω]; exact s43_nodeState _ _ _ _
  have h2 : (X.parent ω).2 = true ↔ ActiveNode X.U X.c (X.h ω) X.s := by
    rw [hω]
    exact decide_eq_true_iff.trans (s43_activeNode _ _ _ _)
  unfold P1128.nodeGap
  rw [← h1]
  refine P1128.indicator_ite _ (fun ω => P1128.gap φ (X.parent ω).1 (X.h ω)) ω ?_
  rw [← h2]
  constructor
  · rintro ⟨hb, ha, -, ht⟩
    refine ⟨ha, ?_, ht⟩
    show ((X.parent ω).1, true) ∈ B
    rw [← ha]; exact hb
  · rintro ⟨ha, hb, ht⟩
    refine ⟨?_, ha, hle, ht⟩
    have hb' : ((X.parent ω).1, true) ∈ B := hb
    rw [← ha] at hb'; exact hb'

/-- One test: its character on almost every fibre. -/
theorem fibre_one (hF : S43.U6_1a) (X : ParentSample) (φ : Test X.U) :
    ∀ᵐ x ∂X.P, X.parent x ∈ good φ →
      ∫ y, cis (X.h y φ) ∂X.law x = val φ (X.parent x).1 := by
  have hUa := P202.admissible_of_dirichlet (Or.inl X.bounded)
  have hD := measurableSet_good X.bounded.2 φ
  have hpm := X.measurable_parent_ambient
  have : IsProbabilityMeasure (X.P.map X.parent) :=
    (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).2 inferInstance
  have hcm : Measurable fun y => cis (X.h y φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply φ).comp X.measurable_h)
  let ν := (X.P.map X.parent).restrict (good φ)
  let f : ParentCode → ℂ := fun p => ∫ y, cis (X.h y φ) ∂X.fibre p
  have hfm : StronglyMeasurable f :=
    (hcm.comp (measurable_snd (α := ParentCode))).stronglyMeasurable.integral_kernel_prod_right'
      (κ := X.fibre)
  have hfi : Integrable f ν := Integrable.of_bound hfm.aestronglyMeasurable 1
    (ae_of_all _ fun p => by
      refine (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)).trans ?_
      simp)
  have hle : ∀ᵐ W ∂ν.map (fun p => p.1.1), W ≤ X.U :=
    (ae_map_iff measurable_fst.fst.aemeasurable (Lib.N25_1.measurableSet_le_window X.U)).2
      ((ae_restrict_mem hD).mono fun p hp => hp.2.1)
  have hv := (Lib.N25_1.aemeasurable_greenCov_window hle φ).comp_measurable measurable_fst.fst
  have hGm : AEStronglyMeasurable (fun p : ParentCode => val φ p.1) ν :=
    (P1128.continuous_charGaussian.measurable.comp_aemeasurable
      ((measurable_fst.snd.mul_const _).aemeasurable.prodMk hv)).aestronglyMeasurable
  have hGi : Integrable (fun p : ParentCode => val φ p.1) ν := Integrable.of_bound hGm 1
    ((ae_restrict_mem hD).mono fun p hp =>
      P202.norm_charGaussian_le _ (Lib.N26_1Fin.greenCov_nonneg hUa hp.2.1 φ))
  have hj : X.P.map X.parent ⊗ₘ X.fibre = X.P.map (fun x => (X.parent x, x)) := by
    have : Nonempty X.Ω := nonempty_of_isProbabilityMeasure X.P
    exact compProd_map_condDistrib hpm.aemeasurable aemeasurable_id
  have key : f =ᵐ[ν] fun p => val φ p.1 := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq f _ hfi hGi fun B hB _ => ?_
    have hBD := hB.inter hD
    have hi : Integrable (fun x : ParentCode × X.Ω => cis (X.h x.2 φ))
        ((X.P.map X.parent) ⊗ₘ X.fibre) :=
      Integrable.of_bound (hcm.comp measurable_snd).aestronglyMeasurable 1
        (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)
    have h1 : ∫ p in B ∩ good φ, f p ∂X.P.map X.parent =
        ∫ ω in X.parent ⁻¹' (B ∩ good φ), cis (X.h ω φ) ∂X.P := by
      have h2 : ∫ p in B ∩ good φ, f p ∂X.P.map X.parent =
          ∫ x in (B ∩ good φ) ×ˢ univ, cis (X.h x.2 φ) ∂((X.P.map X.parent) ⊗ₘ X.fibre) := by
        rw [Measure.setIntegral_compProd hBD MeasurableSet.univ hi.integrableOn]
        simp only [Measure.restrict_univ]
        rfl
      rw [h2, hj, setIntegral_map (f := fun x : ParentCode × X.Ω => cis (X.h x.2 φ))
        (hBD.prod MeasurableSet.univ) (hcm.comp measurable_snd).aestronglyMeasurable
        (show Measurable fun x => (X.parent x, x) from hpm.prodMk measurable_id).aemeasurable]
      refine setIntegral_congr_set (Eventually.of_forall fun x => propext ?_)
      show (X.parent x, x) ∈ (B ∩ good φ) ×ˢ univ ↔ X.parent x ∈ B ∩ good φ
      simp
    have hr : ν.restrict B = (X.P.map X.parent).restrict (B ∩ good φ) :=
      Measure.restrict_restrict hB
    have hGm' : AEStronglyMeasurable (fun p : ParentCode => val φ p.1)
        ((X.P.map X.parent).restrict (B ∩ good φ)) := by rw [← hr]; exact hGm.restrict
    rw [hr, h1]
    have h3 : ∫ p in B ∩ good φ, val φ p.1 ∂X.P.map X.parent =
        ∫ ω in X.parent ⁻¹' (B ∩ good φ), val φ (X.parent ω).1 ∂X.P := by
      rw [Measure.restrict_map hpm hBD] at hGm' ⊢
      exact integral_map hpm.aemeasurable hGm'
    rw [h3]
    have h4 := integral_parent hF X φ hB
    have i1 : Integrable (fun ω => cis (X.h ω φ))
        (X.P.restrict (X.parent ⁻¹' (B ∩ good φ))) :=
      Integrable.of_bound hcm.aestronglyMeasurable 1
        (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)
    have i2 : Integrable (fun ω => val φ (X.parent ω).1)
        (X.P.restrict (X.parent ⁻¹' (B ∩ good φ))) := by
      rw [Measure.restrict_map hpm hBD] at hGm'
      exact Integrable.of_bound (hGm'.comp_measurable hpm) 1
        ((ae_restrict_mem (hpm hBD)).mono fun ω hω =>
          P202.norm_charGaussian_le _ (Lib.N26_1Fin.greenCov_nonneg hUa hω.2.2.1 φ))
    exact sub_eq_zero.1 ((integral_sub i1 i2).symm.trans h4)
  exact ae_of_ae_map hpm.aemeasurable ((ae_restrict_iff' hD).1 key)

/-- The law of the restricted field, for every active parent. -/
theorem fibre_law (hF : S43.U6_1a) (X : ParentSample) :
    ∀ᵐ x ∂X.P, (X.parent x).2 = true →
      (X.law x).map (fun y => restrictField (X.parent x).1.1 (X.h y)) =
        gffLaw (X.parent x).1.1 (fun _ => (X.parent x).1.2) := by
  have h1 : ∀ᵐ x ∂X.P, ∀ F : Finset (ℕ × ℕ), ∀ j : ℕ × ℕ,
      X.parent x ∈ good (testIncl (P202.fb F) X.U (distGen (P202.fb F) j)) →
      ∫ y, cis (X.h y (testIncl (P202.fb F) X.U (distGen (P202.fb F) j))) ∂X.law x =
        val (testIncl (P202.fb F) X.U (distGen (P202.fb F) j)) (X.parent x).1 :=
    ae_all_iff.2 fun F => ae_all_iff.2 fun j => fibre_one hF X _
  filter_upwards [h1, X.ae_parent_subset, X.ae_bounded_of_active hF] with x h2 hVU hb ha
  set V := (X.parent x).1.1 with hV
  set l := (X.parent x).1.2 with hl
  have hVa : ZBAdmissible V := P202.admissible_of_dirichlet (Or.inl (hb ha))
  refine Lib.N27_1Fin.map_eq_gff hVa (P202.locInt_const _ _)
    (Lib.N26_1Fin.gff_of_char hVa (P202.locInt_const _ _)
      ((Lib.N2_3R.measurable_restrictField hVU).comp X.measurable_h) fun φ => ?_)
  obtain ⟨F, hFs, hFV⟩ :=
    P202.exists_fb φ.hasCompactSupport.isCompact V.isOpen φ.tsupport_subset
  have hle : P202.fb F ≤ V := (P202.fb_sub_kb F).trans hFV
  let φ' : Test (P202.fb F) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hFs⟩
  obtain ⟨j, hj⟩ := Lib.N27_1Fin.exists_seq_test φ'
  let ψ : ℕ → Test V := fun i => testIncl (P202.fb F) V (distGen (P202.fb F) (j i))
  have hψ : Tendsto ψ atTop (𝓝 φ) := by
    have h3 := ((testIncl (P202.fb F) V).continuous.tendsto φ').comp hj
    have e : testIncl (P202.fb F) V φ' = φ :=
      TestFunction.ext fun z => by rw [coe_testIncl hle]; rfl
    rwa [e] at h3
  have hco : ∀ i, (testIncl (P202.fb F) X.U (distGen (P202.fb F) (j i)) : ℂ → ℝ) = ψ i :=
    fun i => by rw [coe_testIncl (hle.trans hVU), coe_testIncl hle]
  have hev : ∀ i, testIncl (P202.fb F) X.U (distGen (P202.fb F) (j i)) =
      testIncl V X.U (ψ i) := fun i => TestFunction.ext fun z => by
    rw [hco, coe_testIncl hVU]
  have h4 : ∀ i, ∫ y, cis (X.h y (testIncl V X.U (ψ i))) ∂X.law x =
      charGaussian (∫ z, l * ψ i z) (greenCov (points V) (ψ i) (ψ i)) := fun i => by
    have h5 := h2 F (j i) ⟨ha, hVU, by rw [hco]; exact (ψ i).tsupport_subset⟩
    rw [← hev, h5, integral_const_mul]
    unfold val
    rw [hco]
  have h5 := Lib.N27_1Fin.tendsto_cov (A := V) hVa le_rfl hψ
  have h6 : Tendsto (fun i => ∫ z, l * ψ i z) atTop (𝓝 (∫ z, l * φ z)) := by
    simp only [← Lib.N25_2.regular_apply (P202.locInt_const l (points V))]
    exact ((regular V fun _ => l).continuous.tendsto φ).comp hψ
  have h7 := (P1128.continuous_charGaussian.tendsto _).comp (h6.prodMk_nhds h5)
  have hφ : ∀ h : Fld X.U, restrictField V h φ = h (testIncl V X.U φ) := fun h => by
    rw [Lib.N25_2.restrictField_eq hVU]; rfl
  simp only [hφ]
  have h8 : Tendsto (fun i => ∫ y, cis (X.h y (testIncl V X.U (ψ i))) ∂X.law x) atTop
      (𝓝 (∫ y, cis (X.h y (testIncl V X.U φ)) ∂X.law x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le)
      (ae_of_all _ fun y => ?_)
    · exact (Lib.N27_1Fin.cis_cont.measurable.comp
        ((measurable_distOn_apply _).comp X.measurable_h)).aestronglyMeasurable
    · exact (Lib.N27_1Fin.cis_cont.tendsto _).comp (((X.h y).continuous.tendsto _).comp
        (((testIncl V X.U).continuous.tendsto φ).comp hψ))
  exact tendsto_nhds_unique h8 (h7.congr fun i => (h4 i).symm)

/-- **The handed-in statement.** -/
theorem Gap2_of : P1096.Gap2 := by
  intro hF X
  filter_upwards [X.ae_active_of_positive, fibre_law hF X] with x ha hl hp
  exact hl (ha hp)

#print axioms Gap2_of

end CriticalFK.P1151
