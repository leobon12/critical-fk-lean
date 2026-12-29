import CriticalFK.P1073Kernels
import CriticalFK.P202Lift

/-! P1206, 2: conditional law of a field of the plane given a record with a bounded
random window; the bound on the window is random. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open InteractingSLE.GFF (testIncl coe_testIncl)
namespace CriticalFK.P1206
open LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N37_4Fin
open IGBlueprint.Lib.N27_1Fin (cis_cont norm_cis_one exists_seq_test tendsto_cov)

def bl (N : ℕ) : Window := ⟨ball 0 ((N : ℝ) + 1), isOpen_ball⟩

theorem bl_adm (N : ℕ) : ZBAdmissible (bl N) := zbAdmissible_of_isBounded isBounded_ball

theorem exists_bl {A B : Set ℂ} (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    ∃ N, A ⊆ points (bl N) ∧ B ⊆ points (bl N) := by
  obtain ⟨R, hR⟩ := (hA.union hB).subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have h : A ∪ B ⊆ points (bl N) := hR.trans (closedBall_subset_ball (by linarith))
  exact ⟨N, subset_union_left.trans h, subset_union_right.trans h⟩

theorem cont_char : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
  unfold charGaussian; fun_prop

theorem meas_cis {U : Window} (φ : Test U) : Measurable fun T : Fld U => cis (T φ) :=
  cis_cont.measurable.comp (measurable_distOn_apply φ)

section
variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P]
  {L : Ω → PlaneField} {r : Ω → X}

/-- The conditional law and its characters. -/
theorem kern {g : X → PlaneField} {A : X → Window} (hL : Measurable L) (hr : Measurable r)
    (hg : Measurable g) (ha : Measurable A)
    (hb : ∀ᵐ x ∂P.map r, Bornology.IsBounded (points (A x)))
    (hc : ∀ B, MeasurableSet B → ∀ φ : PlaneTest,
      (∫ ω in r ⁻¹' B, cis (L ω φ) ∂P) =
        ∫ ω in r ⁻¹' B, charGaussian (g (r ω) φ) (greenCov (points (A (r ω))) φ φ) ∂P) :
    ∃ K : Kernel X PlaneField, IsMarkovKernel K ∧
      P.map (fun ω => (r ω, L ω)) = (P.map r) ⊗ₘ K ∧
      ∀ᵐ x ∂P.map r, Gau (A x) (K x) id (g x) := by
  let : StandardBorelSpace PlaneField := standardBorelSpace_distOn ⊤
  have : Nonempty PlaneField := ⟨0⟩
  let K := condDistrib L r P
  have hj : P.map (fun ω => (r ω, L ω)) = (P.map r) ⊗ₘ K :=
    (compProd_map_condDistrib hr.aemeasurable hL.aemeasurable).symm
  refine ⟨K, inferInstance, hj, ?_⟩
  have msm (φ : PlaneTest) : StronglyMeasurable fun x => ∫ T, cis (T φ) ∂K x :=
    ((meas_cis φ).comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := K)
  let F : ℕ → Set X := fun N => {x | A x ≤ bl N}
  have hF : ∀ N, MeasurableSet (F N) := fun N => ha (N25_1.measurableSet_le_window (bl N))
  have key (N : ℕ) (φ : Test (bl N)) : ∀ᵐ x ∂P.map r, x ∈ F N →
      (∫ T, cis (T (testIncl (bl N) ⊤ φ)) ∂K x) =
        charGaussian (g x (testIncl (bl N) ⊤ φ)) (greenCov (points (A x)) φ φ) := by
    rw [← ae_restrict_iff' (hF N)]
    set ν := (P.map r).restrict (F N) with hν
    have hA : ∀ᵐ x ∂ν, A x ≤ bl N := ae_restrict_mem (hF N)
    have hAU : ∀ᵐ W ∂ν.map A, W ≤ bl N :=
      (ae_map_iff ha.aemeasurable (N25_1.measurableSet_le_window (bl N))).2 hA
    have hv := (N25_1.aemeasurable_greenCov_window hAU φ).comp_measurable ha
    have hm := (measurable_distOn_apply (testIncl (bl N) ⊤ φ)).comp hg
    have hcm : AEMeasurable (fun x => charGaussian (g x (testIncl (bl N) ⊤ φ))
        (greenCov (points (A x)) φ φ)) ν :=
      cont_char.measurable.comp_aemeasurable (hm.aemeasurable.prodMk hv)
    have i1 : Integrable (fun x => ∫ T, cis (T (testIncl (bl N) ⊤ φ)) ∂K x) ν :=
      Integrable.of_bound (msm _).aestronglyMeasurable 1 (ae_of_all _ fun x => by
        refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun T => (norm_cis_one _).le)).trans ?_
        simp)
    have i2 : Integrable (fun x => charGaussian (g x (testIncl (bl N) ⊤ φ))
        (greenCov (points (A x)) φ φ)) ν := by
      apply Integrable.of_bound hcm.aestronglyMeasurable 1
      filter_upwards [hA] with x hx
      exact P201.norm_charG (N26_1Fin.greenCov_nonneg (bl_adm N) hx φ)
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ i1 i2 fun B hB _ => ?_
    have hBF : MeasurableSet (B ∩ F N) := hB.inter (hF N)
    have hcm' := hcm.aestronglyMeasurable
    rw [Measure.restrict_restrict hB]
    have h1 := hc _ hBF (testIncl (bl N) ⊤ φ)
    have hcm2 : AEStronglyMeasurable (fun x => charGaussian (g x (testIncl (bl N) ⊤ φ))
        (greenCov (points (A x)) φ φ)) ((P.map r).restrict (B ∩ F N)) :=
      hcm'.mono_measure (by rw [hν]; exact Measure.restrict_mono inter_subset_right le_rfl)
    have h2 : ∫ x in B ∩ F N, charGaussian (g x (testIncl (bl N) ⊤ φ))
        (greenCov (points (A x)) φ φ) ∂P.map r =
        ∫ ω in r ⁻¹' (B ∩ F N), charGaussian (g (r ω) (testIncl (bl N) ⊤ φ))
          (greenCov (points (A (r ω))) φ φ) ∂P := by
      rw [Measure.restrict_map hr hBF] at hcm2 ⊢
      exact integral_map hr.aemeasurable hcm2
    rw [h2]
    have e0 : (testIncl (bl N) ⊤ φ : ℂ → ℝ) = φ := coe_testIncl le_top φ
    simp only [e0] at h1
    rw [← h1]
    have he : (∫ ω in r ⁻¹' (B ∩ F N), cis (L ω (testIncl (bl N) ⊤ φ)) ∂P) =
        ∫ z in (B ∩ F N) ×ˢ (univ : Set PlaneField), cis (z.2 (testIncl (bl N) ⊤ φ))
          ∂(P.map r) ⊗ₘ K := by
      rw [← hj, setIntegral_map (f := fun z : X × PlaneField => cis (z.2 (testIncl (bl N) ⊤ φ)))
        (hBF.prod MeasurableSet.univ) ((meas_cis _).comp measurable_snd).aestronglyMeasurable
        (hr.prodMk hL).aemeasurable]
      refine setIntegral_congr_set (Eventually.of_forall fun ω => propext ?_)
      simp
    rw [he, Measure.setIntegral_compProd
      (f := fun z : X × PlaneField => cis (z.2 (testIncl (bl N) ⊤ φ)))
      hBF MeasurableSet.univ (Integrable.of_bound ((meas_cis _).comp measurable_snd).aestronglyMeasurable
        1 (ae_of_all _ fun z => (norm_cis_one _).le)).integrableOn]
    simp only [Measure.restrict_univ]
  have hall : ∀ᵐ x ∂P.map r, ∀ N j, x ∈ F N →
      (∫ T, cis (T (testIncl (bl N) ⊤ (distGen (bl N) j))) ∂K x) =
        charGaussian (g x (testIncl (bl N) ⊤ (distGen (bl N) j)))
          (greenCov (points (A x)) (distGen (bl N) j) (distGen (bl N) j)) :=
    ae_all_iff.2 fun N => ae_all_iff.2 fun j => key N _
  filter_upwards [hall, hb] with x hx hbx φ
  obtain ⟨N, hN1, hN2⟩ := exists_bl hbx φ.hasCompactSupport.isCompact.isBounded
  let φ' : Test (bl N) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hN2⟩
  have e : testIncl (bl N) ⊤ φ' = φ := by
    ext z; rw [coe_testIncl le_top]; rfl
  obtain ⟨j, hj⟩ := exists_seq_test φ'
  have hv := tendsto_cov (bl_adm N) hN1 hj
  have hj2 : Tendsto (fun i => testIncl (bl N) ⊤ (distGen (bl N) (j i))) atTop (𝓝 φ) := by
    have := ((testIncl (bl N) ⊤).continuous.tendsto φ').comp hj
    rwa [e] at this
  have hm := ((g x).continuous.tendsto φ).comp hj2
  have hlim := (cont_char.tendsto _).comp (hm.prodMk_nhds hv)
  have hi := tendsto_chars (μ := K x) hj2 1
  simp only [one_mul] at hi
  exact tendsto_nhds_unique hi (hlim.congr fun n => (hx N (j n) hN1).symm)

variable {K : Kernel X PlaneField} [IsMarkovKernel K]

/-- Any almost sure property of the field, measurable or not, holds in the fibres. -/
theorem ae_fibre [StandardBorelSpace Ω] [Nonempty Ω] (hL : Measurable L) (hr : Measurable r)
    (hj : P.map (fun ω => (r ω, L ω)) = (P.map r) ⊗ₘ K) {Q : PlaneField → Prop}
    (hQ : ∀ᵐ ω ∂P, Q (L ω)) : ∀ᵐ x ∂P.map r, ∀ᵐ h ∂K x, Q h := by
  let : StandardBorelSpace PlaneField := standardBorelSpace_distOn ⊤
  have h1 : ∀ᵐ h ∂P.map L, Q h := P202.ae_map_of hL hQ
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have h2 : ∀ᵐ ω ∂P, L ω ∉ T :=
    ae_of_ae_map hL.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hT0)
  have h3 : ∀ᵐ z ∂(P.map r) ⊗ₘ K, z.2 ∉ T := by
    rw [← hj]
    exact (ae_map_iff (hr.prodMk hL).aemeasurable (measurable_snd hTm.compl)).2 h2
  filter_upwards [Measure.ae_ae_of_ae_compProd h3] with x hx
  exact hx.mono fun h hh => not_not.1 fun hn => hh (hT hn)

theorem ae_joint (hL : Measurable L) (hr : Measurable r)
    (hj : P.map (fun ω => (r ω, L ω)) = (P.map r) ⊗ₘ K) {S : Set (X × PlaneField)}
    (hS : MeasurableSet S) (h : ∀ᵐ x ∂P.map r, ∀ᵐ k ∂K x, (x, k) ∈ S) :
    ∀ᵐ ω ∂P, (r ω, L ω) ∈ S := by
  have h1 := Measure.ae_compProd_of_ae_ae (p := fun z => z ∈ S) hS h
  rw [← hj] at h1
  exact ae_of_ae_map (hr.prodMk hL).aemeasurable h1

theorem int_joint (hL : Measurable L) (hr : Measurable r)
    (hj : P.map (fun ω => (r ω, L ω)) = (P.map r) ⊗ₘ K) {f : PlaneField → ℂ}
    (hf : Measurable f) (h1 : ∀ k, ‖f k‖ ≤ 1) :
    ∫ ω, f (L ω) ∂P = ∫ ω, ∫ k, f k ∂K (r ω) ∂P := by
  have hm : Measurable fun z : X × PlaneField => f z.2 := hf.comp measurable_snd
  have e1 : ∫ ω, f (L ω) ∂P = ∫ z, f z.2 ∂(P.map r) ⊗ₘ K := by
    rw [← hj, integral_map (hr.prodMk hL).aemeasurable hm.aestronglyMeasurable]
  rw [e1, Measure.integral_compProd (f := fun z : X × PlaneField => f z.2)
    (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => h1 _))]
  exact integral_map hr.aemeasurable
    (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).aestronglyMeasurable
end
end CriticalFK.P1206
