import CriticalFK.P11PoleCharts
import CriticalFK.P11SampleFacts

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P11
open ST2

def finiteCoordinate (p : Sphere) : ℂ := Classical.epsilon fun z => pt z = p

theorem measurable_finiteCoordinate : Measurable finiteCoordinate :=
  measurable_epsilon_inverse pt measurable_pt OnePoint.coe_injective

theorem finiteCoordinate_pt (z : ℂ) : finiteCoordinate (pt z) = z :=
  OnePoint.coe_injective (Classical.epsilon_spec (p := fun w => pt w = pt z) ⟨z, rfl⟩)

theorem pt_finiteCoordinate {p : Sphere} (hp : p ≠ pole) : pt (finiteCoordinate p) = p := by
  induction p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => exact congrArg pt (finiteCoordinate_pt z)

def FiniteMarks (p : Fin 3 → Sphere) : Prop := ∀ i, p i ≠ pole

theorem measurableSet_finiteMarks : MeasurableSet {p | FiniteMarks p} := by
  simp only [FiniteMarks, ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl

theorem threeMarks_finite {μ : Measure Sphere} [IsProbabilityMeasure μ]
    (hμ : μ {pole} = 0) : ∀ᵐ p ∂threeAreaMarks μ, FiniteMarks p := by
  have hne : ∀ᵐ x ∂μ, x ≠ pole := by
    simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using hμ
  have hpair : ∀ᵐ x ∂μ.prod μ, x.1 ≠ pole ∧ x.2 ≠ pole :=
    (Measure.quasiMeasurePreserving_fst.ae hne).and
      (Measure.quasiMeasurePreserving_snd.ae hne)
  have htriple : ∀ᵐ x ∂μ.prod (μ.prod μ), x.1 ≠ pole ∧ x.2.1 ≠ pole ∧ x.2.2 ≠ pole :=
    (Measure.quasiMeasurePreserving_fst.ae hne).and
      (Measure.quasiMeasurePreserving_snd.ae hpair)
  apply MoT.S15O3.ae_map_law measurable_triple.aemeasurable
  filter_upwards [htriple] with x hx
  intro i
  fin_cases i <;> simp_all

theorem sampling_finite (γ : ℝ) {P : Measure PlaneField}
    (harea : ∀ᵐ h ∂P, (MoT.planeArea γ h).map pt univ = 1) :
    ∀ᵐ s ∂P.bind (fun h => (threeAreaMarks ((MoT.planeArea γ h).map pt)).map
      (fun p => (h, p))), FiniteMarks s.2 := by
  apply ae_bind_of_measurable (marks_kernel_measurable γ).aemeasurable
    (measurable_snd measurableSet_finiteMarks)
  filter_upwards [harea] with h hh
  have : IsProbabilityMeasure ((MoT.planeArea γ h).map pt) := ⟨hh⟩
  apply MoT.S15O3.ae_map_law measurable_prodMk_left.aemeasurable
  apply threeMarks_finite
  rw [Measure.map_apply measurable_pt (measurableSet_singleton pole)]
  have he : pt ⁻¹' ({pole} : Set Sphere) = ∅ := by ext z; simp [pt, pole]
  rw [he, measure_empty]

def parameterData (v : Fin 3 → ℂ) : ℂ × ℂ × ℂ :=
  (v 2, ((v 1 - v 2) / (v 1 - v 0)) * (v 2 - v 0), (v 1 - v 2) / (v 1 - v 0))

def parameters (v : Fin 3 → ℂ) : PoleParameters :=
  if h : (parameterData v).2.1 ≠ 0 then ⟨parameterData v, h⟩ else ⟨(0, 1, 0), one_ne_zero⟩

theorem measurable_parameters : Measurable parameters := by
  have hm : Measurable parameterData := by unfold parameterData; fun_prop
  have he : (fun v => (parameters v).val) =
      fun v => if (parameterData v).2.1 ≠ 0 then parameterData v else (0, 1, 0) := by
    funext v
    unfold parameters
    split <;> rfl
  apply Measurable.subtype_mk
  change Measurable (fun v => (parameters v).val)
  rw [he]
  exact Measurable.ite ((measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp hm))
    measurable_const).compl) hm measurable_const

theorem parameterData_nonzero {v : Fin 3 → ℂ} (hv : Function.Injective v) :
    (parameterData v).2.1 ≠ 0 := by
  apply mul_ne_zero
  · exact div_ne_zero (sub_ne_zero.2 (fun h => (by decide : (1 : Fin 3) ≠ 2) (hv h)))
      (sub_ne_zero.2 (fun h => (by decide : (1 : Fin 3) ≠ 0) (hv h)))
  · exact sub_ne_zero.2 (fun h => (by decide : (2 : Fin 3) ≠ 0) (hv h))

theorem parameters_values {v : Fin 3 → ℂ} (hv : Function.Injective v) :
    (parameters v).1 = parameterData v := by
  simp only [parameters, dif_pos (parameterData_nonzero hv)]

theorem poleHomeomorph_marks {v : Fin 3 → ℂ} (hv : Function.Injective v) :
    ∀ i, poleHomeomorph (parameters v) (standardMarks i) = pt (v i) := by
  have hyx : v 1 - v 0 ≠ 0 := sub_ne_zero.2 fun h => (by decide : (1 : Fin 3) ≠ 0) (hv h)
  have hyz : v 1 - v 2 ≠ 0 := sub_ne_zero.2 fun h => (by decide : (1 : Fin 3) ≠ 2) (hv h)
  have hzx : v 2 - v 0 ≠ 0 := sub_ne_zero.2 fun h => (by decide : (2 : Fin 3) ≠ 0) (hv h)
  have hp : (v 1 - v 2) / (v 1 - v 0) ≠ 0 := div_ne_zero hyz hyx
  have ho : 1 - (v 1 - v 2) / (v 1 - v 0) ≠ 0 := by
    rw [sub_ne_zero, ne_comm]
    intro he
    have he' := (div_eq_one_iff_eq hyx).1 he
    apply hzx
    linear_combination -he'
  intro i
  rw [poleHomeomorph_values, parameters_values hv]
  fin_cases i
  · change P10.frac (v 2) _ 1 _ (pt 0) = pt (v 0)
    simp only [P10.frac_pt, parameterData, mul_zero, zero_add]
    rw [ite_eq_right (neg_ne_zero.mpr hp)]
    congr 1
    field_simp
    ring
  · change P10.frac (v 2) _ 1 _ (pt 1) = pt (v 1)
    simp only [P10.frac_pt, parameterData,
      mul_one, ← sub_eq_add_neg, ho, ite_false]
    congr 1
    apply (div_eq_iff ho).2
    field_simp
    ring
  · simp [standardMarks, P10.frac_pole, parameterData]

theorem normalizingMap_finite {p : Fin 3 → Sphere} (hp : DistinctMarks p) (hf : FiniteMarks p) :
    normalizingMap p = poleHomeomorph (parameters (fun i => finiteCoordinate (p i))) := by
  have hv : Function.Injective (fun i => finiteCoordinate (p i)) := by
    intro i j he
    apply hp
    simpa only [pt_finiteCoordinate (hf i), pt_finiteCoordinate (hf j)] using congrArg pt he
  symm
  apply normalizingMap_unique hp _ (poleHomeomorph_mobius _)
  intro i
  rw [poleHomeomorph_marks hv, pt_finiteCoordinate (hf i)]

theorem measurable_finite_parameters : Measurable fun p : Fin 3 → Sphere =>
    parameters (fun i => finiteCoordinate (p i)) := by
  apply measurable_parameters.comp
  exact Measurable.of_eval fun i => measurable_finiteCoordinate.comp (measurable_pi_apply i)

theorem aemeasurable_sample_recoordinate (γ : ℝ) {P : Measure (PlaneField × (Fin 3 → Sphere))}
    (hd : ∀ᵐ s ∂P, DistinctMarks s.2) (hf : ∀ᵐ s ∂P, FiniteMarks s.2) :
    AEMeasurable (fun s => recoordinate (MoT.Q γ) (scalarize (MoT.Q γ) s.1)
      (normalizingMap s.2)) P := by
  have hm : Measurable fun s : PlaneField × (Fin 3 → Sphere) =>
      recoordinate (MoT.Q γ) (scalarize (MoT.Q γ) s.1)
        (poleHomeomorph (parameters (fun i => finiteCoordinate (s.2 i)))) := by
    have h1 : Measurable fun s : PlaneField × (Fin 3 → Sphere) =>
        scalarize (MoT.Q γ) s.1 := (measurable_scalarize _).comp measurable_fst
    have h2 : Measurable fun s : PlaneField × (Fin 3 → Sphere) =>
        parameters (fun i => finiteCoordinate (s.2 i)) :=
      measurable_finite_parameters.comp measurable_snd
    apply Measurable.comp (g := fun x : HMinusOne × PoleParameters =>
      recoordinate (MoT.Q γ) x.1 (poleHomeomorph x.2))
      (f := fun s : PlaneField × (Fin 3 → Sphere) =>
        (scalarize (MoT.Q γ) s.1, parameters (fun i => finiteCoordinate (s.2 i))))
    · exact measurable_pole_recoordinate γ
    · exact h1.prodMk h2
  apply hm.aemeasurable.congr
  filter_upwards [hd, hf] with s hs ht
  rw [normalizingMap_finite hs ht]

end CriticalFK.P11
