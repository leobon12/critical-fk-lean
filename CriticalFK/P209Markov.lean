import CriticalFK.S10DefsField
import SupercriticalConformalCovariance.Markov.MarkovTheorem
import LQGMetric.Papers.DFGPS.L2_17Core2H
import IGBlueprint.Lib.N22_1FinFlat
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N21_2FinModA

/-! P209: the auxiliary field as the sum of an independent zero-boundary field in a
window `B` and a remainder; both are read as distributions on the whole plane. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric LQGMetric.MarkovExt SupercriticalConformalCovariance.Markov
open scoped ENNReal
namespace CriticalFK.P209

/-- A whole-plane GFF which vanishes on one test of mass one. -/
theorem exists_pinned (ρ : PlaneTest) (hρ : mass ρ = 1) :
    ∃ (P : Measure PlaneField) (h : PlaneField → PlaneField), IsProbabilityMeasure P ∧
      IsWholePlaneGFF h P ∧ ∀ ω, h ω ρ = 0 := by
  obtain ⟨hP, hG⟩ := IGBlueprint.Lib.N22_1Fin.wpLaw_spec
  refine ⟨_, fun h => LQGMetric.addConst h (-(h ρ)), hP,
    hG.addConst (c := fun h : PlaneField => -(h ρ)) (GFFInv.measurable_pair ρ).neg, fun h => ?_⟩
  rw [GFFInv.addConst_apply]
  have : (∫ x, ρ x) = 1 := hρ
  rw [this]; ring

/-- `φ` minus its mass times a fixed test of mass one, as a mean-zero test. -/
def neutral (ρ : PlaneTest) (hρ : mass ρ = 1) (φ : PlaneTest) : TestC0 :=
  ⟨φ - mass φ • ρ, by
    have h := IGBlueprint.Lib.N21_2.mass_sub_smul φ ρ (mass φ)
    rw [hρ, mul_one, sub_self] at h
    exact h⟩

theorem apply_neutral {ρ : PlaneTest} (hρ : mass ρ = 1) {T : PlaneField} (hT : T ρ = 0)
    (φ : PlaneTest) : T (neutral ρ hρ φ).1 = T φ := by
  show T (φ - mass φ • ρ) = T φ
  rw [map_sub, map_smul, hT, smul_zero, sub_zero]

/-- A plane test with support in `W`, read as a test of `W`. -/
def testIn (W : Window) (φ : PlaneTest) (h : tsupport φ ⊆ points W) : Test W :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩

theorem restrictTo_testIn {W : Window} (T : PlaneField) (φ : PlaneTest)
    (h : tsupport φ ⊆ points W) : restrictTo W T (testIn W φ h) = T φ := by
  show T _ = T φ
  congr 1
  ext z
  have h1 := TestFunction.monoCLM_apply (𝕜 := ℝ) (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := W) (Ω₂ := ⊤)
    (testIn W φ h)
  refine (congrFun h1 z).trans ?_
  rw [if_pos ⟨le_rfl, le_top⟩]
  rfl

theorem exists_unit_test {U : Window} (hU : (points U).Nonempty) :
    ∃ ρ : PlaneTest, mass ρ = 1 ∧ tsupport ρ ⊆ points U := by
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N21_2Fin.exists_mass_one (V := U) hU
  refine ⟨asTest ⊤ φ, by rw [IGBlueprint.Lib.N21_2.mass_asTest le_top, hφ], ?_⟩
  have e : (asTest (⊤ : Window) φ : ℂ → ℝ) = φ := by
    rw [IGBlueprint.Lib.N2_3R.asTest_eq le_top]
    funext z
    simp [IGBlueprint.Lib.N2_3R.incl, TestFunction.monoCLM_apply]
  rw [e]
  exact φ.tsupport_subset

theorem isZBExtField_map {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : Window}
    {X : Ω → PlaneField} (hX : CONF.IsZBExtField B X P) :
    CONF.IsZBExtField B (fun T : PlaneField => T) (P.map X) := by
  have hm := hX.measurable
  have hev : ∀ φ : PlaneTest, Measurable fun T : PlaneField => T φ := GFFInv.measurable_pair
  refine ⟨measurable_id, ⟨fun I => ?_⟩, fun φ => ?_, fun φ ψ => ?_⟩
  · have hF : Measurable fun T : PlaneField => I.restrict (fun φ : TestC => T φ) :=
      measurable_pi_iff.2 fun i => hev _
    refine ⟨hF.aemeasurable, ?_⟩
    rw [Measure.map_map hF hm]
    exact (hX.gaussian.hasGaussianLaw I).isGaussian_map
  · rw [integral_map hm.aemeasurable (hev φ).aestronglyMeasurable]
    exact hX.centered φ
  · rw [covariance_map (hev φ).aestronglyMeasurable (hev ψ).aestronglyMeasurable hm.aemeasurable]
    exact hX.covariance_eq φ ψ

/-- Joint independence of the full distributions, once both vanish on one unit test. -/
theorem indep_of_meanZero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ : PlaneTest} (hρ : mass ρ = 1) {X Y : Ω → PlaneField}
    (hX : ∀ ω, X ω ρ = 0) (hY : ∀ ω, Y ω ρ = 0)
    (h : IndepFun (fun ω (φ : TestC0) => X ω φ.1) (fun ω (φ : TestC0) => Y ω φ.1) P) :
    IndepFun X Y P := by
  have key : ∀ Z : Ω → PlaneField, (∀ ω, Z ω ρ = 0) →
      MeasurableSpace.comap Z inferInstance ≤
        MeasurableSpace.comap (fun ω (φ : TestC0) => Z ω φ.1) inferInstance := by
    intro Z hZ
    rw [← measurable_iff_comap_le]
    let F : Ω → TestC0 → ℝ := fun ω φ => Z ω φ.1
    let : MeasurableSpace Ω := MeasurableSpace.comap F inferInstance
    have hF : Measurable F := comap_measurable _
    refine GFFInv.measurable_distC_iff.2 fun φ => ?_
    have e : (fun ω => Z ω φ) = fun ω => F ω (neutral ρ hρ φ) := by
      funext ω; exact (apply_neutral hρ (hZ ω) φ).symm
    rw [e]
    exact (measurable_pi_apply (neutral ρ hρ φ)).comp hF
  rw [IndepFun_iff_Indep] at h ⊢
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h (key X hX)) (key Y hY)

theorem shuffle {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (κ : Measure C) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] :
    ((μ.prod ν).prod κ).map (fun p => ((p.1.1, p.2), p.1.2)) = (μ.prod κ).prod ν := by
  have h1 := measurePreserving_prodAssoc μ ν κ
  have h2 : MeasurePreserving (Prod.map id Prod.swap) (μ.prod (ν.prod κ)) (μ.prod (κ.prod ν)) :=
    (MeasurePreserving.id μ).prod Measure.measurePreserving_swap
  have h3 := (measurePreserving_prodAssoc μ κ ν).symm
  exact (h3.comp (h2.comp h1)).map_eq

theorem exists_resample {B U : Window} (hB : ZBAdmissible B)
    (hBU : Disjoint (closure (points B)) (points U)) (hU : (points U).Nonempty) :
    ∃ (Q₁ : Measure PlaneField) (Q₂ : Measure PlaneField),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      (Q₁.prod Q₂).map (fun p => reduceField S10.commonPeriod (p.1 + p.2)) = S10.auxiliaryLaw ∧
      CONF.IsZBExtField B (fun X : PlaneField => X) Q₂ ∧
      ∀ᵐ X ∂Q₂, ∀ φ : PlaneTest, tsupport φ ⊆ points U → X φ = 0 := by
  obtain ⟨ρ, hρ, hρU⟩ := exists_unit_test hU
  obtain ⟨P, h, hP, hh, hh0⟩ := exists_pinned ρ hρ
  obtain ⟨hz, hzm, hzae, hzs⟩ := exists_dist_version_zbExt_general hh hB
  let W : Window := Blueprint.toOpens (closure (B : Set ℂ))ᶜ isClosed_closure.isOpen_compl
  have hUW : points U ⊆ points W := fun z hz h' => (hBU.le_bot ⟨h', hz⟩).elim
  have hzU : ∀ ω, ∀ φ : PlaneTest, tsupport φ ⊆ points W → hz ω φ = 0 := fun ω φ hφ => by
    have h1 : restrictTo W (hz ω) = 0 := hzs ω
    rw [← restrictTo_testIn (hz ω) φ hφ, h1]; rfl
  let R : PlaneField → PlaneField := fun ω => h ω - hz ω
  have hRm : Measurable R := GFFInv.measurable_distC_iff.2 fun φ =>
    ((GFFInv.measurable_pair φ).comp hh.measurable).sub ((GFFInv.measurable_pair φ).comp hzm)
  have hind : IndepFun R hz P := by
    refine (indep_of_meanZero hρ (fun ω => hzU ω ρ (hρU.trans hUW)) (fun ω => ?_)
      (indepFun_version_complement_meanZero hh hB hzae)).symm
    show h ω ρ - hz ω ρ = 0
    rw [hh0, hzU ω ρ (hρU.trans hUW), sub_zero]
  let r := S10.commonPeriod
  have hr : 0 < r := S10.commonPeriod_pos
  let Pa := P.map R
  let Px := P.map hz
  have hPa : IsProbabilityMeasure Pa := (Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).2 hP
  have hPx : IsProbabilityMeasure Px := (Measure.isProbabilityMeasure_map_iff hzm.aemeasurable).2 hP
  have hadd : Measurable fun p : PlaneField × PlaneField => p.1 + p.2 :=
    GFFInv.measurable_distC_iff.2 fun φ =>
      ((GFFInv.measurable_pair φ).comp measurable_fst).add
        ((GFFInv.measurable_pair φ).comp measurable_snd)
  have hY : IsWholePlaneGFF (fun p : PlaneField × PlaneField => p.1 + p.2) (Pa.prod Px) := by
    refine LQGMetric.DFGPS.L217.isWholePlaneGFF_of_map_eq hadd hh ?_
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hRm.aemeasurable hzm.aemeasurable).1 hind,
      Measure.map_map hadd (hRm.prodMk hzm)]
    congr 1
    funext ω
    show h ω - hz ω + hz ω = h ω
    abel
  have hlaw := IGBlueprint.Lib.N25_2.wpField_eq_model hY hr
  let f : PlaneField × ℝ → PlaneField := fun p => LQGMetric.addConst p.1 (r * p.2)
  have hf : Measurable f := GFFInv.measurable_distC_iff.2 fun φ => by
    simp only [f, GFFInv.addConst_apply]
    exact ((GFFInv.measurable_pair φ).comp measurable_fst).add
      (measurable_const.mul (measurable_const.mul measurable_snd))
  have hred := IGBlueprint.Lib.N21_2.measurable_reduce r
  refine ⟨(Pa.prod S10.phaseLaw).map f, Px,
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance, hPx, ?_,
    isZBExtField_map (isZBExtField_general hh hB hzm hzae), ?_⟩
  · have e1 : ((Pa.prod S10.phaseLaw).map f).prod Px =
        ((Pa.prod S10.phaseLaw).prod Px).map (Prod.map f id) := by
      have h1 := Measure.map_prod_map (Pa.prod S10.phaseLaw) Px hf measurable_id
      rwa [Measure.map_id] at h1
    have hmodel := IGBlueprint.Lib.N25_2.measurable_model r hY.measurable
    have e2 : Measurable fun p : PlaneField × PlaneField =>
        reduceField S10.commonPeriod (p.1 + p.2) := hred.comp hadd
    rw [e1, Measure.map_map e2 (hf.prodMap measurable_id)]
    show _ = wpField r
    rw [hlaw, show (volume.restrict (Icc (0 : ℝ) 1)) = S10.phaseLaw from rfl,
      ← shuffle Pa S10.phaseLaw Px, Measure.map_map (hred.comp hmodel) (by fun_prop)]
    congr 1
    funext p
    show reduceField r _ = reduceField r _
    congr 1
    refine DFunLike.ext _ _ fun φ => ?_
    show LQGMetric.addConst p.1.1 (r * p.1.2) φ + p.2 φ =
      LQGMetric.addConst (p.1.1 + p.2) (r * p.1.2) φ
    rw [GFFInv.addConst_apply, GFFInv.addConst_apply]
    show _ = p.1.1 φ + p.2 φ + _
    ring
  · have hne : (points W).Nonempty := hU.mono hUW
    let : Fact (points W).Nonempty := ⟨hne⟩
    let : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn _
    have hms : MeasurableSet {T : PlaneField | restrictTo W T = 0} :=
      (measurable_restrictTo W) (measurableSet_singleton 0)
    have h1 : ∀ᵐ T ∂Px, restrictTo W T = 0 :=
      (ae_map_iff hzm.aemeasurable hms).2 (ae_of_all _ hzs)
    filter_upwards [h1] with T hT φ hφ
    rw [← restrictTo_testIn T φ (hφ.trans hUW), hT]; rfl

end CriticalFK.P209
