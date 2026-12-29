import CriticalFK.P321Law
import CriticalFK.P321Field
import CriticalFK.P206Coding
import IGBlueprint.Lib.N77_5FinPrdMix

/-! P321, part 5: L7.27, the refreshed field. The lateral field is moved by an independent Gaussian
multiple of a direction supported off the slab, and the old area constant is kept. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P321
open S01 S14

theorem refresh_fibre (hE : S01.E2_1) (b s : ℝ) {N : Set ((ShapeSample × ℝ) × ℝ)}
    (hN : MeasurableSet N) (h : ∀ᵐ p ∂shapeLaw.prod gam, (p, s) ∉ N) :
    ∀ᵐ p ∂shapeLaw.prod gam, refresh b (s, p) ∉ N := by
  have hm : Measurable (fun p : ShapeSample × ℝ => (p, s)) := measurable_id.prodMk measurable_const
  have hM : MeasurableSet ((fun p : ShapeSample × ℝ => (p, s)) ⁻¹' N) := hm hN
  have hL : 0 ≤ start b ⌊s⌋ := (Real.exp_pos _).le
  have H := pair_ae hE hL hM h
  filter_upwards [H] with p hp
  exact hp

theorem ae_swap {N : Set ((ShapeSample × ℝ) × ℝ)} (hN : MeasurableSet N)
    (h0 : ((shapeLaw.prod gam).prod gam) N = 0) :
    ∀ᵐ s ∂gam, ∀ᵐ p ∂shapeLaw.prod gam, (p, s) ∉ N := by
  have h1 := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 h0)
  have hs : MeasurableSet {x : (ShapeSample × ℝ) × ℝ | (x.1, x.2) ∉ N} := hN.compl
  exact (Measure.ae_ae_comm (p := fun (p : ShapeSample × ℝ) (s : ℝ) => (p, s) ∉ N) hs).1 h1

theorem refresh_ac (hE : S01.E2_1) (b : ℝ) :
    base.map (refresh b) ≪ (shapeLaw.prod gam).prod gam := by
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have hmr := measurable_refresh b
  have hs : MeasurableSet {x : ℝ × ShapeSample × ℝ | refresh b x ∉ N} := by
    have h := hmr hN
    exact h.compl
  have h2 : ∀ᵐ s ∂gam, ∀ᵐ p ∂shapeLaw.prod gam, refresh b (s, p) ∉ N :=
    (ae_swap hN h0).mono fun s hs => refresh_fibre hE b s hN hs
  have h3 : ∀ᵐ x ∂base, refresh b x ∉ N := (Measure.ae_prod_iff_ae_ae hs).2 h2
  rw [Measure.map_apply hmr hN]
  exact measure_eq_zero_iff_ae_notMem.2 h3

theorem shape_standard : StandardBorelSpace ShapeSample := by
  have i1 : StandardBorelSpace VectorPath :=
    inferInstanceAs (StandardBorelSpace (Fin 3 → MoT.HalfPath))
  exact inferInstanceAs (StandardBorelSpace (VectorPath × VectorPath × PlaneField))

theorem base_shape : base.map (fun x : ℝ × ShapeSample × ℝ => (x.2.1, x.1)) =
    shapeLaw.prod gam := by
  have e : (fun x : ℝ × ShapeSample × ℝ => (x.2.1, x.1)) =
      Prod.swap ∘ Prod.map id Prod.fst := rfl
  rw [e, ← Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst),
    ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.prod_swap]

/-- **L7.27, the refreshed field.** The only input is the critical area measure of the free field. -/
theorem L7_27_refresh_of (hE : CriticalFK.S01.E2_1) : CriticalFK.S14.L7_27_refresh := by
  have hU : IsProbabilityMeasure unitCylinderLaw :=
    (Measure.isProbabilityMeasure_map_iff measurable_translatedCritical.aemeasurable).2 inferInstance
  have hA : IsProbabilityMeasure arbitraryCylinderLaw :=
    (Measure.isProbabilityMeasure_map_iff measurable_fieldAt.aemeasurable).2 inferInstance
  refine ⟨by unfold unitPairFieldLaw; infer_instance,
    by unfold arbitraryPairFieldLaw; infer_instance, fun a b _ => ?_⟩
  let F : ℝ × ShapeSample × ℝ → CylinderField := fun x => translatedCriticalField (x.2.1, x.1)
  let G : ℝ × ShapeSample × ℝ → CylinderField := fun x => fieldAt (refresh b x)
  have hF : Measurable F :=
    measurable_translatedCritical.comp (measurable_snd.fst.prodMk measurable_fst)
  have hG : Measurable G := measurable_fieldAt.comp (measurable_refresh b)
  let Ψ : (ℝ × ShapeSample × ℝ) × S10.AuxiliaryField → FieldPair × FieldPair :=
    fun y => (Prod.map F id y, Prod.map G id y)
  have hF' := hF.prodMap (measurable_id (α := S10.AuxiliaryField))
  have hG' := hG.prodMap (measurable_id (α := S10.AuxiliaryField))
  have hΨ : Measurable Ψ := hF'.prodMk hG'
  have lF : base.map F = unitCylinderLaw := by
    unfold unitCylinderLaw
    rw [← base_shape, Measure.map_map measurable_translatedCritical
      (measurable_snd.fst.prodMk measurable_fst)]
    rfl
  have lG : base.map G ≪ arbitraryCylinderLaw := by
    have h := (refresh_ac hE b).map measurable_fieldAt
    rw [Measure.map_map measurable_fieldAt (measurable_refresh b)] at h
    exact h
  refine ⟨(base.prod S10.auxiliaryLaw).map Ψ,
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hΨ]
    change (base.prod S10.auxiliaryLaw).map (Prod.map F id) = _
    rw [← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id, lF]
    rfl
  · rw [Measure.map_map measurable_snd hΨ]
    change (base.prod S10.auxiliaryLaw).map (Prod.map G id) ≪ _
    rw [← Measure.map_prod_map _ _ hG measurable_id, Measure.map_id]
    exact lG.prod Measure.AbsolutelyContinuous.rfl
  · let i1 : StandardBorelSpace S10.AuxiliaryField := P206.auxiliary_standardBorel
    have i2 : StandardBorelSpace ShapeSample := shape_standard
    have i3 : Nonempty ShapeSample := ⟨zeroShapeSample⟩
    have i4 : Nonempty S10.AuxiliaryField := nonempty_of_isProbabilityMeasure S10.auxiliaryLaw
    refine Lib.N77_5FinPrd.ae_down hΨ (Eventually.of_forall fun y => ?_)
    have e : G y.1 = exteriorWeyl (diffFun b y.1) (F y.1) := fieldAt_refresh b y.1
    have hz : ∀ z ∈ cylinderSlab a b, diffFun b y.1 z = 0 := fun z hz => diffFun_slab y.1 hz
    refine ⟨rfl, ?_, diffFun b y.1, admissible_of_compact (diffFun_smooth b y.1)
      (diffFun_compact b y.1), diffFun_compact b y.1, diffFun_origin b y.1, hz, e⟩
    change SlabAgreement a b (F y.1) (G y.1)
    rw [e]
    exact slab_agree (diffFun_smooth b y.1).continuous hz _

end CriticalFK.P321
