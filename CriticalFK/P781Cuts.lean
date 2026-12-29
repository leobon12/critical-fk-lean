import CriticalFK.P781Sets
import CriticalFK.P781Field
import CriticalFK.P781Length
import CriticalFK.P282Chart

/-! P781, part 6: `InteriorCut` with an injective chart is a coded relation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P781
open S08 ST3

instance strip_standard : StandardBorelSpace S04.StripField := LQGMetric.standardBorelSpace_distOn _
instance finiteC_standard : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
instance finiteS_standard : StandardBorelSpace (FiniteMeasure Sphere) := P189.finite_standard
instance disk_standard : StandardBorelSpace S04.DiskState :=
  inferInstanceAs (StandardBorelSpace (S04.StripField × FiniteMeasure ℂ × FiniteMeasure ℂ))

instance coefficients_standard : StandardBorelSpace P46.Coefficients := by
  have h : MeasurableSet {v : (ℂ × ℂ) × (ℂ × ℂ) | v.1.1 * v.2.2 - v.1.2 * v.2.1 ≠ 0} :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  exact h.standardBorel

instance parts_standard : StandardBorelSpace Parts := StandardBorelSpace.pi_countable

instance wit_standard : StandardBorelSpace Wit :=
  inferInstanceAs (StandardBorelSpace (P46.Coefficients × Parts))

abbrev CutInput := PalmPoint × (S04.DiskState × SphereClosureMap)

/-- The area of the disk, carried to the sphere. -/
def pushedArea (q : CutInput) : FiniteMeasure Sphere :=
  ⟨(q.2.1.2.1 : Measure ℂ).map (closureExtension q.2.2), inferInstance⟩

/-- The area of the sphere on the side. -/
def cutArea (q : CutInput) : FiniteMeasure Sphere :=
  ⟨(q.1.1.2 : Measure Sphere).restrict (sideDomain q.1.2.1 q.1.2.2), inferInstance⟩

theorem measurable_pushedArea : Measurable pushedArea := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun B hB => ?_)
  have hx : Measurable fun p : CutInput × ℂ => closureExtension p.1.2.2 p.2 :=
    measurable_ext.comp (measurable_fst.snd.snd.prodMk measurable_snd)
  have h := measurable_mass_of (T := CutInput) (ν := fun q => q.2.1.2.1)
    measurable_snd.fst.snd.fst (hx hB)
  convert h using 1
  funext q
  exact Measure.map_apply (measurable_ext.comp measurable_prodMk_left) hB

theorem measurable_cutArea : Measurable cutArea := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun B hB => ?_)
  let κ : Kernel CutInput Sphere := ⟨fun q => (q.1.1.2 : Measure Sphere),
    P49.state_area_measurable.comp measurable_fst.fst⟩
  have : IsMarkovKernel κ := ⟨fun q => inferInstanceAs (IsProbabilityMeasure (q.1.1.2 : Measure Sphere))⟩
  have hS : MeasurableSet {p : CutInput × Sphere | p.2 ∈ B ∧ p.2 ∈ sideDomain p.1.1.2.1 p.1.1.2.2} :=
    (hB.preimage measurable_snd).inter (measurable_side measurable_fst.fst.snd measurable_snd)
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ) hS
  convert h using 1
  funext q
  exact Measure.restrict_apply hB

theorem measurable_stateField : Measurable (fun s : ST2.State => s.1) := continuous_fst.measurable

/-- The clauses of `InteriorCut`, each Borel or coded. -/
def CutTest (q : CutInput) : Prop :=
  ((Function.Injective q.2.2 ∧ OntoTest (q.2.2, q.1.2)) ∧
    (q.2.1 = S04.diskState 2 q.2.1.1 ∧ pushedArea q = cutArea q)) ∧
  ∃ w : Wit, FieldRel (((q.1.1.1, q.2.1.1), q.2.2), w)

theorem cutTest_iff (q : CutInput) :
    CutTest q ↔ Function.Injective q.2.2 ∧ InteriorCut 2 q.1 q.1.2.2 q.2.1 q.2.2 := by
  constructor
  · rintro ⟨⟨⟨hi, ho⟩, hd, ha⟩, hw⟩
    obtain ⟨M, φ, hM, h1, h2, h3, h4⟩ := (field_iff hi).1 hw
    have ho' : closureExtension q.2.2 '' ball 0 1 = sideDomain q.1.2.1 q.1.2.2 := (onto_iff hi).2 ho
    exact ⟨hi, M, φ, hM, h1, h2, (image_congr h3).symm.trans ho', h3, h4, hd,
      congrArg Subtype.val ha⟩
  · rintro ⟨hi, hc⟩
    have ho := P495.InteriorCut_image hc
    obtain ⟨M, φ, hM, h1, h2, -, h3, h4, hd, ha⟩ := hc
    exact ⟨⟨⟨hi, (onto_iff (q := (q.2.2, q.1.2)) hi).1 ho⟩, hd, Subtype.ext ha⟩,
      (field_iff hi).2 ⟨M, φ, hM, h1, h2, h3, h4⟩⟩

theorem cod_cut : Cod {q : CutInput |
    Function.Injective q.2.2 ∧ InteriorCut 2 q.1 q.1.2.2 q.2.1 q.2.2} := by
  refine Cod.congr (A := {q | CutTest q}) ?_ fun q => (cutTest_iff q).symm
  have h1 : MeasurableSet {q : CutInput | Function.Injective q.2.2} :=
    measurableSet_inj.preimage measurable_snd.snd
  have h2 : MeasurableSet {q : CutInput | OntoTest (q.2.2, q.1.2)} :=
    measurableSet_ontoTest.preimage (measurable_snd.snd.prodMk measurable_fst.snd)
  have h3 : MeasurableSet {q : CutInput | q.2.1 = S04.diskState 2 q.2.1.1} :=
    measurableSet_eq_fun measurable_snd.fst
      ((P282.measurable_diskState 2).comp measurable_snd.fst.fst)
  have h4 : MeasurableSet {q : CutInput | pushedArea q = cutArea q} :=
    measurableSet_eq_fun measurable_pushedArea measurable_cutArea
  have h5 : Measurable fun q : CutInput => (((q.1.1.1, q.2.1.1), q.2.2) : FieldInput) :=
    ((measurable_stateField.comp measurable_fst.fst).prodMk measurable_snd.fst.fst).prodMk
      measurable_snd.snd
  have h6 : Cod {p : FieldInput | ∃ w : Wit, FieldRel (p, w)} :=
    (Cod.of_meas (measurableSet_fieldRel measurableSet_inj)).proj
  exact (Cod.of_meas ((h1.inter h2).inter (h3.inter h4))).inter (h6.preimage h5)

end CriticalFK.P781
