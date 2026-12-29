import CriticalFK.P781Good
import MoT.S03S1A

/-! P781, part 3b: the change of field in a chart, read through Borel witnesses. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P781
open S08

theorem charge_two : ST2.QGamma 2 = MoT.Q 2 := by norm_num [MoT.Q, QuantumZipper.Qc, ST2.QGamma]

/-- The plane field of the state in the coordinate of a Mobius map. -/
@[irreducible] def moved (x : ST2.HMinusOne × P46.Coefficients) : PlaneField :=
  ST2.localField (ST2.QGamma 2) (ST2.recoordinate (ST2.QGamma 2) x.1 (P46.coefficientMap x.2))

theorem moved_eq (H : ST2.HMinusOne) (t : P46.Coefficients) : moved (H, t) =
    ST2.localField (ST2.QGamma 2) (ST2.recoordinate (ST2.QGamma 2) H (P46.coefficientMap t)) := by
  unfold moved; rfl

theorem measurable_moved : Measurable moved := by
  have h : moved = fun x => ST2.localField (ST2.QGamma 2)
      (ST2.recoordinate (ST2.QGamma 2) x.1 (P46.coefficientMap x.2)) := funext fun x => moved_eq x.1 x.2
  rw [h, charge_two]
  exact (P11.measurable_localField _).comp (P46.measurable_coefficient_recoordinate 2)

abbrev FieldInput := (ST2.HMinusOne × S04.StripField) × SphereClosureMap

/-- The field clause of `InteriorCut`, read through a witness. -/
def FieldRel (p : FieldInput × Wit) : Prop :=
  (Good (p.2, p.1.2) ∧ Function.Injective p.1.2) ∧
  p.1.1.2 = chg 2 quantumStrip (fun z => glue p.2.2 (S04.compactify z)) (moved (p.1.1.1, p.2.1))

def Dom : Set (FieldInput × Wit) := {p | Good (p.2, p.1.2) ∧ Function.Injective p.1.2}

theorem measurableSet_dom (hI : MeasurableSet {e : SphereClosureMap | Function.Injective e}) :
    MeasurableSet Dom := by
  have h1 : Measurable fun p : FieldInput × Wit => (p.2, p.1.2) :=
    measurable_snd.prodMk measurable_fst.snd
  have h2 : Measurable fun p : FieldInput × Wit => p.1.2 := measurable_fst.snd
  exact (measurableSet_good.preimage h1).inter (hI.preimage h2)

theorem measurableSet_fieldRel
    (hI : MeasurableSet {e : SphereClosureMap | Function.Injective e}) :
    MeasurableSet {p | FieldRel p} := by
  have hc := P46.measurable_chg_family (T := Dom) (U := ⊤) (V := quantumStrip) 2
    (fun p z => glue p.1.2.2 (S04.compactify z)) (fun p => glue_conf p.2.1 p.2.2)
    (fun z _ => (measurable_glue _).comp measurable_subtype_coe.snd.snd)
  have h1 : Measurable fun p : Dom => p.1.1.1.2 := measurable_subtype_coe.fst.fst.snd
  have h2 := hc.comp (measurable_id.prodMk (measurable_moved.comp
    (measurable_subtype_coe.fst.fst.fst.prodMk measurable_subtype_coe.snd.fst)))
  have h3 := eq_on_meas (measurableSet_dom hI) h1 h2
  refine (congrArg MeasurableSet (Set.ext fun p => ?_)).mpr h3
  exact ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h, e⟩ => ⟨h, e⟩⟩

/-- The field clause of `InteriorCut` has Borel witnesses. -/
theorem field_iff {H : ST2.HMinusOne} {h : S04.StripField} {e : SphereClosureMap}
    (hi : Function.Injective e) :
    (∃ w : Wit, FieldRel (((H, h), e), w)) ↔
    ∃ (M : ST3.Sphere ≃ₜ ST3.Sphere) (φ : ℂ → ℂ), ST2.IsMobius M ∧
      DifferentiableOn ℂ φ (ball 0 1) ∧ InjOn φ (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, closureExtension e z = M (OnePoint.some (φ z))) ∧
      h = chg 2 quantumStrip (fun z => φ (S04.compactify z))
        (ST2.localField (ST2.QGamma 2) (ST2.recoordinate (ST2.QGamma 2) H M)) := by
  constructor
  · rintro ⟨w, ⟨hG, -⟩, hw⟩
    exact ⟨P46.coefficientMap w.1, glue w.2, P46.coefficientMap_mobius _, glue_hol hG,
      glue_inj hG hi, fun z hz => glue_value hG hz, by
        rw [← moved_eq]; exact hw⟩
  · rintro ⟨M, φ, hM, hd, -, he, hh⟩
    obtain ⟨w, hG, ht, hw⟩ := exists_good hM hd he
    refine ⟨w, ⟨hG, hi⟩, hh.trans ?_⟩
    dsimp only
    rw [moved_eq, ht]
    exact MoT.S03S1.chg_congr 2 (fun z hz => (hw (strip_ball hz)).symm) _

end CriticalFK.P781
