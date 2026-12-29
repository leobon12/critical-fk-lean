import CriticalFK.I01StatementsActual8
import CriticalFK.P48MobiusMeasurable
import CriticalFK.P200Field
import IGBlueprint.Lib.N29_2ChartPullback
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! P555: joint measurability of the actual affine gauge. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P555
open I01

abbrev NonzeroGauge := {g : AffineGauge // g.1 ≠ 0}

theorem affineInverse_apply (g : AffineGauge) (hg : g.1 ≠ 0) (z : ST1.Sphere) :
    affineInverse g z = ST2.fractional 1 (-g.2) 0 g.1 z := by
  have he : ∃ f : ST1.Sphere ≃ₜ ST1.Sphere,
      ∀ p, f p = ST2.fractional 1 (-g.2) 0 g.1 p :=
    P10.exists_frac 1 (-g.2) 0 g.1 (by simpa using hg)
  simp only [affineInverse, dite_eq_left he]
  exact he.choose_spec z

theorem measurable_affineInverse : Measurable (fun g : NonzeroGauge => affineInverse g.val) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro z
  have he (g : NonzeroGauge) : affineInverse g.val z = ST2.fractional 1 (-g.val.2) 0 g.val.1 z :=
    affineInverse_apply g.val g.property z
  simp_rw [he]
  exact P48.measurable_fractional_comp measurable_const
    measurable_subtype_coe.snd.neg measurable_const measurable_subtype_coe.fst measurable_const

theorem measurable_affineComp :
    Measurable (fun p : PlaneField × NonzeroGauge =>
      MoT.S03F1.comp ⊤ (fun z => (z - p.2.val.2) / p.2.val.1) p.1) := by
  unfold MoT.S03F1.comp
  refine Lib.N29_2.measurable_pullAdd_chartFamily
    (fun g : NonzeroGauge => fun z : ℂ => (z - g.val.2) / g.val.1) (fun _ _ => 0) ?_ ?_ ?_ ?_ ?_ ?_
  · intro g
    exact ((differentiable_id.sub_const g.val.2).div_const g.val.1).differentiableOn
  · intro g x _ y _ h
    exact sub_left_inj.mp ((div_left_inj' g.property).mp h)
  · intro _ _ _
    trivial
  · intro z _
    exact (measurable_const.sub measurable_subtype_coe.snd).div measurable_subtype_coe.fst
  · intro _
    exact continuousOn_const
  · intro _ _
    exact measurable_const

theorem measurable_realAffineComp :
    Measurable (fun p : (PlaneField × S10.AuxiliaryField) × NonzeroGauge =>
      MoT.S03F1.comp ⊤ (fun z => (z - p.2.val.2) / p.2.val.1) p.1.1) := by
  have hm : Measurable (fun p : (PlaneField × S10.AuxiliaryField) × NonzeroGauge =>
      (p.1.1, p.2)) := measurable_fst.fst.prodMk measurable_snd
  have hh := measurable_affineComp.comp hm
  exact hh

theorem measurable_affineCharge : Measurable (fun p : (PlaneField × S10.AuxiliaryField) × NonzeroGauge =>
      2 * Real.log ‖p.2.val.1⁻¹‖) := by
  have ha : Measurable (fun p : (PlaneField × S10.AuxiliaryField) × NonzeroGauge =>
      p.2.val.1) := measurable_subtype_coe.fst.comp measurable_snd
  exact measurable_const.mul (Real.measurable_log.comp ha.inv.norm)

theorem measurable_auxRep : Measurable (fun p : (PlaneField × S10.AuxiliaryField) × NonzeroGauge =>
      (S10.localField ⊤ p.1.2).rep) := (Lib.N21_2Fin.measurable_rep S10.commonPeriod_pos).comp
    ((P200.Aux.measurable_part ⊤).comp measurable_fst.snd)

theorem measurable_auxAffine : Measurable (fun p : (PlaneField × S10.AuxiliaryField) × NonzeroGauge =>
    S10.scalarPullback ⊤ ⊤ (fun z => (z - p.2.val.2) / p.2.val.1) (S10.localField ⊤ p.1.2)) := by
  have hm := measurable_auxRep.prodMk (measurable_snd : Measurable
    (Prod.snd : (PlaneField × S10.AuxiliaryField) × NonzeroGauge → NonzeroGauge))
  have hh := (Lib.N21_2Fin.measurable_reduce S10.commonPeriod).comp (measurable_affineComp.comp hm)
  exact hh

theorem measurable_affineFields :
    Measurable (fun p : (PlaneField × S10.AuxiliaryField) × NonzeroGauge =>
      affineFields p.2.val p.1) := by
  unfold affineFields
  have hh := Lib.N25_2.measurable_shiftMap.comp
    (measurable_realAffineComp.prodMk measurable_affineCharge)
  exact hh.prodMk measurable_auxAffine

theorem GaugeMeasurable_of : I01.GaugeMeasurable := by
  intro M _
  let A : Set (GermSample M × AffineGauge) := {p | p.2.1 = 0}
  have hA : MeasurableSet A := measurableSet_eq_fun measurable_snd.fst measurable_const
  apply measurable_of_restrict_of_restrict_compl hA
  · change Measurable (fun p : A => regauge p.val.2 p.val.1)
    have he (p : A) : regauge p.val.2 p.val.1 = p.val.1 := by
      simp [regauge, show p.val.2.1 = 0 from p.property]
    simp_rw [he]
    exact measurable_subtype_coe.fst
  · change Measurable (fun p : (Aᶜ : Set _) => regauge p.val.2 p.val.1)
    let g : (Aᶜ : Set _) → NonzeroGauge := fun p => ⟨p.val.2, p.property⟩
    have hg : Measurable g := measurable_subtype_coe.snd.subtype_mk
    have hs : Measurable (fun p : (Aᶜ : Set _) => p.val.1) := measurable_subtype_coe.fst
    have he (p : (Aᶜ : Set _)) : regauge p.val.2 p.val.1 =
        (affineFields (g p).val p.val.1.1,
          (fun j => (p.val.1.2.1 j).comp (affineInverse (g p).val)), p.val.1.2.2) := by
      simp [regauge, show p.val.2.1 ≠ 0 from p.property, g]
    simp_rw [he]
    refine (measurable_affineFields.comp (hs.fst.prodMk hg)).prodMk
      ((measurable_pi_iff.2 fun j => ?_).prodMk hs.snd.snd)
    apply ContinuousMap.measurable_iff_eval.2
    intro z
    exact continuous_eval.measurable.comp
      (((measurable_pi_apply j).comp hs.snd.fst).prodMk
        ((ContinuousMap.measurable_eval z).comp (measurable_affineInverse.comp hg)))

end CriticalFK.P555

#print axioms CriticalFK.P555.GaugeMeasurable_of
