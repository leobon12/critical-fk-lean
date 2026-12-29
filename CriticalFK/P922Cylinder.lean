import CriticalFK.P321Main
import CriticalFK.P50Pins
import CriticalFK.P200Field

/-! P922: full-height local comparison furnished by the outside refresh. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P922

/-- Equal observations in a coupling transfer absolute continuity of its second
marginal to the first. No conditioning on the total area is involved. -/
theorem observation_ac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P R : Measure X} {C : Measure (X × X)} {f : X → Y}
    (hf : Measurable f) (hP : C.map Prod.fst = P)
    (hR : C.map Prod.snd ≪ R) (he : ∀ᵐ p ∂C, f p.1 = f p.2) :
    P.map f ≪ R.map f := by
  have hm : P.map f = (C.map Prod.snd).map f := by
    rw [← hP, Measure.map_map hf measurable_fst,
      Measure.map_map hf measurable_snd]
    exact Measure.map_congr he
  rw [hm]
  exact hR.map hf

theorem measurable_cylinderRestriction {U : Window} (hU : U ≤ deletedPlane) :
    Measurable (S14.fieldRestriction U) :=
  ((Lib.N2_3R.measurable_restrictField hU).comp measurable_fst).prodMk
    ((P200.Aux.measurable_part U).comp measurable_snd)

/-- The refreshed field retains the actual old height on every smaller window. -/
theorem unit_cylinder_local_ac (hE : S01.E2_1) {a b : ℝ} (hab : a < b)
    {U : Window} (hU : U ≤ S01.slabWindow a b) :
    S14.unitPairFieldLaw.map (S14.fieldRestriction U) ≪
      S14.arbitraryPairFieldLaw.map (S14.fieldRestriction U) := by
  obtain ⟨C, _, hC, hR, he⟩ := (P321.L7_27_refresh_of hE).2.2 a b hab
  apply observation_ac
    (measurable_cylinderRestriction (hU.trans (P50.slab_le_deleted a b))) hC hR
  filter_upwards [he] with p hp
  apply Prod.ext
  · change restrictField U p.1.1 = restrictField U p.2.1
    have hh := congrArg (restrictField U) hp.2.1
    change restrictField U (restrictField (S01.slabWindow a b) p.1.1) =
      restrictField U (restrictField (S01.slabWindow a b) p.2.1) at hh
    simpa only [MoT.S03S2.rest_rest hU (P50.slab_le_deleted a b)] using hh
  · exact congrArg (S10.localField U) hp.1

/-- Any measurable observation of one bounded cylinder slab inherits the
full-height comparison, including additional deterministic chart changes. -/
theorem unit_cylinder_observation_ac (hE : S01.E2_1) {a b : ℝ} (hab : a < b)
    {U : Window} (hU : U ≤ S01.slabWindow a b)
    {Y : Type*} [MeasurableSpace Y]
    {f : (Fld U × S10.LocalAuxiliaryField U) → Y} (hf : Measurable f) :
    S14.unitPairFieldLaw.map (f ∘ S14.fieldRestriction U) ≪
      S14.arbitraryPairFieldLaw.map (f ∘ S14.fieldRestriction U) := by
  have hr := measurable_cylinderRestriction (hU.trans (P50.slab_le_deleted a b))
  have H := (unit_cylinder_local_ac hE hab hU).map hf
  simpa only [Measure.map_map hf hr] using H

/-- Retain the entire independent auxiliary field, since a later chart can
read it in a window different from the real field's cylinder window. -/
def cylinderWithAux (U : Window) (p : S14.FieldPair) : Fld U × S10.AuxiliaryField :=
  (restrictField U p.1, p.2)

theorem measurable_cylinderWithAux {U : Window} (hU : U ≤ deletedPlane) :
    Measurable (cylinderWithAux U) :=
  ((Lib.N2_3R.measurable_restrictField hU).comp measurable_fst).prodMk measurable_snd

theorem unit_cylinder_with_aux_ac (hE : S01.E2_1) {a b : ℝ} (hab : a < b)
    {U : Window} (hU : U ≤ S01.slabWindow a b) :
    S14.unitPairFieldLaw.map (cylinderWithAux U) ≪
      S14.arbitraryPairFieldLaw.map (cylinderWithAux U) := by
  obtain ⟨C, _, hC, hR, he⟩ := (P321.L7_27_refresh_of hE).2.2 a b hab
  apply observation_ac
    (measurable_cylinderWithAux (hU.trans (P50.slab_le_deleted a b))) hC hR
  filter_upwards [he] with p hp
  apply Prod.ext
  · change restrictField U p.1.1 = restrictField U p.2.1
    have hh := congrArg (restrictField U) hp.2.1
    change restrictField U (restrictField (S01.slabWindow a b) p.1.1) =
      restrictField U (restrictField (S01.slabWindow a b) p.2.1) at hh
    simpa only [MoT.S03S2.rest_rest hU (P50.slab_le_deleted a b)] using hh
  · exact hp.1

theorem compact_inside_slab {U : Window} (hK : IsCompact (closure (points U)))
    (hD : closure (points U) ⊆ points deletedPlane) :
    ∃ a b : ℝ, a < b ∧ U ≤ S01.slabWindow a b := by
  obtain ⟨T, hT, hbound⟩ := P50.compact_log_bound (fun _ : Fin 1 => U)
    (fun _ => hK) (fun _ => hD)
  refine ⟨-(T + 1), T + 1, by linarith, ?_⟩
  have ho : IsOpen {z : ℂ | z ≠ 0 ∧ Real.log ‖z‖ ∈ Ioo (-(T + 1)) (T + 1)} := by
    have hc : ContinuousOn (fun z : ℂ => Real.log ‖z‖) ({0}ᶜ) :=
      ContinuousOn.log continuous_norm.continuousOn fun _ hz => norm_ne_zero_iff.mpr hz
    exact hc.isOpen_inter_preimage isOpen_compl_singleton isOpen_Ioo
  intro z hz
  change z ∈ interior {z : ℂ | z ≠ 0 ∧ Real.log ‖z‖ ∈ Ioo (-(T + 1)) (T + 1)}
  rw [ho.interior_eq]
  have hb := hbound 0 z hz
  exact ⟨(P50.mem_deleted z).mp (hD (subset_closure hz)), by constructor <;> linarith [hb.1, hb.2]⟩

/-- Full-height domination on an arbitrary compact patch away from the ends,
with the entire auxiliary field still available for later observations. -/
theorem unit_cylinder_compact_ac (hE : S01.E2_1) {U : Window}
    (hK : IsCompact (closure (points U)))
    (hD : closure (points U) ⊆ points deletedPlane) :
    S14.unitPairFieldLaw.map (cylinderWithAux U) ≪
      S14.arbitraryPairFieldLaw.map (cylinderWithAux U) := by
  obtain ⟨a, b, hab, hU⟩ := compact_inside_slab hK hD
  exact unit_cylinder_with_aux_ac hE hab hU

end CriticalFK.P922

#print axioms CriticalFK.P922.unit_cylinder_local_ac
#print axioms CriticalFK.P922.unit_cylinder_observation_ac
#print axioms CriticalFK.P922.unit_cylinder_with_aux_ac
#print axioms CriticalFK.P922.unit_cylinder_compact_ac
