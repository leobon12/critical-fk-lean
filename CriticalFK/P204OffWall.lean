import CriticalFK.P204SideCharacter
import IGBlueprint.Lib.N53_3FinKnC
import InteractingSLE.Spec.Sec4.SpecialDetermination

/-! HF7: equality of the two side restrictions determines a regular field
across a thin wall. The measure statement uses a common Borel conull set;
it does not assume that the regularity predicate itself is Borel. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open InteractingSLE.GFF (testIncl coe_testIncl)

namespace CriticalFK.P204
open S10

theorem agreeOff_wall_of_restrict {W : S10.Wall} (hW : W.Valid)
    {h k : PlaneField}
    (he : ∀ s, restrictField (sideWindow W s) h = restrictField (sideWindow W s) k) :
    AgreeOff (pt ⁻¹' W.loop.trace) h k := by
  intro φ hφ
  have hs : tsupport (φ : ℂ → ℝ) ⊆
      points (sideWindow W .left) ∪ points (sideWindow W .right) := by
    rw [P209.points_sideWindow hW, P209.points_sideWindow hW, ← preimage_union]
    change tsupport (φ : ℂ → ℝ) ⊆ pt ⁻¹' (W.left ∪ W.right)
    rw [(P209.wall_sides hW).union]
    exact fun z hz => disjoint_left.1 hφ hz
  have hd : Disjoint (points (sideWindow W .left)) (points (sideWindow W .right)) := by
    rw [P209.points_sideWindow hW, P209.points_sideWindow hW]
    exact (P209.wall_sides hW).disj.preimage pt
  obtain ⟨α, β, rfl, hα, hβ⟩ := Lib.N53_3Fin.cut_test
    (sideWindow W .left).isOpen (sideWindow W .right).isOpen hd φ hs
  have hh : ∀ (s : Side) (ψ : PlaneTest),
      tsupport (ψ : ℂ → ℝ) ⊆ points (sideWindow W s) → h ψ = k ψ := by
    intro s ψ hψ
    have e := congrArg (fun T : Fld (sideWindow W s) => T (P209.testIn _ ψ hψ)) (he s)
    have hi : testIncl (sideWindow W s) ⊤ (P209.testIn _ ψ hψ) = ψ := by
      ext z
      rw [coe_testIncl le_top]
      rfl
    simpa only [Lib.N25_2.restrictField_eq le_top,
      InteractingSLE.GFF.restrictDist_apply, hi] using e
  rw [map_add, map_add, hh .left α hα, hh .right β hβ]

theorem eq_of_wall_restrictions (hc : U6_1c_removal) {W : S10.Wall}
    (hW : W.Valid) (hthin : SmallCarpet ⊤ (pt ⁻¹' W.loop.trace))
    {h k : PlaneField} (hh : NegativeRegularity h) (hk : NegativeRegularity k)
    (he : ∀ s, restrictField (sideWindow W s) h = restrictField (sideWindow W s) k) :
    h = k :=
  hc ⊤ _ ((P209.isClosed_trace W.loop).preimage OnePoint.continuous_coe)
    hthin h k hh hk (agreeOff_wall_of_restrict hW he)

/-- A measurable readout injective on a common almost-sure predicate
determines the measure, even when that predicate is not known to be Borel. -/
theorem measure_eq_of_ae_injective {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    {μ ν : Measure X} {R : X → Y} (hR : Measurable R) {P : X → Prop}
    (hμ : ∀ᵐ x ∂μ, P x) (hν : ∀ᵐ x ∂ν, P x)
    (hinj : ∀ x, P x → ∀ y, P y → R x = R y → x = y)
    (he : μ.map R = ν.map R) : μ = ν := by
  have hsum : ∀ᵐ x ∂μ + ν, P x := ae_add_measure_iff.2 ⟨hμ, hν⟩
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hsum)
  have hz : μ T = 0 ∧ ν T = 0 := by
    simpa only [Measure.add_apply, add_eq_zero] using hT0
  apply InteractingSLE.Sec4.measure_eq_of_map_eq_of_injOn hR hTm.compl
    (fun x hx y hy hxy => hinj x (not_not.1 fun hp => hx (hT hp))
      y (not_not.1 fun hp => hy (hT hp)) hxy)
  · simpa using hz.1
  · simpa using hz.2
  · exact he

theorem fieldLaw_eq_of_side_restrictions (hc : U6_1c_removal) {W : S10.Wall}
    (hW : W.Valid) (hthin : SmallCarpet ⊤ (pt ⁻¹' W.loop.trace))
    {μ ν : Measure PlaneField}
    (hμ : ∀ᵐ h ∂μ, NegativeRegularity h) (hν : ∀ᵐ h ∂ν, NegativeRegularity h)
    (he : μ.map (fun h => (restrictField (sideWindow W .left) h,
        restrictField (sideWindow W .right) h)) =
      ν.map (fun h => (restrictField (sideWindow W .left) h,
        restrictField (sideWindow W .right) h))) : μ = ν := by
  apply measure_eq_of_ae_injective
    ((Lib.N2_3R.measurable_restrictField le_top).prodMk
      (Lib.N2_3R.measurable_restrictField le_top)) hμ hν ?_ he
  intro h hh k hk heq
  apply eq_of_wall_restrictions hc hW hthin hh hk
  intro s
  cases s with
  | left => exact congrArg Prod.fst heq
  | right => exact congrArg Prod.snd heq

end CriticalFK.P204
