import CriticalFK.P208FieldIndependence
import CriticalFK.P209Law
import CriticalFK.P201Moment

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped ENNReal
namespace CriticalFK.P208
open S10 P202

/-- Both side fields of the counted wall are independent under its
conditional field law. This uses the joint character, not just the two
Gaussian marginals. -/
theorem two_side_independent (hb : S10.U6_1b) (p : Bool) {E : Set Wall}
    (hE : MeasurableSet E) (hfin : cam p (Prod.snd ⁻¹' E) < ∞)
    [IsFiniteMeasure (jl p E)] :
    ∀ᵐ W ∂(jl p E).fst,
      IndepFun (restrictField (U := ⊤) (sideWindow W .left))
        (restrictField (U := ⊤) (sideWindow W .right)) (lk p E W) := by
  filter_upwards [P209.pair_law hb p hE hfin] with W hW
  apply fields_independent_of_char
    (Lib.N25_2.measurable_restrictField le_top)
    (Lib.N25_2.measurable_restrictField le_top)
  intro φ ψ
  let α : PlaneTest := testIncl (sideWindow W .left) ⊤ φ
  let β : PlaneTest := testIncl (sideWindow W .right) ⊤ ψ
  have hα : tsupport (α : ℂ → ℝ) ⊆ points (sideWindow W .left) := by
    rw [coe_testIncl le_top]; exact φ.tsupport_subset
  have hβ : tsupport (β : ℂ → ℝ) ⊆ points (sideWindow W .right) := by
    rw [coe_testIncl le_top]; exact ψ.tsupport_subset
  have heL : ∀ T : PlaneField, restrictField (sideWindow W .left) T φ = T α :=
    fun T => by rw [Lib.N25_2.restrictField_eq le_top]; rfl
  have heR : ∀ T : PlaneField, restrictField (sideWindow W .right) T ψ = T β :=
    fun T => by rw [Lib.N25_2.restrictField_eq le_top]; rfl
  have hs0 : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := tsupport_eq_empty_iff.2 rfl
  have hv0 : ∀ A : Set ℂ, greenCov A (0 : PlaneTest) (0 : PlaneTest) = 0 :=
    fun A => InteractingSLE.GFF.zeroGFFTestCov_zero_zero A
  have ha := hW α 0 hα (by rw [hs0]; exact empty_subset _)
  have hb' := hW 0 β (by rw [hs0]; exact empty_subset _) hβ
  have hm0 : (∫ z : ℂ, (0 : PlaneTest) z) = 0 := by
    change (∫ z : ℂ, (0 : ℝ)) = 0
    exact integral_zero _ _
  simp only [map_zero, add_zero, zero_add, P209.duo, hm0, mul_zero, hv0] at ha hb'
  simp only [heL, heR]
  rw [hW α β hα hβ, ha, hb']
  exact P201.charG_add _ _ _ _

/-- The complete product law for the two side restrictions. -/
theorem two_side_product (hb : S10.U6_1b) (p : Bool) {E : Set Wall}
    (hE : MeasurableSet E) (hfin : cam p (Prod.snd ⁻¹' E) < ∞)
    [IsFiniteMeasure (jl p E)] :
    ∀ᵐ W ∂(jl p E).fst,
      (lk p E W).map (fun T =>
        (restrictField (sideWindow W .left) T, restrictField (sideWindow W .right) T)) =
      (gffLaw (sideWindow W .left) (fun _ => W.datum .left)).prod
        (gffLaw (sideWindow W .right) (fun _ => W.datum .right)) := by
  filter_upwards [two_side_independent hb p hE hfin,
    side_law hb p hE hfin .left, side_law hb p hE hfin .right] with W hi hL hR
  rw [← hL.2, ← hR.2]
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (Lib.N25_2.measurable_restrictField le_top).aemeasurable
    (Lib.N25_2.measurable_restrictField le_top).aemeasurable).1 hi

end CriticalFK.P208
