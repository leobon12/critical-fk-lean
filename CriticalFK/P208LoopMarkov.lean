import CriticalFK.P206LocalProduct
import CriticalFK.P208CountedExtension
import CriticalFK.P200Field

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
open scoped ENNReal
namespace CriticalFK.P208
open S10

/-- Finite localization of an intensity. The cutoff is measurable from
the same observation as the intensity, rather than from a future filling. -/
def capKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (n : ℕ) : Kernel X Y :=
  K.piecewise (measurableSet_le (g := fun _ => (n : ℝ≥0∞))
    (K.measurable_coe MeasurableSet.univ) measurable_const) 0

theorem capKernel_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (n : ℕ) (x : X) :
    capKernel K n x = if K x univ ≤ n then K x else 0 := rfl

instance capKernel_finite {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (n : ℕ) : IsFiniteKernel (capKernel K n) := by
  refine ⟨⟨n, ENNReal.natCast_lt_top n, fun x => ?_⟩⟩
  rw [capKernel_apply]
  split_ifs with h
  · exact h
  · simp

theorem capKernel_eq_of_mass_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (n : ℕ) {x : X} (h : K x univ ≤ n) :
    capKernel K n x = K x := by rw [capKernel_apply, if_pos h]

/-- Local kernel identities persist after finite localization. -/
theorem capKernel_congr {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {K : Kernel X Z} {L : Kernel Y Z} {x : X} {y : Y}
    (h : K x = L y) (n : ℕ) : capKernel K n x = capKernel L n y := by
  simp only [capKernel_apply, h]

/-- The full-loop intensity in a measurable shape window lying in a
collar reads only the quotient field in that collar. -/
theorem loop_window_local (hl : S10.L6_2) (p : Bool) (U : Window)
    {E : Set Wall} (hE : MeasurableSet E)
    (hEU : ∀ W ∈ E, W.loop.trace ⊆ onSphere U) :
    ∃ K : Kernel (LocalAuxiliaryField U) Wall,
      ∀ᵐ J ∂auxiliaryLaw, (loopIntensity p).restrict hE J = K (localField U J) := by
  let B : Window := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
  have hB : CoordinateBall B := ⟨0, 1, zero_lt_one, rfl⟩
  obtain ⟨K, hK⟩ := (hl.1 p B hB).2.2.2.2.2.2.2.2.2.2.1 U
  refine ⟨K.restrict hE, ?_⟩
  filter_upwards [hK] with J hJ
  simp only [Kernel.restrict_apply]
  rw [← hJ, Measure.restrict_restrict hE]
  congr 1
  exact (inter_eq_left.mpr hEU).symm

/-- Bayes identity for the actual local full-loop intensity, retaining
both the local field and the counted loop. It applies before any
penetration event is imposed. Every displayed kernel is finite. -/
theorem loop_window_exterior (hl : S10.L6_2) (p : Bool) (U : Window)
    {E : Set Wall} (hE : MeasurableSet E)
    (hEU : ∀ W ∈ E, W.loop.trace ⊆ onSphere U) :
    ∃ K : Kernel (LocalAuxiliaryField U) Wall, ∀ n : ℕ,
      (auxiliaryLaw.compProd (capKernel ((loopIntensity p).restrict hE) n)).map
        (fun x => ((localField U x.1, x.2), x.1)) =
      ((auxiliaryLaw.map (localField U)).compProd (capKernel K n)).compProd
        ((exteriorKernel U).comap Prod.fst measurable_fst) := by
  obtain ⟨K, hK⟩ := loop_window_local hl p U hE hEU
  have he := (P200.D6_1a_of).2.2.2.2.2.2.2.1 U
  let : IsMarkovKernel (exteriorKernel U) := he.2.1
  refine ⟨K, fun n => ?_⟩
  exact P206.local_intensity_joint auxiliaryLaw (localField U) he.1
    (exteriorKernel U) he.2.2 _ _ (hK.mono fun J hJ => capKernel_congr hJ n)

end CriticalFK.P208
