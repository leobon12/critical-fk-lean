import CriticalFK.P1637Defs
import CriticalFK.P705Sides
import CriticalFK.P1602Even

/-! P1637: measurability of marks and areas; an even frame given y is even together with every reading of y. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1637
open I01

theorem area_measurable : Measurable areaOf :=
  P49.state_area_measurable.comp (by fun_prop : Measurable fun E : EmbeddedPart => E.1.1.1.1.1)

theorem marks_measurable {B : Set (Fin 3 → ST1.Sphere)} (hB : MeasurableSet B) :
    Measurable fun E => ST2.threeAreaMarks (areaOf E) B := by
  let a : Kernel EmbeddedPart ST1.Sphere := ⟨areaOf, area_measurable⟩
  have ha : IsMarkovKernel a := ⟨fun E => (E.1.1.1.1.1.2).2⟩
  have hf : Measurable fun p : ST1.Sphere × ST1.Sphere × ST1.Sphere => (![p.1, p.2.1, p.2.2] : Fin 3 → ST1.Sphere) :=
    measurable_pi_iff.2 fun i => by fin_cases i <;> simp <;> fun_prop
  have h : (fun E => ST2.threeAreaMarks (areaOf E) B) = fun E => ((a ×ₖ (a ×ₖ a)).map fun p => (![p.1, p.2.1, p.2.2] : Fin 3 → ST1.Sphere)) E B := by
    funext E
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.prod_apply]; rfl
  rw [h]
  exact Kernel.measurable_coe _ hB

theorem erase_measurable : Measurable erase := by unfold erase; fun_prop
theorem marksOf_measurable : Measurable marksOf := by unfold marksOf; fun_prop

theorem redSet_measurable : MeasurableSet {v : ST3.Loop × ST1.Sphere | v.2 ∈ S08.sideDomain v.1 true} := P1602.redSet_measurable
theorem redMass_measurable : Measurable redMass := P1602.redMass_measurable
theorem thirdRed_measurable : MeasurableSet thirdRed := P1602.thirdRed_measurable
theorem faceOf_measurable (g : ReadChart) : Measurable (faceOf g) := P1602.faceOf_measurable g

/-- An even frame given y is an even frame with every reading of y. -/
theorem evenRed_of {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] (L : Kernel Y EmbeddedPart) [IsMarkovKernel L]
    {t : Y → S12.PrimaryInput} (ht : Measurable t) (h : ∀ᵐ y ∂μ, EvenFace (L y)) :
    EvenRed ((μ ⊗ₘ L).map fun w => (t w.1,w.2)) := P1602.evenRed_of μ L ht h

end CriticalFK.P1637
#print axioms CriticalFK.P1637.evenRed_of
