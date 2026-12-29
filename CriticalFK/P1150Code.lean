import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! A countably generated record is the record of a sequence of bits. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1150

theorem exists_code {Ω : Type} (fl : MeasurableSpace Ω)
    (h : @MeasurableSpace.CountablyGenerated Ω fl) :
    ∃ F : Ω → ℕ → Bool, MeasurableSpace.comap F inferInstance = fl := by
  refine ⟨fun ω n => decide (ω ∈ MeasurableSpace.natGeneratingSequence Ω n), le_antisymm ?_ ?_⟩
  · refine Measurable.comap_le (measurable_pi_iff.2 fun n => measurable_to_bool ?_)
    have hn := MeasurableSpace.measurableSet_natGeneratingSequence (α := Ω) n
    convert hn using 1
    ext ω
    simp
  · refine (MeasurableSpace.generateFrom_natGeneratingSequence Ω).symm.le.trans ?_
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨{f | f n = true}, measurableSet_eq_fun (measurable_pi_apply n) measurable_const, ?_⟩
    ext ω
    simp

end CriticalFK.P1150
