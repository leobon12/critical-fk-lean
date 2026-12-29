import CriticalFK.S49Statements2
import QuantumZipper.Proofs.Thm18.G4CMeasLusin

/-! P615: an almost sure property of the image under a measurable map, for properties which are not known to be measurable. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace CriticalFK.P615

theorem ae_map_good {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [SFinite μ]
    {f : X → Y} (hf : Measurable f) {S : Set X} (mS : MeasurableSet S) (hS : ∀ᵐ x ∂μ, x ∈ S) {P : Y → Prop} (h : ∀ x ∈ S, P (f x)) :
    ∀ᵐ y ∂μ.map f, P y := by
  letI := upgradeStandardBorel Y
  have hN : NullMeasurableSet (f '' S) (μ.map f) :=
    QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet_of_sFinite (mS.analyticSet_image hf) _
  have h0 : (μ.map f) (f '' S)ᶜ = 0 := by
    rw [Measure.map_apply₀ hf.aemeasurable hN.compl]
    exact measure_mono_null (fun x hx hxS => hx (mem_image_of_mem f hxS)) (ae_iff.1 hS)
  have : ∀ᵐ y ∂μ.map f, y ∈ f '' S := h0
  filter_upwards [this] with y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact h x hx

end CriticalFK.P615
