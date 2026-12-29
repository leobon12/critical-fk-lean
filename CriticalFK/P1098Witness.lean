import CriticalFK.P1098Interfaces
import CriticalFK.P801PairWitness
import CriticalFK.P1020Witness

/-! Empty-success tests for the planar and fixed-chart interfaces. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1098
open P1020 S10

def PlanarSide.empty (D : DiskSample) : PlanarSide D where
  record := D.mΩ
  G := ∅
  W := fun _ => ⊥
  g := D.h
  v := fun _ _ => 0
  σ := 1
  sign := Or.inl rfl
  full := P801.fullRecord_reveal D.P D.U D.h D.measurable_h
  success := MeasurableSet.empty
  sub := fun _ => bot_le
  dead := fun _ _ => rfl
  mean := ae_of_all _ fun ω => by
    constructor
    · intro z hz
      exact hz.elim
    · intro φ hφ
      have he : (φ : ℂ → ℝ) = 0 := by
        funext z
        exact image_eq_zero_of_notMem_tsupport (fun hz => (hφ hz).elim)
      have hf : φ = 0 := DFunLike.ext _ _ (congrFun he)
      simp [hf]
  cells := ae_of_all _ fun _ _ h => h.elim
  connected := ae_of_all _ fun _ h => h.elim
  bound := ae_of_all _ fun _ h => h.elim
  endpoint := ae_of_all _ fun _ h => h.elim

def OpenSide.empty (D : DiskSample) : OpenSide D := by
  let N := SideProbe.empty D
  exact {
    chart := N.chart
    conformal := N.conformal
    record := N.record
    G := ∅
    B := N.B
    g := N.g
    v := N.v
    σ := N.σ
    sign := N.sign
    local_set := N.local_set
    success := MeasurableSet.empty
    connected := ae_of_all _ fun _ h => h.elim
    bound := ae_of_all _ fun _ h => h.elim
    endpoint := ae_of_all _ fun _ h => h.elim }

theorem interface_witnesses (D : DiskSample) :
    Nonempty (Extension D) ∧ Nonempty (PlanarSide D) ∧ Nonempty (OpenSide D) :=
  ⟨⟨Extension.id D⟩, ⟨PlanarSide.empty D⟩, ⟨OpenSide.empty D⟩⟩

#print axioms interface_witnesses
end CriticalFK.P1098
