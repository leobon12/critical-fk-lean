import CriticalFK.P1171Plan
import CriticalFK.P1183
import CriticalFK.P1122Hits

/-! P1309: moving a random open cell, including its possible point at infinity. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1309
open S10 P801 P1171 P1081 P1183 IGBlueprint.Lib.SphereTopology

/-- Restore infinity before changing coordinates. -/
def moved (a : ℂ) (E : Window) : Window :=
  ⟨pt ⁻¹' (toPole a '' P1122.fill E),
    ((toPole a).isOpenMap _ (P1122.isOpen_fill E)).preimage OnePoint.continuous_coe⟩

/-- Clipping makes the inclusion hold even on exceptional samples. -/
def cellMoved (D : SphereSample) (a : ℂ) (E : Window) : Window :=
  moved a E ⊓ sideWindow (mv a D.wall) D.side

/-- Extension of the complete record over the image of infinity. -/
def RecordMove : Prop :=
  ∀ (D : SphereSample) (a : ℂ) (ha : pt a ∉ closure (D.wall.side D.side))
    (E : D.Ω → Window) (e : ℝ),
    (∀ᵐ ω ∂D.P, CellShape D.wall D.side (E ω)) → HasRecord D.P D.U D.h E e →
    HasRecord D.P (smp D ha).U (smp D ha).h (fun ω => cellMoved D a (E ω)) e ∧
    (∀ᵐ ω ∂D.P, (points (cellMoved D a (E ω))).Nonempty →
      IsConnected (points (cellMoved D a (E ω))) ∧
      IsSimplyConnected (points (cellMoved D a (E ω))))

/-- Return of containment, using uniqueness of the canonical layer. -/
def LayerReturn : Prop :=
  S43.U6_1a → ∀ (D : SphereSample), pole ∈ D.wall.side D.side →
    ∀ (a : ℂ) (ha : pt a ∉ closure (D.wall.side D.side)) (E : D.Ω → Window),
    (∀ᵐ ω ∂D.P, CellShape D.wall D.side (E ω)) →
    InOneCell D.P (smp D ha).U D.c (smp D ha).h (fun ω => cellMoved D a (E ω)) →
    InOneCell D.P D.U D.c D.h E

/-- The target is reduced to the two transport statements. -/
theorem Gap6_outline (hr : RecordMove) (ht : LayerReturn) : P1171.Gap6 := by
  intro hF hJ V t hV hp Ω mΩ P hP c e h E he hl hsh hrec
  obtain ⟨𝒦, g, hR, hm⟩ := hrec
  letI : MeasurableSpace Ω := mΩ
  let D : SphereSample := {
    Ω := Ω
    mΩ := mΩ
    P := P
    probability := hP
    wall := V
    valid := hV
    side := t
    c := c
    h := h
    measurable_h := hR.hm
    law_h := hl }
  obtain ⟨a, ha⟩ := exists_pole hV t
  obtain ⟨⟨𝒢, g', hR', hm'⟩, hc⟩ := hr D a ha E e hsh ⟨𝒦, g, hR, hm⟩
  letI : MeasurableSpace Ω := mΩ
  exact ht hF D hp a ha E hsh
    (parent_bounded hF hJ.1 𝒢 P (mv_bounded hV ha) c e he
      (smp D ha).law_h hR' (fun _ => inf_le_right) hc hm')

#print axioms Gap6_outline
end CriticalFK.P1309
