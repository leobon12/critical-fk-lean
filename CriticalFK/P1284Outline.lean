import CriticalFK.P506Plan
import CriticalFK.P503Represents

noncomputable section
namespace CriticalFK.P1284
open I01 P506

/-- Transfer geometry and containment through a certified change of root. -/
def RerootInheritance : Prop :=
  ∀ (n : ℕ+) (M : ST1.Decorated n) (D E : EmbeddedDisk M) (i : ℕ),
    EmbeddedReroot D E i → DiskGeometry D → DiskGeometry E ∧ E.cell ⊆ D.cell

/-- The two bridge pieces inherit the parent's geometry and physical cell. -/
def BridgeInheritance : Prop :=
  ∀ (n : ℕ+) (M : ST1.Decorated n) (T D E : EmbeddedDisk M),
    D.filling.1 + E.filling.1 + 2 = T.filling.1 →
    DiskGeometry T → EmbeddedBridge T.rootState D E →
    DiskGeometry D ∧ DiskGeometry E ∧ D.cell ⊆ T.cell ∧ E.cell ⊆ T.cell

/-- Ring inheritance, including the perimeter-one and point-child cases. -/
def FaceInheritance : Prop :=
  ∀ (n : ℕ+) (M : ST1.Decorated n) (T D E : EmbeddedDisk M)
    (s : F14.Side) (runs : List ℕ),
    DiskGeometry T → EmbeddedFaceModel T D E s runs →
    DiskGeometry D ∧ DiskGeometry E ∧ D.cell ⊆ T.cell ∧ E.cell ⊆ T.cell

theorem Gap4_outline (hr : RerootInheritance) (hb : BridgeInheritance)
    (hf : FaceInheritance) : P506.Gap4 := by
  intro n M c T D E _ hT hs
  obtain ⟨hrep, _, _, _, hs⟩ := hs
  cases c with
  | point => exact hs.elim
  | bridge a b =>
    obtain ⟨ha, he, D₀, hroot, hmodel⟩ := hs
    have hp := P503.represents_perimeter hrep
    have hd := P503.represents_perimeter ha
    have he' := P503.represents_perimeter he
    have hper : D₀.filling.1 + E.filling.1 + 2 = T.filling.1 := by
      change a.perimeter + b.perimeter + 2 = T.filling.1 at hp
      rw [← hroot.1, ← hd, ← he']; exact hp
    obtain ⟨hD, hE, hDc, hEc⟩ := hb n M T D₀ E hper hT hmodel
    obtain ⟨hD', hDc'⟩ := hr n M D₀ D _ hroot hD
    exact ⟨hD', hE, hDc'.trans hDc, hEc⟩
  | ring p s runs a b =>
    obtain ⟨_, _, E₀, hroot, hmodel⟩ := hs
    obtain ⟨hD, hE, hDc, hEc⟩ := hf n M T D E₀ s runs hT hmodel
    obtain ⟨hE', hEc'⟩ := hr n M E₀ E _ hroot hE
    exact ⟨hD, hE', hDc, hEc'.trans hEc⟩
end CriticalFK.P1284
