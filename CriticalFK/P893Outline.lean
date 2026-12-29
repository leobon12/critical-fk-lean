import CriticalFK.P721Plan
import Mathlib.Topology.Compactness.Lindelof

/-! Local transitions needed for the deterministic flat-chart comparison. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P893
open P721 S49 ST3

/-- A transition on a smaller source window, including the literal boundary
values. All fields in the comparison are still pulled from the same ambient field. -/
structure Patch {h : PField} {D A B : Set ℂ}
    (u : FlatSide h D A) (v : FlatSide h D B) where
  W : Window
  sub : W ≤ u.W
  I : Set ℝ
  edge : FlatEdge W I
  subset : I ⊆ u.I
  ψ : ℂ → ℂ
  g : ℝ → ℝ
  chart : EdgeChart ψ W v.W I v.I g
  bulk : EqOn (v.f ∘ ψ) u.f (points W)
  boundary : ∀ x ∈ I, v.f (g x) = u.f x

/-- The identity transition is a witness whenever a flat side is given. -/
def identityPatch {h : PField} {D A : Set ℂ} (u : FlatSide h D A) : Patch u u where
  W := u.W
  sub := le_refl _
  I := u.I
  edge := u.edge
  subset := subset_rfl
  ψ := id
  g := id
  chart := ⟨S03S2.conf_incl (le_refl _), u.edge, fun _ hx =>
    ⟨hx, continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
  bulk := fun _ _ => rfl
  boundary := fun _ _ => rfl

def Patch.arc {h : PField} {D A B : Set ℂ}
    {u : FlatSide h D A} {v : FlatSide h D B} (p : Patch u v) : Set ℂ :=
  (fun x : ℝ => u.f x) '' p.I

theorem Patch.arc_subset {h : PField} {D A B : Set ℂ}
    {u : FlatSide h D A} {v : FlatSide h D B} (p : Patch u v) :
    p.arc ⊆ A ∩ B := by
  rintro z ⟨x, hx, rfl⟩
  constructor
  · exact u.image.subset ⟨x, p.subset hx, rfl⟩
  · exact v.image.subset ⟨p.g x, (p.chart.2.2 x hx).1, p.boundary x hx⟩

/-- Geometric local transition, with no measure or critical-limit assertion. -/
def LocalTransitions : Prop :=
  ∀ (h : PField) (L : Loop), L.IsSimple →
    L.trace ⊆ pt '' points pWin → S08.surroundsZero L →
    ∀ D : Set ℂ, (D = inside L ∨ D = outside pWin L) →
    ∀ (A B : Set ℂ) (u : FlatSide h D A) (v : FlatSide h D B),
      A ⊆ flat L.trace → B ⊆ flat L.trace →
        ∀ x ∈ u.I, u.f x ∈ B → ∃ p : Patch u v, x ∈ p.I

/-- Critical transport for one given transition. No Jordan geometry is needed. -/
def PatchCovariance : Prop :=
  ∀ (h : PField) (D A B : Set ℂ) (u : FlatSide h D A) (v : FlatSide h D B)
    (p : Patch u v), u.length.restrict p.arc = v.length.restrict p.arc

theorem overlap_of_local (ht : LocalTransitions) (hc : PatchCovariance) :
    P721.Gap2 := by
  intro h L hs hsub h0 D hD A B u v hA hB
  let T : Set ℝ := {x | x ∈ u.I ∧ u.f x ∈ B}
  have cover : T ⊆ ⋃ p : Patch u v, p.I := by
    intro x hx
    obtain ⟨p, hp⟩ := ht h L hs hsub h0 D hD A B u v hA hB x hx.1 hx.2
    exact mem_iUnion.2 ⟨p, hp⟩
  obtain ⟨C, hC, hcover⟩ := (HereditarilyLindelofSpace.isLindelof T).elim_countable_subcover
    (fun p : Patch u v => p.I) (fun p => p.edge.1) cover
  let : Countable C := hC.to_subtype
  have he : A ∩ B = ⋃ p : C, p.val.arc := by
    apply Subset.antisymm
    · rintro z ⟨hzA, hzB⟩
      rw [← u.image] at hzA
      obtain ⟨x, hx, rfl⟩ := hzA
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcover ⟨hx, hzB⟩)
      exact mem_iUnion.2 ⟨⟨p, hp⟩, x, hxp, rfl⟩
    · exact iUnion_subset fun p => p.val.arc_subset
  rw [he]
  exact Measure.restrict_iUnion_congr.2 fun p => hc h D A B u v p.val

end CriticalFK.P893

#print axioms CriticalFK.P893.overlap_of_local
