import CriticalFK.P1284Bridge
import CriticalFK.P1284FaceRegular

/-! Two independent monogon identities finish split inheritance. All dart
incidences, cell containment, rerooting, bridges, and larger parent rings
are already proved. No additional perimeter restriction is imposed. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1284
open I01 S03 S08 P490 P506

/-- Vertex restriction when all outer slots of a ring are consumed.
Use P503.faceLabels_flip/next (P503FaceTransport.lean) to pass to P73.faceRing.
Generalize the cG_step/blue_vertex/red_vertex argument in P84GlueCount.lean
from cycle classes to any invariant function; it restricts to the old darts.
Remove the two inserted chord/cap darts using P73.pointInsert_at/new/other
(P73PointInsertion.lean), then use P84.dA_apply/dP_apply (P84Disks.lean).
The outer point is vacuous; the inner point is also vacuous. -/
def Gap1 : Prop :=
  ∀ (k q : ℕ) (D : Disk k) (E : Disk q) (side : F14.Side) (runs : List ℕ),
    0 < runs.length → runs.sum = k → q + 1 = runs.length →
    ∀ (β : Type) (v : FaceDart D E (runWord side runs).length → β),
      (∀ a, v (faceNext D E (runWord side runs) (faceFlip D E a)) = v a) →
      Turn ⟨k, D⟩ (fun a => v (.inl (.inl (.inl a)))) ∧
      Turn ⟨q, E⟩ (fun a => v (.inl (.inl (.inr a))))

/-- Boundary colours for a monogon parent, given child colour turns.
This is independent of Gap1: the two child-turn contracts are explicit premises.
Use P656.piece_rim and P1284.face_sub_run to reduce to one boundary dart per child.
For the outer dart compare with the parent root through cap/chord insertion;
for the inner dart use one crossed ring link and P70.sideColor_flip.
Transport via P503.faceLabels (P503FaceTransport.lean); P84GlueCount's
blue_vertex/red_vertex identify the link endpoints. Empty rims are vacuous. -/
def Gap2 : Prop :=
  ∀ (n : ℕ+) (M : ST1.Decorated n) (T D E : EmbeddedDisk M)
    (side : F14.Side) (runs : List ℕ),
    T.filling.1 = 1 → DiskGeometry T → EmbeddedFaceModel T D E side runs →
    Turn D.filling (fun a => P70.sideColor M (D.dart a)) →
    Turn E.filling (fun a => P70.sideColor M (E.dart a)) →
    (∀ a, Slot D.filling.2 a → P70.sideColor M (D.dart a) = D.blue) ∧
    (∀ a, Slot E.filling.2 a → P70.sideColor M (E.dart a) = E.blue)

theorem face_inheritance_plan (h1 : Gap1) (h2 : Gap2) : FaceInheritance := by
  intro n M T D E side runs hT hm
  have hc := face_containment hT hm
  by_cases hp : T.filling.1 = 1
  · have hm' := hm
    obtain ⟨hk, hsum, hper, e, hj, hd, he, _⟩ := hm
    have hj' := active_join hT.injective hj
    obtain ⟨hsd, hse⟩ := face_sub_run hk hsum hper hj'
    have hmono : E.filling.1 + 1 = runs.length := by omega
    have hv := h1 D.filling.1 E.filling.1 D.filling.2 E.filling.2 side runs
      hk hsum hmono _ (fun a => sideOrigin M (T.dart (e a)))
      (face_turn (s := fun a => sideOrigin M (T.dart a)) hj' hT.turn)
    have hcol := h1 D.filling.1 E.filling.1 D.filling.2 E.filling.2 side runs
      hk hsum hmono _ (fun a => P70.sideColor M (T.dart (e a)))
      (face_turn (s := fun a => P70.sideColor M (T.dart a)) hj' (geometry_placed hT).color)
    have hDc : Turn D.filling (fun a => P70.sideColor M (D.dart a)) := by
      intro a; simp only [hd]; exact hcol.1 a
    have hEc : Turn E.filling (fun a => P70.sideColor M (E.dart a)) := by
      intro a; simp only [he]; exact hcol.2 a
    obtain ⟨hrd, hre⟩ := h2 n M T D E side runs hp hT hm' hDc hEc
    refine ⟨geometry_of_sub hT _ hsd hd ?_ hrd,
      geometry_of_sub hT _ hse he ?_ hre, hc⟩
    · intro a; simp only [hd]; exact hv.1 a
    · intro a; simp only [he]; exact hv.2 a
  · have ht : 0 < T.filling.1 := by
      obtain ⟨_, _, _, e, _⟩ := hm
      exact pos_of_dart (e (.inl (.inr false)))
    obtain ⟨hd, he⟩ := face_geometry_regular hT hm (by omega)
    exact ⟨hd, he, hc⟩

theorem Gap4_of_plan (h1 : Gap1) (h2 : Gap2) : CriticalFK.P506.Gap4 :=
  Gap4_outline reroot_inheritance bridge_inheritance (face_inheritance_plan h1 h2)

#print axioms Gap4_of_plan
end CriticalFK.P1284
