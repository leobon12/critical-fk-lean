import CriticalFK.P503EncodingSteps
import CriticalFK.P503Extraction

noncomputable section
open scoped Classical
namespace CriticalFK.P503
open S03 ST1 P73 I01 F14

theorem encodes_exists {p : ℕ} (D : Disk p) (coins : ℕ → Bool) :
    ∃ c, Encodes D coins c := by
  suffices ∀ n, ∀ p (D : Disk p), diskEdges D = n →
      ∀ coins : ℕ → Bool, ∃ c, Encodes D coins c from
    this (diskEdges D) p D rfl coins
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p T hn coins
    cases T with
    | inl T =>
      obtain ⟨u,hp⟩ := T
      subst p
      cases u
      exact ⟨.point,True.intro,⟨rfl,rfl⟩,fun i => Fin.elim0 i⟩
    | inr T =>
      by_cases hb : faceOf (representative T.2.val).1 (edgeFlip T.1 (root T.1)) =
          faceOf (representative T.2.val).1 (root T.1)
      · obtain ⟨q,r,A,B,hp,he⟩ := bridge_reconstruction T.2.property hb
        subst p
        have hT : BridgeAssembly A B (.inr T) :=
          (bridgeAssembly_iff A B).mpr ((isom_enc T _ _ _ _).mpr he)
        obtain ⟨hA,hB⟩ := bridge_children_smaller hT
        obtain ⟨A',hr⟩ := isReroot_exists A (if q ≤ r then 0 else q-1)
        have heq := (reroot_stats hr).2.2
        obtain ⟨a,ha⟩ := ih (diskEdges A') (by omega) q A' rfl coins
        obtain ⟨b,hb⟩ := ih (diskEdges B) (by omega) r B rfl
          (fun j => coins (j+(S19.ringSides a).length))
        exact ⟨.bridge a b,encodes_bridge ha hb hr hT⟩
      · let side : Side := if coins 0 then .right else .left
        obtain ⟨l,q,A,B,rs,hT⟩ := extract_face T side hb
        obtain ⟨hA,hB⟩ := face_children_smaller hT
        obtain ⟨B',hr⟩ := isReroot_exists B (ringRoot side rs.length q)
        have heq := (reroot_stats hr).2.2
        obtain ⟨a,ha⟩ := ih (diskEdges A) (by omega) l A rfl (fun j => coins (j+1))
        obtain ⟨b,hb⟩ := ih (diskEdges B') (by omega) q B' rfl
          (fun j => coins (j+(S19.ringSides a).length+1))
        exact ⟨.ring p side rs a b,encodes_ring T.2.property.1 rfl ha hb hr hT⟩

end CriticalFK.P503
