import CriticalFK.P656JoinBoundary
import CriticalFK.P656Surgery

/-! P656: admissible rooted bridges give incidence-certified peel events. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48 P490 F14

variable {k : ℕ} {x : FiniteSample k}
variable {D : EmbeddedDisk (ST1.representative x.1.1)} {b : SlotFrame}

theorem append_cons_parts {l m r s : List ℕ} {a p : ℕ}
    (hl : l.length=m.length) (he : l++a::r=m++p::s) : l=m ∧ a=p ∧ r=s := by
  have hleft : l=m := by
    have ht := congrArg (List.take l.length) he
    rw [List.take_left,hl,List.take_left] at ht
    exact ht
  rw [hleft] at he
  exact ⟨hleft,List.cons.inj (List.append_cancel_left he)⟩

theorem active_join {α : Type} {f g : α → α} {c : α → Prop} {root : α} {e : α ≃ DiskDart D.filling.2}
    (h : IsJoin D.filling f g c root e) (hrim : D.boundary = frameRim b) :
    ActiveModel ⟨D,b⟩ f g c root e := by
  have hp : 0 < D.filling.1 := by
    have hh := congrArg List.length hrim
    rw [boundary_length, frameRim_length] at hh
    dsimp [SlotFrame.lengths, SideLengths.perimeter] at hh
    omega
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  have he := boundary_get_eq D hp (h.2.2.2 0 hp)
  rw [hrim] at he
  exact (Option.some.inj he).symm

theorem valid_of_rim (hi : Function.Injective D.dart) (hb : b.Valid) {j : ℕ}
    (hrim : D.boundary.rotate j = frameRim b) : (PeelState.mk D b).Valid := by
  refine ⟨hi, hb, j+b.left.length+2, ?_⟩
  rw [slots_of_rim, ← hrim, List.rotate_rotate, Nat.add_assoc]

theorem bridge_anchors (h : Placed D) {A B : Filling} {e}
    (hj : BJoin A.2 B.2 D.filling e) (hp : A.1+B.1+2=D.filling.1) :
    ∃ t u : ST1.Flag (ST4.size k),
      ST1.flagInclusion (ST1.representative x.1.1).1.val t
        (ST1.triangleCorner (if D.blue then 0 else 2)) = sideOrigin _ (D.dart (e (.inr true))) ∧
      ST1.flagInclusion (ST1.representative x.1.1).1.val u
        (ST1.triangleCorner (if D.blue then 0 else 2)) = sideOrigin _ (D.dart (e (.inr false))) := by
  have h0 : Slot D.filling.2 (e (.inr false)) := ⟨0, hj.2.2.2 0 (by omega)⟩
  have h1 : Slot D.filling.2 (e (.inr true)) := ⟨A.1+1, by
    rw [hj.2.2.2 _ (by omega), iter_mid]⟩
  obtain ⟨t, ht⟩ := origin_anchor _ D.blue (h.rim _ h1)
  obtain ⟨u, hu⟩ := origin_anchor _ D.blue (h.rim _ h0)
  exact ⟨t,u,ht,hu⟩

theorem complete_bridge_left (hz : (PeelState.mk D b).Valid) (h : Placed D)
    (hrim : D.boundary = frameRim b) {A B : Filling} {e}
    (hj : BJoin A.2 B.2 D.filling e) (hp : A.1+B.1+2=D.filling.1)
    (hbound : A.1+2 ≤ b.left.length) : ∃ a, IsPeelEvent x ⟨D,b⟩ a := by
  obtain ⟨t,u,ht,hu⟩ := bridge_anchors h hj hp
  let DA := inPiece D ⟨A, fun a => e (.inl (.inl a))⟩ t D.blue
  let DB := inPiece D ⟨B, fun a => e (.inl (.inr a))⟩ u D.blue
  have hA : DA.boundary.length = A.1 := boundary_length DA
  have hB : DB.boundary.length = B.1 := boundary_length DB
  have hm := active_join hj hrim
  have hroot : sideNumber (D.dart (e (.inr false))) = b.active := hm.2.2.2
  have hd := bridge_boundary hj hp t u D.blue D.blue
  change D.boundary = _ :: (DA.boundary ++ _ :: DB.boundary) at hd
  rw [hroot, hrim] at hd
  obtain ⟨v,a,p,w,hl,hw⟩ := split_two b.left hbound
  let c : SlotFrame := ⟨b.target,a,v,b.right⟩
  have hs : applySlot b (.bridge .left A.1 p) = some c := by
    simpa only [hw] using bridge_slot_left hz.2.1 hl
  have he : w.reverse ++ p :: frameRim c = DA.boundary ++ sideNumber (D.dart (e (.inr true))) :: DB.boundary := by
    simpa [frameRim,c,hl,List.reverse_append,List.append_assoc] using (List.cons.inj hd).2
  have hh := append_cons_parts (by simp only [List.length_reverse,hA,hw]) he
  have hp' := hh.2.1.symm
  have hsurv := hh.2.2.symm
  have hc : c.Valid := (P160.bridge_rule_left b A.1 p c hz.2.1 hs).1
  have hi : Function.Injective DB.dart := hz.1.comp ((bridge_sub_right hj hp).inj)
  have hZ : (PeelState.mk DB c).Valid := valid_of_rim hi hc (j := 0) (by simpa using hsurv)
  refine ⟨⟨.bridge .left A.1, .bridge .left A.1 p, DA, ⟨DB,c⟩⟩, hz, hZ, hs, ?_, ?_⟩
  · change lengthStep b.lengths (.bridge .left A.1) = some c.lengths
    have he := (P160.L5_10a_of.1 b .left A.1 p c hz.2.1 hs).2.2.2.2
    rw [he]
    simp [lengthStep, SlotFrame.lengths, SlotFrame.sideList, SideLengths.get, hbound]
  · refine ⟨rfl,rfl,rfl,?_,e (.inr false),hroot,?_⟩
    · exact ⟨e,hm,fun _ => rfl,fun _ => rfl,rfl,rfl,fun _ => ht,fun _ => hu⟩
    · rw [← hj.1]
      exact hp'

theorem complete_bridge_right (hz : (PeelState.mk D b).Valid) (h : Placed D)
    (hrim : D.boundary = frameRim b) {A B : Filling} {e}
    (hj : BJoin A.2 B.2 D.filling e) (hp : A.1+B.1+2=D.filling.1)
    (hbound : B.1+2 ≤ b.right.length) : ∃ a, IsPeelEvent x ⟨D,b⟩ a := by
  obtain ⟨t,u,ht,hu⟩ := bridge_anchors h hj hp
  let DA := inPiece D ⟨A, fun a => e (.inl (.inl a))⟩ t D.blue
  let DB := inPiece D ⟨B, fun a => e (.inl (.inr a))⟩ u D.blue
  have hA : DA.boundary.length = A.1 := boundary_length DA
  have hB : DB.boundary.length = B.1 := boundary_length DB
  have hm := active_join hj hrim
  have hroot : sideNumber (D.dart (e (.inr false))) = b.active := hm.2.2.2
  have hd := bridge_boundary hj hp t u D.blue D.blue
  change D.boundary = _ :: (DA.boundary ++ _ :: DB.boundary) at hd
  rw [hroot, hrim] at hd
  obtain ⟨v,a,p,w,hl,hw⟩ := split_two b.right hbound
  let c : SlotFrame := ⟨b.target,a,b.left,v⟩
  let arc := b.left.reverse ++ b.target :: v
  have hlen : A.1 = arc.length+1 := by
    have hh := valid_perimeter hz
    dsimp [SlotFrame.lengths, SideLengths.perimeter] at hh
    simp only [arc, List.length_append, List.length_reverse, List.length_cons]
    rw [hl, List.length_append, List.length_cons, List.length_cons, hw] at hh
    omega
  have he : (arc ++ [a]) ++ p :: w = DA.boundary ++ sideNumber (D.dart (e (.inr true))) :: DB.boundary := by
    simpa only [arc,frameRim, hl, List.cons_append,List.nil_append,List.append_assoc] using (List.cons.inj hd).2
  have hh := append_cons_parts (by simp only [List.length_append,List.length_singleton,hA,hlen]) he
  have hp' := hh.2.1.symm
  have hsurv := hh.1.symm
  have hr : DA.boundary.rotate (A.1-1) = frameRim c := by
    rw [hsurv, hlen, Nat.add_sub_cancel, rotate_snoc]
    rfl
  have hs : applySlot b (.bridge .right B.1 p) = some c := by
    simpa only [hw] using bridge_slot_right hz.2.1 hl
  have hc : c.Valid := (P160.L5_10a_of.1 b .right B.1 p c hz.2.1 hs).1
  have hi : Function.Injective DA.dart := hz.1.comp ((bridge_sub_left hj hp).inj)
  have hZ : (PeelState.mk DA c).Valid := valid_of_rim hi hc hr
  refine ⟨⟨.bridge .right B.1, .bridge .right B.1 p, DB, ⟨DA,c⟩⟩, hz, hZ, hs, ?_, ?_⟩
  · change lengthStep b.lengths (.bridge .right B.1) = some c.lengths
    have he := (P160.L5_10a_of.1 b .right B.1 p c hz.2.1 hs).2.2.2.2
    rw [he]
    simp [lengthStep, SlotFrame.lengths, SlotFrame.sideList, SideLengths.get, hbound]
  · refine ⟨rfl,rfl,rfl,?_,e (.inr false),hroot,?_⟩
    · exact ⟨e,hm,fun _ => rfl,fun _ => rfl,rfl,rfl,fun _ => ht,fun _ => hu⟩
    · rw [← hj.1]
      exact hp'

end CriticalFK.P656
