import CriticalFK.P659Raw
import CriticalFK.P656CompleteFace
import CriticalFK.P656Unroot

/-! P659: the same intrinsic root and physical coin give the same admissible move. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P490 P656 F14

def sideCoin {k : ℕ} (x : FiniteSample k) : TutteSide (ST1.representative x.1.1) → Side
  | .inl t => if physicalDirection x t then .right else .left
  | .inr _ => .left

def rootCoin {k : ℕ} (x : FiniteSample k) (D : EmbeddedDisk (ST1.representative x.1.1)) : Side :=
  ((boundaryDart D.filling.2 0).map
    (fun a => sideCoin x (D.dart (diskNext _ (diskFlip _ a))))).getD .left

theorem rootCoin_join {k : ℕ} {x : FiniteSample k} {D : EmbeddedDisk (ST1.representative x.1.1)}
    {α : Type} {f g : α → α} {c : α → Prop} {root : α} {e}
    (hp : 0<D.filling.1) (h : IsJoin D.filling f g c root e) :
    rootCoin x D=sideCoin x (D.dart (diskNext _ (diskFlip _ (e root)))) := by
  simp only [rootCoin,h.2.2.2 0 hp,Function.iterate_zero,Function.id_def,
    Option.map_some,Option.getD_some]

theorem event_fits_root {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)} (h : Located z.disk)
    {D : Filling} {r} (hr : Rooted z D r)
    {a : PeelEvent (ST1.representative x.1.1)} (ha : IsPeelEvent x z a) :
    P480.Fits (rootCoin x (atRoot z.disk D r)) a.step := by
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨hz,hZ,hs,hl,hm⟩ := ha
  dsimp only at hz hZ hs hl hm ⊢
  cases step with
  | bridge s j => trivial
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree replacement coincide =>
      obtain ⟨rfl,rfl,hm,_⟩ := hm
      obtain ⟨e,he,t,ht,hs⟩ := face_physical_side h hz hm
      have hJ := hr.join hz.1 he
      have hp : 0<(atRoot z.disk D r).filling.1 := by
        change 0<D.1
        rw [hr.per,valid_perimeter hz]; simp [SideLengths.perimeter]
      change s=rootCoin x (atRoot z.disk D r)
      rw [rootCoin_join hp hJ]
      have hf := hr.1.choose_spec.2.1
      have hn := hr.1.choose_spec.2.2.1
      change s=sideCoin x (z.disk.dart (r (diskNext D.2
        (diskFlip D.2 (r.symm (e (.inl (.inr false))))))))
      rw [hn,hf,r.apply_symm_apply,ht]
      exact hs

theorem raw_complete {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)} (hz : z.Valid) (h : Placed z.disk)
    {D : Filling} {r} (hr : Rooted z D r) {a : Step} {C R : Piece D}
    (hA : Raw D a C R) (hs : P480.Fits (rootCoin x (atRoot z.disk D r)) a)
    (hl : lengthStep z.frame.lengths a ≠ none) : ∃ ev, IsPeelEvent x z ev := by
  let T := atRoot z.disk D r
  have hrim : T.boundary=frameRim z.frame := hr.rim hz
  have hv : (PeelState.mk T z.frame).Valid :=
    valid_from_rim (hz.1.comp r.injective) (j:=0) (by simpa using hrim)
  have hp : 0<T.filling.1 := by
    rw [valid_perimeter hv]; simp [SideLengths.perimeter]
  have hplaced : Placed T := h.reroot hr.1.choose_spec
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hl
  have hnum := P480.step_perimeter hc
  suffices ∃ ev, IsPeelEvent x ⟨T,z.frame⟩ ev by
    obtain ⟨ev,hev⟩ := this
    exact ⟨ev,event_unroot hz hr.1.choose_spec hev⟩
  rcases a with ⟨_ | _,j⟩ | ⟨s,runs⟩
  · obtain ⟨hj,hper,e,he,_⟩ := hA
    apply complete_bridge_left (A:=C.filling) (B:=R.filling) hv hplaced hrim he hper
    dsimp only at hnum
    rw [hj]
    exact hnum.1
  · obtain ⟨hj,hper,e,he,_⟩ := hA
    apply complete_bridge_right (A:=R.filling) (B:=C.filling) hv hplaced hrim he hper
    dsimp only at hnum
    rw [hj]
    exact hnum.1
  · obtain ⟨hk,hj,hper,e,he,_⟩ := hA
    apply complete_face hv hplaced hrim hk hj he hper hnum.2.1
    intro t ht
    change s=rootCoin x T at hs
    rw [rootCoin_join hp he,ht] at hs
    exact hs

#print axioms event_fits_root
#print axioms raw_complete
end CriticalFK.P659
