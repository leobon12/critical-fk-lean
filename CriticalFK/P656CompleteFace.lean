import CriticalFK.P656FaceSurgery

/-! P656: an admissible face with the physical coin gives a peel event. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48 P490 F14

variable {k : ℕ} {x : FiniteSample k}
variable {D : EmbeddedDisk (ST1.representative x.1.1)} {b : SlotFrame}

theorem complete_face (hz : (PeelState.mk D b).Valid) (h : Placed D)
    (hrim : D.boundary = frameRim b) {A B : Filling} {s : Side} {runs : List ℕ} {e}
    (hk : 0 < runs.length) (hsum : A.1=runs.sum)
    (hj : FJoin A.2 B.2 (runWord s runs) D.filling e)
    (hp : B.1+2=D.filling.1+runs.length) (hb : 2 ≤ b.lengths.get s+runs.length)
    (hsdir : ∀ t, D.dart (diskNext _ (diskFlip _ (e (.inl (.inr false)))) ) = .inl t →
      s = if physicalDirection x t then .right else .left) :
    ∃ a, IsPeelEvent x ⟨D,b⟩ a := by
  have hpos : 2 ≤ D.filling.1 := by
    rw [valid_perimeter hz]; simp [SideLengths.perimeter]
  have H := run_RW A.2 B.2 s hk hsum (by omega)
  have hp' : B.1+2=D.filling.1+ct (runWord s runs) true (runWord s runs).length := by
    rwa [run_true]
  have hm := active_join hj hrim
  have hroot : sideNumber (D.dart (e (.inl (.inr false)))) = b.active := hm.2.2.2
  obtain ⟨i,hwi,_,hn⟩ := H.next_flipRoot
  have hc : diskCrossed D.filling.2 (e (.inr (i,true))) := (hj.2.2.1 _).1 trivial
  obtain ⟨t,ht⟩ := (h.cross _).1 hc
  have ht' : D.dart (diskNext _ (diskFlip _ (e (.inl (.inr false))))) = .inl t := by
    rw [← hj.1,← hj.2.1]
    change D.dart (e (faceNext A.2 B.2 (runWord s runs) (.inl (.inr true)))) = _
    rw [hn,ht]
  have hside := hsdir t ht'
  let DA := inPiece D ⟨A,fun a => e (.inl (.inl (.inl a)))⟩ t (!D.blue)
  let DB := inPiece D ⟨B,fun a => e (.inl (.inl (.inr a)))⟩ D.anchor D.blue
  have hd := face_boundary H hj hp' hpos D.anchor D.blue
  change D.boundary = _ :: DB.boundary.drop _ at hd
  rw [run_true,hroot,hrim] at hd
  have hE : DB.boundary.drop (runs.length-1) = b.left.reverse++b.target::b.right :=
    (List.cons.inj hd).2.symm
  have hnew := face_new_slots H hj hp' hz.1 D.anchor D.blue
  change ∀ v ∈ DB.boundary.take _, v ∈ DB.boundary ∧ v ∉ D.boundary at hnew
  rw [run_true] at hnew
  have hi : Function.Injective DB.dart := hz.1.comp (face_sub_outer H hj hp').inj
  let co := decide (sideOrigin _ (D.dart (e (.inl (.inr false)))) =
    sideOrigin _ (D.dart (diskFlip _ (e (.inl (.inr false))))))
  have hco : co=true ↔ ∃ a, sideNumber (D.dart a)=b.active ∧
      sideOrigin _ (D.dart a)=sideOrigin _ (D.dart (diskFlip _ a)) := by
    rw [endpoints_test hz hroot]
    exact decide_eq_true_iff
  have hmono : runs.length=1 → co=true := by
    intro hh
    apply decide_eq_true
    exact monogon_endpoints h H hj (by rw [run_true,hh])
  obtain ⟨c,replacement,hs,hZ,hl,hfresh⟩ := face_frame hz hrim hi hk hb hE
    (fun v hv => (hnew v hv).2) (by rw [boundary_length]; change runs.length-1 ≤ B.1; omega) co hmono
  refine ⟨⟨.face s runs,.face s runs.length replacement co,DA,⟨DB,c⟩⟩,
    hz,hZ,hs,hl,rfl,rfl,?_,hfresh,hco⟩
  refine ⟨hk,hsum.symm,hp,e,hm,fun _ => rfl,fun _ => rfl,rfl,rfl,i,t,?_,hside,fun _ => rfl⟩
  change D.dart (e (.inr (i,(runWord s runs)[i]))) = .inl t
  rw [hwi]
  exact ht

end CriticalFK.P656
