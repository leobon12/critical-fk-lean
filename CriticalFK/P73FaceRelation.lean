import CriticalFK.P73FaceReconstruction
import CriticalFK.P73FaceRingStatistics

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv P84

variable {p : ℕ} (hp : 0 < p)

abbrev FaceDisk (p : ℕ) := {D : PositiveDisk p // ¬ IsBridgeDisk D}

def FaceRel (D : PositiveDisk p) (b : FaceData p) : Prop :=
  Nonempty (P72.Enc (representative D.2.val)
    (faceRing b.2.2 b.2.1.2.2 (b.1+1) (by omega) (by omega) b.2.1.2.1.val).flipP
    (faceRing b.2.2 b.2.1.2.2 (b.1+1) (by omega) (by omega) b.2.1.2.1.val).nextP
    (faceRingCrossed b.2.2 b.2.1.2.2 (b.1+1) (by omega) (by omega) b.2.1.2.1)
    (.inl (faceRoot b.2.2 b.2.1.2.2)))

theorem faceRel_not_bridge {D : PositiveDisk p} {b : FaceData p} (hb : FaceRel hp D b) :
    ¬ IsBridgeDisk D := by
  obtain ⟨e⟩ := hb
  intro hh
  have he := (enc_face_iff e _ _).mp hh
  rw [e.flip,e.root] at he
  exact faceRing_not_bridge b.2.2 b.2.1.2.2 (b.1+1) (by omega) (by omega) b.2.1.2.1 he.symm

theorem faceRel_exists (D : FaceDisk p) : ∃ b : FaceData p, FaceRel hp D.val b := by
  obtain ⟨k,l,q,O,E,hk,hle,w,hper,he⟩ := face_reconstruction D.val.2.property D.property
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hq : q = p+j-1 := by omega
  subst q
  exact ⟨⟨j,⟨l,w,E⟩,O⟩,he⟩

theorem faceRel_right_unique {D : PositiveDisk p} {b b' : FaceData p}
    (hb : FaceRel hp D b) (hb' : FaceRel hp D b') : b = b' := by
  rcases b with ⟨i,⟨l,w,E⟩,O⟩
  rcases b' with ⟨j,⟨l',w',E'⟩,O'⟩
  obtain ⟨e⟩ := hb
  obtain ⟨e'⟩ := hb'
  have hr : (e.e.symm.trans e'.e) (.inl (faceRoot O E)) = .inl (faceRoot O' E') := by
    change e'.e (e.e.symm _) = _
    exact (congrArg e'.e (e.e.symm_apply_eq.mpr e.root.symm)).trans e'.root
  have hi := (encIso e).symm.trans (encIso e')
  obtain ⟨hij,hll,-⟩ := faceRing_iso_parameters O E (i+1) (by omega) (by omega) w
    O' E' (j+1) (by omega) (by omega) w' (e.e.symm.trans e'.e) hi hr
  have heij : i = j := by omega
  subst j
  subst l'
  obtain ⟨hw,hO,hE⟩ := faceRing_iso_unique O E (i+1) (by omega) (by omega) O' E' w w'
    (e.e.symm.trans e'.e) hi hr
  subst w'
  subst O'
  subst E'
  rfl

theorem faceRel_left_unique {D E : PositiveDisk p} {b : FaceData p}
    (hD : FaceRel hp D b) (hE : FaceRel hp E b) : D = E :=
  enc_positive_unique D E hD.some hE.some

theorem faceRel_surjective (b : FaceData p) : ∃ D : FaceDisk p, FaceRel hp D.val b := by
  have heq : p+b.1-1+2-(b.1+1) = p := by omega
  have hh := faceRing_realize b.2.2 b.2.1.2.2 (b.1+1) (by omega) (by omega) b.2.1.2.1.val
  rw [heq] at hh
  obtain ⟨D,he⟩ := hh
  have hD : FaceRel hp D b := he
  exact ⟨⟨D,faceRel_not_bridge hp hD⟩,hD⟩

def faceEquiv : FaceDisk p ≃ FaceData p :=
  Equiv.ofBijective (fun D => (faceRel_exists hp D).choose) ⟨by
    intro D E he
    apply Subtype.ext
    apply faceRel_left_unique hp (faceRel_exists hp D).choose_spec
    change (faceRel_exists hp D).choose = (faceRel_exists hp E).choose at he
    exact he.symm ▸ (faceRel_exists hp E).choose_spec, by
    intro b
    obtain ⟨D,hD⟩ := faceRel_surjective hp b
    exact ⟨D,faceRel_right_unique hp (faceRel_exists hp D).choose_spec hD⟩⟩

theorem faceEquiv_spec (D : FaceDisk p) : FaceRel hp D.val (faceEquiv hp D) :=
  (faceRel_exists hp D).choose_spec

theorem faceRel_volume {D : PositiveDisk p} {b : FaceData p} (h : FaceRel hp D b) :
    diskVolume (.inr D) = b.1+1+b.2.1.1+diskVolume b.2.1.2.2+diskVolume b.2.2 := by
  obtain ⟨e⟩ := h
  have hh := cycleCount_equiv (faceRotation (representative D.2.val).1.val) _ e.e e.face
  rw [cycleCount_rotation] at hh
  change Fintype.card (Face (representative D.2.val).1.val) = _ at hh
  change Fintype.card (Face (representative D.2.val).1.val) - 1 = _
  rw [hh,faceRing_volume]
  omega

theorem faceRel_loops {D : PositiveDisk p} {b : FaceData p} (h : FaceRel hp D b) :
    diskLoops (.inr D) = 1+diskLoops b.2.1.2.2+diskLoops b.2.2 := by
  change loopCount (representative D.2.val) = _
  rw [enc_loopCount h.some]
  unfold faceRingCrossed
  rw [faceRing_loops]
  omega

#print axioms faceEquiv
#print axioms faceRel_volume
#print axioms faceRel_loops
end CriticalFK.P73
