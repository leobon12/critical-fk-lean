import CriticalFK.P656CompleteBridge

/-! P656: face surgery, including the endpoint test for a monogon. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open I01 S03 S08 S48 P490 F14

variable {k : ℕ} {x : FiniteSample k}
variable {D : EmbeddedDisk (ST1.representative x.1.1)} {b : SlotFrame}

theorem valid_from_rim (hi : Function.Injective D.dart) {j : ℕ}
    (hrim : D.boundary.rotate j = frameRim b) : (PeelState.mk D b).Valid := by
  apply valid_of_rim hi _ hrim
  change b.slots.Nodup
  rw [← List.nodup_reverse, slots_of_rim, ← hrim]
  simpa using boundary_nodup D hi

theorem monogon_endpoints (h : Placed D) {A B : Filling} {w : List Bool} {e}
    (H : RW A.2 B.2 w) (hj : FJoin A.2 B.2 w D.filling e)
    (hk : ct w true w.length = 1) :
    sideOrigin _ (D.dart (e (.inl (.inr false)))) =
      sideOrigin _ (D.dart (diskFlip _ (e (.inl (.inr false))))) := by
  obtain ⟨a,ha,hn⟩ := H.next_root
  have ha0 : boundaryDart B.2 0 = some a := by simpa [hk] using ha
  have he := root_inv (fun a => sideOrigin _ (D.dart (e a))) H (face_turn hj h.vertex) ha0
  have hv := h.vertex.next (e (.inl (.inr false)))
  rw [← hj.2.1, hn] at hv
  exact he.symm.trans hv

theorem endpoints_test (hz : (PeelState.mk D b).Valid)
    {d : DiskDart D.filling.2} (hd : sideNumber (D.dart d) = b.active) :
    (∃ a, sideNumber (D.dart a) = b.active ∧
      sideOrigin _ (D.dart a) = sideOrigin _ (D.dart (diskFlip _ a))) ↔
      sideOrigin _ (D.dart d) = sideOrigin _ (D.dart (diskFlip _ d)) := by
  constructor
  · rintro ⟨a,ha,hv⟩
    have he : a=d := hz.1 (sideNumber_injective (ha.trans hd.symm))
    simpa only [he] using hv
  · exact fun hv => ⟨d,hd,hv⟩

theorem face_frame (hz : (PeelState.mk D b).Valid) (hrim : D.boundary = frameRim b)
    {E : EmbeddedDisk (ST1.representative x.1.1)} (hi : Function.Injective E.dart)
    {s : Side} {runs : List ℕ} (hk : 0 < runs.length)
    (hb : 2 ≤ b.lengths.get s + runs.length)
    (hE : E.boundary.drop (runs.length-1) = b.left.reverse ++ b.target :: b.right)
    (hnew : ∀ v ∈ E.boundary.take (runs.length-1), v ∉ D.boundary)
    (hlen : runs.length-1 ≤ E.boundary.length) (coincide : Bool)
    (hmono : runs.length=1 → coincide=true) :
    ∃ c replacement, applySlot b (.face s runs.length replacement coincide) = some c ∧
      (PeelState.mk E c).Valid ∧ lengthStep b.lengths (.face s runs) = some c.lengths ∧
      ∀ v ∈ replacement, v ∈ E.boundary ∧ v ∉ D.boundary := by
  have htarget : b.target ∈ D.boundary := by rw [hrim]; simp [frameRim]
  by_cases hk1 : runs.length=1
  · have he : E.boundary = b.left.reverse ++ b.target :: b.right := by simpa [hk1] using hE
    cases s with
    | left =>
      have hl : 0 < b.left.length := by change 2 ≤ b.left.length+runs.length at hb; omega
      obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr (by simpa using hl.ne'))
      let u := b.left.dropLast
      have hu : b.left=u++[a] := (List.dropLast_append_getLast? a ha).symm
      let c : SlotFrame := ⟨b.target,a,u,b.right⟩
      refine ⟨c,[],?_,?_,?_,by simp⟩
      · simpa only [hk1,hmono hk1] using face_slot_left_one hz.2.1 hu
      · apply valid_from_rim hi (j := 0)
        simpa [frameRim,c,hu,List.reverse_append,List.append_assoc] using he
      · simp [lengthStep,SlotFrame.lengths,SideLengths.get,SideLengths.set,hk1,c,hu]
    | right =>
      have hl : 0 < b.right.length := by change 2 ≤ b.right.length+runs.length at hb; omega
      obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr (by simpa using hl.ne'))
      let u := b.right.dropLast
      have hu : b.right=u++[a] := (List.dropLast_append_getLast? a ha).symm
      let c : SlotFrame := ⟨b.target,a,b.left,u⟩
      let arc := b.left.reverse ++ b.target :: u
      have he' : E.boundary=arc++[a] := by simpa [hu,arc,List.append_assoc] using he
      refine ⟨c,[],?_,?_,?_,by simp⟩
      · simpa only [hk1,hmono hk1] using face_slot_right_one hz.2.1 hu
      · apply valid_from_rim hi (j := arc.length)
        rw [he',rotate_snoc]
        rfl
      · simp [lengthStep,SlotFrame.lengths,SideLengths.get,SideLengths.set,hk1,c,hu]
  · let new := E.boundary.take (runs.length-1)
    have hnewlen : new.length=runs.length-1 := by simp [new,hlen]
    have hdecomp : E.boundary=new++(b.left.reverse++b.target::b.right) := by
      rw [← hE]; exact (List.take_append_drop _ _).symm
    have hnot : b.target ∉ new := fun ht => hnew _ ht htarget
    have hfresh : ∀ v ∈ new, v ∈ E.boundary ∧ v ∉ D.boundary :=
      fun v hv => ⟨List.mem_of_mem_take hv,hnew v hv⟩
    cases s with
    | left =>
      cases hn : new with
      | nil => simp only [hn,List.length_nil] at hnewlen; omega
      | cons a u =>
        have hk' : runs.length=u.length+2 := by simp only [hn,List.length_cons] at hnewlen; omega
        let c : SlotFrame := ⟨b.target,a,b.left++u.reverse,b.right⟩
        have hnot' : b.target ∉ u.reverse++[a] := by simpa [hn,and_comm] using hnot
        refine ⟨c,u.reverse++[a],?_,?_,?_,?_⟩
        · simpa only [hk',List.length_reverse] using face_slot_left_grow hz.2.1 u.reverse a hnot' coincide
        · apply valid_from_rim hi (j := 0)
          simpa [frameRim,c,hn,List.reverse_append,List.append_assoc] using hdecomp
        · simp [lengthStep,SlotFrame.lengths,SideLengths.get,SideLengths.set,hk',c] <;> omega
        · intro v hv
          apply hfresh v
          simpa [hn,or_comm] using hv
    | right =>
      have hne : new≠[] := by intro hh; simp only [hh,List.length_nil] at hnewlen; omega
      obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hne)
      let u := new.dropLast
      have hn : new=u++[a] := (List.dropLast_append_getLast? a ha).symm
      have hk' : runs.length=u.length+2 := by simp only [hn,List.length_append,List.length_singleton] at hnewlen; omega
      let c : SlotFrame := ⟨b.target,a,b.left,b.right++u⟩
      refine ⟨c,u++[a],?_,?_,?_,?_⟩
      · simpa only [hk'] using face_slot_right_grow hz.2.1 u a (hn ▸ hnot) coincide
      · apply valid_from_rim hi (j := u.length)
        rw [hdecomp,hn,List.append_assoc,List.rotate_append_length_eq]
        simp [frameRim,c,List.append_assoc]
      · simp [lengthStep,SlotFrame.lengths,SideLengths.get,SideLengths.set,hk',c] <;> omega
      · simpa only [hn] using hfresh

end CriticalFK.P656
