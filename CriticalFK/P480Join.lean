import CriticalFK.P480Face

/-! P480: existence, uniqueness and weights of the two joins. -/
noncomputable section
open scoped Classical ENNReal
namespace CriticalFK.P480
open Equiv ST1 S03 P84 S48

theorem join_pos {D : S08.Filling} {α : Type} {flip next : α → α} {crossed : α → Prop} {rt : α}
    {e : α ≃ DiskDart D.2} (_ : IsJoin D flip next crossed rt e) : ∃ T : PositiveDisk D.1, D = ⟨D.1, .inr T⟩ := by
  obtain ⟨p, u | T⟩ := D
  · exact Fin.elim0 (e rt)
  · exact ⟨T, rfl⟩

theorem BrJ.pos {D C E : S08.Filling} (h : BrJ D C E) : ∃ T : PositiveDisk D.1, D = ⟨D.1, .inr T⟩ :=
  join_pos h.choose_spec
theorem FcJ.pos {D C E : S08.Filling} {w} (h : FcJ D C E w) : ∃ T : PositiveDisk D.1, D = ⟨D.1, .inr T⟩ :=
  join_pos h.choose_spec

theorem enc_unique {p : ℕ} (T T' : PositiveDisk p) {β : Type} {φ ν : Perm β} {P : β → Prop} {r : β}
    (h : Nonempty (P72.Enc (representative T.2.val) φ ν P r))
    (h' : Nonempty (P72.Enc (representative T'.2.val) φ ν P r)) : T = T' :=
  P73.enc_positive_unique T T' h.some h'.some

/-! Bridges. -/

theorem BrJ.source_unique {D D' C E : S08.Filling} (h : BrJ D C E) (h' : BrJ D' C E) (hp : D.1 = D'.1) : D = D' := by
  obtain ⟨T, hT⟩ := h.pos
  obtain ⟨T', hT'⟩ := h'.pos
  obtain ⟨p, D⟩ := D
  obtain ⟨p', D'⟩ := D'
  obtain rfl : p = p' := hp
  rw [hT] at h ⊢
  rw [hT'] at h' ⊢
  rw [enc_unique T T' ((brJ_iff T C.2 E.2).mp h) ((brJ_iff T' C.2 E.2).mp h')]

theorem BrJ.pieces_unique {D C E C' E' : S08.Filling} (h : BrJ D C E) (h' : BrJ D C' E') : C = C' ∧ E = E' := by
  obtain ⟨T, hT⟩ := h.pos
  rw [hT] at h h'
  obtain ⟨e⟩ := (brJ_iff T C.2 E.2).mp h
  obtain ⟨f⟩ := (brJ_iff T C'.2 E'.2).mp h'
  exact P73.bridge_iso_unique C.2 E.2 C'.2 E'.2 (e.e.symm.trans f.e)
    ((P73.encIso e).symm.trans (P73.encIso f)) (by simp [← e.root, f.root])

theorem brJ_exists (C E : S08.Filling) : ∃ D : S08.Filling, D.1 = C.1 + E.1 + 2 ∧ BrJ D C E := by
  obtain ⟨T, ⟨e⟩⟩ := P73.bridgeJoin_realize C.2 E.2
  have hT := P73.bridgeJoin_isDisk C.2 E.2 e
  obtain ⟨f⟩ := P72.enc_representative e
  let D : PositiveDisk (C.1 + E.1 + 2) := ⟨_, ⟨Quotient.mk _ T,
    P71.isDisk_of_isom (isom_symm (P73.representative_mk_isom T)) hT⟩⟩
  exact ⟨⟨_, .inr D⟩, rfl, (brJ_iff D C.2 E.2).mpr ⟨f⟩⟩

theorem BrJ.weight {D C E : S08.Filling} (h : BrJ D C E) : fWeight D = fWeight C * fWeight E := by
  obtain ⟨T, hT⟩ := h.pos
  rw [hT] at h ⊢
  obtain ⟨e⟩ := (brJ_iff T C.2 E.2).mp h
  have hv : diskVolume (.inr T : Disk D.1) = diskVolume C.2 + diskVolume E.2 := by
    have hf := P73.cycleCount_equiv (nu T) _ e.e e.face
    rw [P73.cycleCount_rotation] at hf
    change Fintype.card (Face (representative T.2.val).1.val) = _ at hf
    change Fintype.card (Face (representative T.2.val).1.val) - 1 = _
    rw [hf]; exact P73.bridgeJoin_volume C.2 E.2
  have hl : diskLoops (.inr T : Disk D.1) = diskLoops C.2 + diskLoops E.2 :=
    (P73.enc_loopCount e).trans (P73.bridgeJoin_loops C.2 E.2)
  simp only [fWeight, diskWeight, hv, hl, pow_add]
  ring

/-! Rings. `Reads word w`: the word of bases is `w`. -/

def Reads (word : List Bool) {k l : ℕ} (w : P73.BaseRing k l) : Prop :=
  ∃ h : word.length = k + l, ∀ i : Fin word.length, word[i] = w.val.val (Fin.cast h i)

theorem Reads.eq {word word' : List Bool} {k l : ℕ} {w : P73.BaseRing k l} (h : Reads word w) (h' : Reads word' w) :
    word = word' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  refine List.ext_getElem (h1.trans h1'.symm) fun i hi hi' => ?_
  exact (h2 ⟨i, hi⟩).trans (h2' ⟨i, hi'⟩).symm

section
variable {D D' C E C' E' : S08.Filling} {k k' : ℕ} {word word' : List Bool}

theorem FcJ.source_unique (h : FcJ D C E word) (h' : FcJ D' C E word) (hp : D.1 = D'.1)
    (hk : 0 < k) (hle : k ≤ E.1 + 1) {w : P73.BaseRing k C.1} (hw : Reads word w) : D = D' := by
  obtain ⟨T, hT⟩ := h.pos
  obtain ⟨T', hT'⟩ := h'.pos
  obtain ⟨p, D⟩ := D
  obtain ⟨p', D'⟩ := D'
  obtain rfl : p = p' := hp
  rw [hT] at h ⊢
  rw [hT'] at h' ⊢
  rw [enc_unique T T' ((fcJ_iff T C.2 E.2 hk hle w word hw.1 hw.2).mp h)
    ((fcJ_iff T' C.2 E.2 hk hle w word hw.1 hw.2).mp h')]

theorem FcJ.pieces_unique (h : FcJ D C E word) (h' : FcJ D C' E' word')
    (hk : 0 < k) (hle : k ≤ E.1 + 1) {w : P73.BaseRing k C.1} (hw : Reads word w)
    (hk' : 0 < k') (hle' : k' ≤ E'.1 + 1) {w' : P73.BaseRing k' C'.1} (hw' : Reads word' w') :
    word = word' ∧ C = C' ∧ E = E' := by
  obtain ⟨T, hT⟩ := h.pos
  rw [hT] at h h'
  obtain ⟨e⟩ := (fcJ_iff T C.2 E.2 hk hle w word hw.1 hw.2).mp h
  obtain ⟨f⟩ := (fcJ_iff T C'.2 E'.2 hk' hle' w' word' hw'.1 hw'.2).mp h'
  have hi := (P73.encIso e).symm.trans (P73.encIso f)
  have hr : (e.e.symm.trans f.e) (.inl (P73.faceRoot E.2 C.2)) = .inl (P73.faceRoot E'.2 C'.2) := by
    simp [← e.root, f.root]
  obtain ⟨h1, h2, h3⟩ := P73.faceRing_iso_parameters E.2 C.2 k hk hle w E'.2 C'.2 k' hk' hle' w' _ hi hr
  obtain ⟨c, C⟩ := C
  obtain ⟨c', C'⟩ := C'
  obtain ⟨q, E⟩ := E
  obtain ⟨q', E'⟩ := E'
  dsimp only at h2 h3
  subst h1 h2 h3
  obtain ⟨h4, h5, h6⟩ := P73.faceRing_iso_unique E C k hk hle E' C' w w' _ hi hr
  subst h4 h5 h6
  exact ⟨hw.eq hw', rfl, rfl⟩

theorem fcJ_exists (C E : S08.Filling) (hk : 0 < k) (hle : k ≤ E.1 + 1) (w : P73.BaseRing k C.1) (hw : Reads word w) :
    ∃ D : S08.Filling, D.1 = E.1 + 2 - k ∧ FcJ D C E word :=
  ⟨⟨_, .inr (P73.faceRingDisk E.2 C.2 k hk hle w.val)⟩, rfl,
    (fcJ_iff _ C.2 E.2 hk hle w word hw.1 hw.2).mpr (P73.faceRingDisk_enc E.2 C.2 k hk hle w.val)⟩

theorem FcJ.weight (h : FcJ D C E word) (hk : 0 < k) (hle : k ≤ E.1 + 1) {w : P73.BaseRing k C.1} (hw : Reads word w) :
    fWeight D = 2 * ENNReal.ofReal X ^ (k + C.1) * (fWeight C * fWeight E) := by
  obtain ⟨T, hT⟩ := h.pos
  rw [hT] at h ⊢
  obtain ⟨e⟩ := (fcJ_iff T C.2 E.2 hk hle w word hw.1 hw.2).mp h
  have hv : diskVolume (.inr T : Disk D.1) = diskVolume E.2 + diskVolume C.2 + k + C.1 := by
    have hf := P73.cycleCount_equiv (nu T) _ e.e e.face
    rw [P73.cycleCount_rotation] at hf
    change Fintype.card (Face (representative T.2.val).1.val) = _ at hf
    change Fintype.card (Face (representative T.2.val).1.val) - 1 = _
    rw [hf]; exact P73.faceRing_volume E.2 C.2 k hk hle w.val
  have hl : diskLoops (.inr T : Disk D.1) = diskLoops E.2 + diskLoops C.2 + 1 :=
    (P73.enc_loopCount e).trans (P73.faceRing_loops E.2 C.2 k hk hle w.val)
  simp only [fWeight, diskWeight, hv, hl, pow_add]
  ring

theorem not_both (h : BrJ D C E) (h' : FcJ D C' E' word) (hk : 0 < k) (hle : k ≤ E'.1 + 1)
    {w : P73.BaseRing k C'.1} (hw : Reads word w) : False := by
  obtain ⟨T, hT⟩ := h.pos
  rw [hT] at h h'
  obtain ⟨e⟩ := (brJ_iff T C.2 E.2).mp h
  obtain ⟨f⟩ := (fcJ_iff T C'.2 E'.2 hk hle w word hw.1 hw.2).mp h'
  have h1 : P73.IsBridgeDisk T := by
    apply (P73.enc_face_iff e _ _).mpr
    rw [e.flip, e.root, P73.bridgeJoinFlip_right_new, P73.bridgeJoinFace_joined, Perm.sameCycle_comm,
      P73.joinedPerm_root_left]
  have h2 := (P73.enc_face_iff f _ _).mp h1
  rw [f.flip, f.root] at h2
  exact P73.faceRing_not_bridge E'.2 C'.2 k hk hle w h2.symm

end

end CriticalFK.P480
