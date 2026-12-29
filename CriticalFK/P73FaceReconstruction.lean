import CriticalFK.P73RootRingHalves
import CriticalFK.P73BridgeRelation

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv P84

variable {n : ℕ+} {p k l : ℕ} {T : Decorated n} (h : IsDisk p T)
  {c : Dart n → Bool} (hc : IsColoring T c)
  (hb : ∀ a ∈ faceDarts T.1 (faceOf T.1 (root n)), c a = true)
  (L : TriangleLoop T) (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L)
  (H : RootRing T L c k l) (hk : 0 < k) (hlc : l = loopBaseCount h c L false)

theorem RootRing.red_period (hl : 0 < l) :
    Function.minimalPeriod H.G.p (H.G.p⁻¹ (H.G.r ⟨0,lt_of_lt_of_le hk (Nat.le_add_right k l)⟩)) = l := by
  have hred : H.G.HasRed := by
    obtain ⟨i,hi⟩ := (word_red H.word.val).mpr hl
    exact ⟨i,H.w ▸ hi⟩
  obtain ⟨j,hj,he⟩ := ring_red_root H.G ⟨0,by omega⟩ hred
  rw [he, ring_base_period, hj, H.w, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact word_false H.word.val

include h hc hb hL hlc in
theorem RootRing.ring_encoding :
    ∃ q : ℕ, ∃ (D : Disk q) (E : Disk l) (hle : k ≤ q+1),
      Nonempty (P72.Enc T (faceRing D E k hk hle H.word.val).flipP
        (faceRing D E k hk hle H.word.val).nextP
        (faceRingCrossed D E k hk hle H.word) (.inl (faceRoot D E))) := by
  obtain ⟨q,D,E,hle,f,hf,hr,hblue,hred⟩ := H.outer_encoding h hc hb L hL hk hlc
  let G := faceRing D E k hk hle H.word.val
  have hbase : ∀ i, f (G.base i) = H.G.base i := by
    intro i
    cases hi : H.word.val.val i
    · obtain ⟨d,hd,he⟩ := faceRing_red_at D E k hk hle H.word.val i hi
      have hl : 0 < l := (word_red H.word.val).mp ⟨i,hi⟩
      obtain ⟨d',hd',he'⟩ := hred hl ((l-rk H.word.val.val i.val false)%l)
      have hdd : d = d' := Option.some.inj (hd.symm.trans hd')
      change f ((faceRing D E k hk hle H.word.val).base i) = _
      rw [he,hdd,he']
      symm
      apply red_base H.s H.w (by omega) _ (H.G.p.apply_symm_apply _).symm _ i hi
      have ht := Function.iterate_minimalPeriod (f := H.G.p) (x := H.G.p⁻¹ (H.G.r ⟨0,by omega⟩))
      rwa [H.red_period L hk hl] at ht
    · change f ((faceRing D E k hk hle H.word.val).base i) = _
      rw [faceRing_blue D E k hk hle H.word.val i hi,hblue]
      have hbi : H.G.b i = H.G.base i := (H.G.b_true i (H.w ▸ hi)).1
      have hb0 : H.G.b ⟨0,by omega⟩ = H.G.base ⟨0,by omega⟩ :=
        (H.G.b_true _ (by rw [H.w]; exact H.word.property _ rfl)).1
      rw [← hbi, b_iter H.s H.w (by omega) i, hb0]
  let e := (sumCongr f (Equiv.refl (Fin (k+l) × Bool))).trans H.e
  have hiso : Iso G.gFlip G.gNext (faceRingCrossed D E k hk hle H.word)
      (edgeFlip n) (faceRotation T.1.val) (dcr T) e :=
    (ring_map H.G G f hf.flip hf.face hbase H.w.symm H.s.symm
      _ _ hf.cross (fun _ => Iff.rfl)).trans H.iso
  have heroot : e (.inl (faceRoot D E)) = root n := (H.out _).trans hr
  exact ⟨q,D,E,hle,⟨⟨e.symm,hiso.symm.flip,hiso.symm.face,hiso.symm.cross,
    e.symm_apply_eq.mpr heroot.symm⟩⟩⟩

include h in
theorem face_reconstruction
    (hn : faceOf T.1 (edgeFlip n (root n)) ≠ faceOf T.1 (root n)) :
    ∃ k l q : ℕ, ∃ (D : Disk q) (E : Disk l) (hk : 0 < k) (hle : k ≤ q+1)
      (w : BaseRing k l), p = q+2-k ∧
      Nonempty (P72.Enc T (faceRing D E k hk hle w.val).flipP
        (faceRing D E k hk hle w.val).nextP
        (faceRingCrossed D E k hk hle w) (.inl (faceRoot D E))) := by
  obtain ⟨c,hc,hb⟩ := h.2.2.2.2
  let L := rootTriangleLoop h hc hn
  have hL := rootTriangleLoop_face h hc hn
  let H := rootRing h hc (hb _ (by simp [faceDarts])) hn
  have hk := loopBaseCount_blue_pos h hc (hb _ (by simp [faceDarts])) L hL
  obtain ⟨q,D,E,hle,⟨e⟩⟩ := H.ring_encoding h hc hb L hL hk rfl
  refine ⟨_,_,q,D,E,hk,hle,H.word,?_,⟨e⟩⟩
  have hp := (isDisk_abstract e h).2.1
  rw [cycleSize_eq_period, faceRing_period] at hp
  exact hp.symm

#print axioms face_reconstruction
end CriticalFK.P73
