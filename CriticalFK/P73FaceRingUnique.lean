import CriticalFK.P73FaceRingParameters
import CriticalFK.P84Direct

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03 P84 P84.RingData

variable {s l : ℕ} (D : Disk s) (E : Disk l) (k : ℕ) (hk : 0 < k) (hle : k ≤ s+1)

theorem faceRing_red_at (w : RingWord k l) (i : Fin (k+l)) (hi : w.val i = false) :
    ∃ d, boundaryDart E ((l-rk w.val i.val false) % l) = some d ∧
      (faceRing D E k hk hle w).base i = .inr d := by
  have hl : 0 < l := (Nat.zero_le _).trans_lt (rk_lt w i false hi)
  have h := face_red_boundary D E k hk hle hl ((l-rk w.val i.val false) % l)
  rw [Option.map_eq_some_iff] at h
  obtain ⟨d, hd, he⟩ := h
  refine ⟨d, hd, ?_⟩
  simp only [faceRing, wordRing, hi, Bool.false_eq_true, ↓reduceIte]
  exact he.symm

variable (D' : Disk s) (E' : Disk l) (w w' : BaseRing k l)

theorem faceRing_iso_unique
    (e : (faceRing D E k hk hle w.val).Y ≃ (faceRing D' E' k hk hle w'.val).Y)
    (h : Iso (faceRing D E k hk hle w.val).gFlip (faceRing D E k hk hle w.val).gNext
      (faceRingCrossed D E k hk hle w) (faceRing D' E' k hk hle w'.val).gFlip
      (faceRing D' E' k hk hle w'.val).gNext (faceRingCrossed D' E' k hk hle w') e)
    (hr : e (.inl (faceRoot D E)) = .inl (faceRoot D' E')) :
    w = w' ∧ D = D' ∧ E = E' := by
  let G := faceRing D E k hk hle w.val
  let G' := faceRing D' E' k hk hle w'.val
  let i : Fin (k+l) := ⟨0, by omega⟩
  have hi := faceRing_iso_link D E k hk hle w D' E' k hk hle w' e h hr i i rfl rfl
  obtain ⟨hw, f, hf, hp, hx, hb⟩ := outer_iso G G' rfl _ _
    (fun _ _ => trivial) (faceRing_base_uncrossed D E k hk hle w.val)
    (fun _ _ => trivial) (faceRing_base_uncrossed D' E' k hk hle w'.val) e h i hi
  have hww : w = w' := Subtype.ext (Subtype.ext hw)
  subst w'
  have hb0 : f (.inl (.inr ())) = .inl (.inr ()) := by
    have hh := hb i
    change f ((faceRing D E k hk hle w.val).base i) =
      (faceRing D' E' k hk hle w.val).base i at hh
    simpa only [faceRing_first D E k hk hle w i rfl,
      faceRing_first D' E' k hk hle w i rfl] using hh
  have hroot : f (faceRoot D E) = faceRoot D' E' := by
    have hh := hf (.inl (.inr ()))
    rw [hb0] at hh
    change f (.inl (chordFlip D (.inr ()))) = .inl (chordFlip D' (.inr ())) at hh
    rwa [chordFlip_new, chordFlip_new] at hh
  have hbr : 0 < l → ∃ n d d', boundaryDart E n = some d ∧ boundaryDart E' n = some d' ∧
      f (.inr d) = .inr d' := by
    intro hl
    obtain ⟨j, hj⟩ := (word_red w.val).mpr hl
    obtain ⟨d, hd, he⟩ := faceRing_red_at D E k hk hle w.val j hj
    obtain ⟨d', hd', he'⟩ := faceRing_red_at D' E' k hk hle w.val j hj
    exact ⟨_, d, d', hd, hd', by rw [← he, hb, he']⟩
  have hleft : ∀ x, ∃ y, f (.inl x) = .inl y := by
    intro x
    let Q : ChordDart D → Prop := fun x => ∃ y, f (.inl x) = .inl y
    have hQ : Inv2 (chordFlip D) (chordFace D k) Q := by
      intro z
      have ha := hf (.inl z)
      have hh := hp (.inl z)
      change f (.inl (chordFlip D z)) = sumCongr (chordFlip D') (dA E') (f (.inl z)) at ha
      change f (.inl (chordFace D k z)) = sumCongr (chordFace D' k) (dP E') (f (.inl z)) at hh
      change ((∃ y, f (.inl (chordFlip D z)) = .inl y) ↔ ∃ y, f (.inl z) = .inl y) ∧
        ((∃ y, f (.inl (chordFace D k z)) = .inl y) ↔ ∃ y, f (.inl z) = .inl y)
      rw [ha, hh]
      cases f (.inl z) <;> simp
    exact (conn_of_quot _ _ (chord_planar D k hk hle).1 (.inr ()) x Q hQ).mp ⟨_, hb0⟩
  have hright : ∀ x, ∃ y, f (.inr x) = .inr y := by
    have key : ∀ (a : Perm (ChordDart D')) (b : Perm (DiskDart E')) z,
        (∃ y, sumCongr a b z = .inr y) ↔ ∃ y, z = .inr y := by
      rintro a b (z | z) <;> simp
    intro x
    refine side_left E (fun z => ∃ y, f (.inr z) = .inr y) ?_ ?_ ?_ x
    · intro x
      change (∃ y, f (G.a (.inr x)) = .inr y) ↔ _
      rw [hf]; exact key _ _ _
    · intro x
      change (∃ y, f (G.p (.inr x)) = .inr y) ↔ _
      rw [hp]; exact key _ _ _
    · intro hl
      obtain ⟨n, d, d', -, -, hd⟩ := hbr hl
      exact ⟨d, d', hd⟩
  obtain ⟨u, v, hu, hv⟩ := P182.Raw.split_sum f hleft hright
  have hiu : Iso (chordFlip D) (chordFace D k) (chordCrossed D)
      (chordFlip D') (chordFace D' k) (chordCrossed D') u := by
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
    · apply Sum.inl_injective (β := DiskDart E')
      rw [← hu, show (.inl (chordFlip D x) : FaceOuter D E) = G.a (.inl x) from rfl, hf, hu]; rfl
    · apply Sum.inl_injective (β := DiskDart E')
      rw [← hu, show (.inl (chordFace D k x) : FaceOuter D E) = G.p (.inl x) from rfl, hp, hu]; rfl
    · have hh := hx (.inl x)
      rw [hu] at hh
      exact hh
  have hur : u (.inl (.inr ())) = .inl (.inr ()) := Sum.inl.inj ((hu _).symm.trans hroot)
  obtain ⟨c⟩ := chord_iso_cap D D' k k u hiu hur
  refine ⟨rfl, capEncoding_eq c, disk_unique E E' v ⟨?_, ?_, ?_⟩ ?_⟩
  · intro x
    apply Sum.inr_injective (α := ChordDart D')
    rw [← hv, show (.inr (dA E x) : FaceOuter D E) = G.a (.inr x) from rfl, hf, hv]; rfl
  · intro x
    apply Sum.inr_injective (α := ChordDart D')
    rw [← hv, show (.inr (dP E x) : FaceOuter D E) = G.p (.inr x) from rfl, hp, hv]; rfl
  · intro x
    have hh := hx (.inr x)
    rw [hv] at hh
    exact hh
  · intro hl
    obtain ⟨n, d, d', hd, hd', he⟩ := hbr hl
    exact ⟨n, d, d', hd, hd', Sum.inr.inj ((hv _).symm.trans he)⟩

#print axioms faceRing_iso_unique
end CriticalFK.P73
