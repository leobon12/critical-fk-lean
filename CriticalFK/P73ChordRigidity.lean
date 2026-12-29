import CriticalFK.P73FaceRingStatistics

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03 P84 P84.RingData

variable {s s' : ℕ} (D : Disk s) (D' : Disk s') (k k' : ℕ)

theorem chord_iso_cap (e : ChordDart D ≃ ChordDart D')
    (h : Iso (chordFlip D) (chordFace D k) (chordCrossed D)
      (chordFlip D') (chordFace D' k') (chordCrossed D') e)
    (hr : e (.inl (.inr ())) = .inl (.inr ())) :
    Nonempty (CapEncoding D (capRotation D') (capFlip D') (capCrossed D') (.inr ())) := by
  have hn : e (.inr ()) = .inr () := by
    have h' := h.flip (.inl (.inr ()))
    rwa [chordFlip_root, hr, chordFlip_root] at h'
  have hv : Function.Semiconj e (chordRotation D k) (chordRotation D' k') := by
    intro x
    have hh := rot_conj (a := chordFlip D) (p := chordFace D k)
      (a' := chordFlip D') (p' := chordFace D' k') e h.flip h.face x
    have hrot {j : ℕ} (A : Disk j) (v : ℕ) : rot (chordFlip A) (chordFace A v) = chordRotation A v := by
      ext z
      change chordFlip A ((chordFlip A).symm (chordRotation A v z)) = _
      exact apply_symm_apply _ _
    rwa [hrot, hrot] at hh
  let f := removePoint e hn
  have hf : ∀ x, e (.inl x) = .inl (f x) := removePoint_apply e hn
  have hfr : f (.inr ()) = .inr () := Sum.inl.inj ((hf _).symm.trans hr)
  refine ⟨⟨f, pointInsert_iso_rotation _ _ _ _ e hn hv, ?_, ?_, hfr⟩⟩
  · rintro (x | ⟨⟩)
    · have hh := h.flip (.inl (.inl x))
      rw [chordFlip_old, hf, hf] at hh
      have hn' : f (.inl x) ≠ .inr () := by rw [← hfr]; exact f.injective.ne Sum.inl_ne_inr
      rcases he : f (.inl x) with y | u
      · rw [he, chordFlip_old] at hh
        exact Sum.inl.inj hh
      · exact (hn' (he.trans (congrArg Sum.inr (Subsingleton.elim _ _)))).elim
    · rw [capFlip_new, hfr, capFlip_new]
  · intro x
    have hh := h.cross (.inl x)
    rw [hf] at hh
    exact hh

theorem chord_iso_parameters (hk : 0 < k) (hle : k ≤ s+1) (hk' : 0 < k') (hle' : k' ≤ s'+1)
    (e : ChordDart D ≃ ChordDart D')
    (h : Iso (chordFlip D) (chordFace D k) (chordCrossed D)
      (chordFlip D') (chordFace D' k') (chordCrossed D') e)
    (hr : e (.inl (.inr ())) = .inl (.inr ())) :
    k = k' ∧ (⟨s, D⟩ : Σ j, Disk j) = ⟨s', D'⟩ := by
  have hn : e (.inr ()) = .inr () := by
    have h' := h.flip (.inl (.inr ()))
    rwa [chordFlip_root, hr, chordFlip_root] at h'
  have hp := period_iso e h.face (.inr ())
  rw [hn, (chordFace_periods D k hk hle).2, (chordFace_periods D' k' hk' hle').2] at hp
  obtain ⟨c⟩ := chord_iso_cap D D' k k' e h hr
  have hs := capEncoding_perimeter c
  subst s'
  exact ⟨hp.symm, congrArg (Sigma.mk s) (capEncoding_eq c)⟩

#print axioms chord_iso_parameters
end CriticalFK.P73
