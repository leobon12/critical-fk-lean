import CriticalFK.P73RingTraversal

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03 P84 P84.RingData

variable {s l : ℕ} (D : Disk s) (E : Disk l) (k : ℕ) (hk : 0 < k) (hle : k ≤ s+1)
  (w : BaseRing k l)

def faceRingCrossed : (faceRing D E k hk hle w.val).Y → Prop :=
  Sum.elim (faceOuterCrossed D E) (fun _ => True)

theorem faceRing_root_link (i : Fin (k+l)) (hi : i.val = 0) :
    (faceRing D E k hk hle w.val).gNext
      ((faceRing D E k hk hle w.val).gFlip (.inl (faceRoot D E))) = .inr (i,true) := by
  let G := faceRing D E k hk hle w.val
  have hf : G.gFlip (.inl (faceRoot D E)) = .inl (.inl (.inr ())) := by
    change Sum.inl (Sum.inl (chordFlip D (.inl (.inr ())))) = _
    rw [chordFlip_root]
  change G.gNext (G.gFlip _) = _
  rw [hf, ← faceRing_first D E k hk hle w i hi, G.gNext_base]
  exact congrArg (fun b => Sum.inr (i,b)) (w.property i hi)

theorem faceRing_not_bridge : ¬ (faceRing D E k hk hle w.val).nextP.SameCycle
    (.inl (faceRoot D E)) ((faceRing D E k hk hle w.val).flipP (.inl (faceRoot D E))) := by
  let G := faceRing D E k hk hle w.val
  intro h
  have ht := h.apply_right
  have hi : 0 < k+l := by omega
  change G.nextP.SameCycle (.inl (faceRoot D E))
    (G.gNext (G.gFlip (.inl (faceRoot D E)))) at ht
  rw [faceRing_root_link D E k hk hle w ⟨0,hi⟩ rfl] at ht
  obtain ⟨z, hz, -⟩ := (ring_outer_cycle G _ (faceRoot_not_base D E k hk hle w.val) _).mp ht
  exact Sum.inr_ne_inl hz

variable {s' l' : ℕ} (D' : Disk s') (E' : Disk l') (k' : ℕ)
  (hk' : 0 < k') (hle' : k' ≤ s'+1) (w' : BaseRing k' l')

theorem faceRing_iso_link
    (e : (faceRing D E k hk hle w.val).Y ≃ (faceRing D' E' k' hk' hle' w'.val).Y)
    (h : Iso (faceRing D E k hk hle w.val).gFlip (faceRing D E k hk hle w.val).gNext
      (faceRingCrossed D E k hk hle w) (faceRing D' E' k' hk' hle' w'.val).gFlip
      (faceRing D' E' k' hk' hle' w'.val).gNext (faceRingCrossed D' E' k' hk' hle' w') e)
    (hr : e (.inl (faceRoot D E)) = .inl (faceRoot D' E'))
    (i : Fin (k+l)) (i' : Fin (k'+l')) (hi : i.val = 0) (hi' : i'.val = 0) :
    e (.inr (i,true)) = .inr (i',true) := by
  rw [← faceRing_root_link D E k hk hle w i hi, h.face, h.flip, hr,
    faceRing_root_link D' E' k' hk' hle' w' i' hi']

theorem faceRing_iso_parameters
    (e : (faceRing D E k hk hle w.val).Y ≃ (faceRing D' E' k' hk' hle' w'.val).Y)
    (h : Iso (faceRing D E k hk hle w.val).gFlip (faceRing D E k hk hle w.val).gNext
      (faceRingCrossed D E k hk hle w) (faceRing D' E' k' hk' hle' w'.val).gFlip
      (faceRing D' E' k' hk' hle' w'.val).gNext (faceRingCrossed D' E' k' hk' hle' w') e)
    (hr : e (.inl (faceRoot D E)) = .inl (faceRoot D' E')) :
    k = k' ∧ l = l' ∧ s = s' := by
  let G := faceRing D E k hk hle w.val
  let G' := faceRing D' E' k' hk' hle' w'.val
  let i : Fin (k+l) := ⟨0, by omega⟩
  let i' : Fin (k'+l') := ⟨0, by omega⟩
  have hi := faceRing_iso_link D E k hk hle w D' E' k' hk' hle' w' e h hr i i' rfl rfl
  obtain ⟨hn, hc⟩ := ring_iso_counts G G' rfl rfl _ _
    (fun _ _ => trivial) (faceRing_base_uncrossed D E k hk hle w.val)
    (fun _ _ => trivial) (faceRing_base_uncrossed D' E' k' hk' hle' w'.val)
    e h i i' hi rfl rfl
  have hk0 : k = k' := w.val.property.symm.trans (hc.trans w'.val.property)
  have hp := period_iso (p := G.nextP) (p' := G'.nextP) e h.face (.inl (faceRoot D E))
  rw [hr, faceRing_period, faceRing_period] at hp
  exact ⟨hk0, by omega, by omega⟩

#print axioms faceRing_not_bridge
#print axioms faceRing_iso_parameters
end CriticalFK.P73
