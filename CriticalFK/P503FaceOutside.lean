import CriticalFK.P503FaceLabels

noncomputable section
open scoped Classical
namespace CriticalFK.P503
open Equiv S03 ST1 P73

variable {l q k : ℕ} (D : Disk l) (E : Disk q)
  (hk : 0 < k) (hle : k ≤ q+1) (w : RingWord k l)

theorem outside_not_blue (x : ChordDart E)
    (hx : ∀ i, (faceRing E D k hk hle w).base i ≠ .inl x) :
    ¬ (chordFace E k).SameCycle (.inr ()) x := by
  intro h
  obtain ⟨i,hi⟩ := (P84.word_blue w).mpr hk
  have hb := faceRing_blue E D k hk hle w i hi
  have ht := (permGraph_reachable_iff _ _ _).mp
    (permGraph_iterate (chordFace E k) (.inr ()) (P84.rk w.val i.val true))
  have hc : (faceRing E D k hk hle w).p.SameCycle
      ((faceRing E D k hk hle w).base i) (.inl x) := by
    rw [hb]
    exact (P182.sum_same_ll _ _ _ _).mpr (ht.symm.trans h)
  obtain ⟨j,hj⟩ := ring_base_cycle (faceRing E D k hk hle w) i _ hc
  exact hx j hj

theorem chord_outside (a : DiskDart E)
    (hx : ∀ i, (faceRing E D k hk hle w).base i ≠ .inl (.inl (.inl a))) :
    chordFace E k (.inl (.inl a)) = .inl (capFace E (.inl a)) := by
  have hn := outside_not_blue D E hk hle w _ hx
  have hs := split_old (capFace E) (.inr ()) (.inl a) k Sum.inl_ne_inr
  rw [← chordFace_eq E k] at hs
  by_cases h : capFace E (.inl a) = (capFace E)^[k] (.inr ())
  · rw [if_pos h] at hs
    exact (hn (by
      have hh : (chordFace E k).SameCycle (.inl (.inl a))
          (chordFace E k (.inl (.inl a))) := Perm.SameCycle.apply_right .rfl
      rw [hs] at hh
      exact hh.symm)).elim
  · rwa [if_neg h] at hs

def faceFallback (D : Disk l) (E : Disk q) (k m : ℕ) :
    I01.BridgeDart D E → I01.FaceDart D E m
  | .inr false =>
    (if k-1 < q then (boundaryDart E (k-1)).map
      (Sum.inl ∘ Sum.inl ∘ Sum.inr) else none).getD (.inl (.inr false))
  | .inr true => .inl (.inr true)
  | .inl (.inl a) => .inl (.inl (.inl (diskNext D a)))
  | .inl (.inr a) => if boundaryDart E (q-1) = some a then .inl (.inr false)
    else .inl (.inl (.inr (diskNext E a)))

theorem outerLabels_outside (m : ℕ) (a : FaceOuter E D)
    (hx : ∀ i, (faceRing E D k hk hle w).base i ≠ a) :
    Sum.inl (outerLabels D E (faceOuterPerm E D k a)) =
      faceFallback D E k m (outerLabels D E a) := by
  rcases a with ((a | ⟨⟩) | ⟨⟩) | a
  · change Sum.inl (outerLabels D E (.inl (chordFace E k (.inl (.inl a))))) = _
    rw [chord_outside D E hk hle w a hx,capFace_old]
    change Sum.inl (outerLabels D E (.inl (.inl (if _ then _ else _)))) =
      if _ then _ else _
    split_ifs <;> rfl
  · change Sum.inl (outerLabels D E (.inl (chordFace E k (.inl (.inr ()))))) = _
    rw [chordFace_eq,split_root]
    change Sum.inl (outerLabels D E (.inl (.inl ((capFace E)^[k] (.inr ()))))) =
      (if k-1 < q then _ else none).getD _
    by_cases h : k-1 < q
    · rw [if_pos h]
      have hn : k-1+1 = k := by omega
      have ht := capFace_iter E (k-1) h
      rw [hn] at ht
      cases hd : boundaryDart E (k-1) with
      | none => rw [hd] at ht; cases ht
      | some d => rw [hd] at ht; rw [Option.some.inj ht]; rfl
    · rw [if_neg h]
      have he : k = q+1 := by omega
      rw [he,capFace_full]
      rfl
  · exact (outside_not_blue D E hk hle w _ hx Perm.SameCycle.rfl).elim
  · change (Sum.inl (.inl (.inl (P84.dP D a))) : I01.FaceDart D E m) =
      .inl (.inl (.inl (diskNext D a)))
    rw [P84.dP_apply]

end CriticalFK.P503
