import CriticalFK.P495Cut
import CriticalFK.P84Repair
import CriticalFK.P84Fiber
import CriticalFK.P70

/-! P495: changing the start of a ring cut changes its filling areas by at most the ring mass. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open ST1 S03 S09 S48

theorem CutDarts.cutAt {x : FiniteMarked} {t : Flag x.1.1} {c : P191.CutCode} {e}
    (h : CutDarts x t c e) : P84.CutAt x.1.2.1 t c.2.1 c.2.2.1 c.2.2.2 :=
  ⟨e, ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2⟩

theorem CutDarts.ringCut {x : FiniteMarked} {t : Flag x.1.1} {c : P191.CutCode} {e}
    (h : CutDarts x t c e) :
    IsRingCut ⟨x.1.2.1, x.2.1, t, h.2.2.2.1⟩ c.2.1 c.2.2.1 c.2.2.2 := by
  apply (P84.ringCut_iff P70.U3_tutte_of _ _ _ _).2
  exact ⟨congrArg Prod.fst h.2.2.1, congrArg Prod.snd h.2.2.1, (CutDarts.cutAt h)⟩

theorem CutDarts.volume {x : FiniteMarked} {t : Flag x.1.1} {c : P191.CutCode} {e}
    (h : CutDarts x t c e) :
    diskVolume c.2.2.1 + diskVolume c.2.2.2 + (c.1.1 + c.1.2) = 2 * (x.1.1 : ℕ) :=
  (P84.cut_counts P70.U3_tutte_of (CutDarts.cutAt h)).1

theorem markedLoopRoot_bit (x : FiniteMarked) : (markedLoopRoot x).start.2 = false := by
  change (if x.2.1.out.2 = false then x.2.1.out else seam (representative x.1.2.1) x.2.1.out).2 = false
  split_ifs with h
  · exact h
  · rw [P70.seam_bit]; simpa using h

theorem markedFillingArea_spec (x : FiniteMarked) :
    ∃ (w : RingWord (bluePerimeter (representative x.1.2.1) x.2.1)
        (redPerimeter (representative x.1.2.1) x.2.1))
      (D : Disk (bluePerimeter (representative x.1.2.1) x.2.1))
      (E : Disk (redPerimeter (representative x.1.2.1) x.2.1)),
      IsRingCut (markedLoopRoot x) w D E ∧
      markedFillingArea x false = diskVolume D / (2 * x.1.1) ∧
      markedFillingArea x true = diskVolume E / (2 * x.1.1) := by
  have h : ∃ q : RingWord (bluePerimeter (representative x.1.2.1) x.2.1)
      (redPerimeter (representative x.1.2.1) x.2.1) ×
      (Disk (bluePerimeter (representative x.1.2.1) x.2.1) ×
       Disk (redPerimeter (representative x.1.2.1) x.2.1)),
      IsRingCut (markedLoopRoot x) q.1 q.2.1 q.2.2 :=
    (P84.ring_cut_unique P70.U3_tutte_of _ (markedLoopRoot x) (markedLoopRoot_bit x)).exists
  have he : selectedCut (markedLoopRoot x) _ _ = some h.choose := by
    simp only [selectedCut, dite_eq_left h]
  exact ⟨_, _, _, h.choose_spec, by simp [markedFillingArea, he], by simp [markedFillingArea, he]⟩

/-- Both normalized filling volumes are independent of the starting flag up to the central ring. -/
theorem cut_fillingArea {x : FiniteMarked} {c : P191.CutCode} (h : FiniteCut x c) (side : Bool) :
    |markedFillingArea x side - (diskVolume (codeDisk c side).2 : ℝ) / (2 * x.1.1)| ≤
      (c.1.1 + c.1.2 : ℕ) / (2 * (x.1.1 : ℝ)) := by
  obtain ⟨t, e, ht⟩ := h
  obtain ⟨w, D, E, hq, hD, hE⟩ := markedFillingArea_spec x
  have hb := P84.cut_area P70.U3_tutte_of _ _ _ _ ht.1 (CutDarts.ringCut ht)
  have hb' := P84.cut_area P70.U3_tutte_of _ w D E (markedLoopRoot_bit x) hq
  have hv := CutDarts.volume ht
  have hv' := (P84.cut_counts P70.U3_tutte_of
    ((P84.ringCut_iff P70.U3_tutte_of _ w D E).1 hq).2.2).1
  have hkl := ht.2.2.1
  have hk := congrArg Prod.fst hkl
  have hl := congrArg Prod.snd hkl
  dsimp only at hk hl hb hb'
  have hsum := congrArg (fun p : ℕ × ℕ => p.1 + p.2) hkl
  dsimp only at hsum
  rw [← hsum] at hb' hv'
  change 0 ≤ blueArea (representative x.1.2.1) x.2.1 - _ ∧
    blueArea (representative x.1.2.1) x.2.1 - _ ≤ _ at hb'
  have hdif : (diskVolume D : ℝ) - diskVolume c.2.2.1 =
      diskVolume c.2.2.2 - diskVolume E := by
    have hsum : diskVolume D + diskVolume E = diskVolume c.2.2.1 + diskVolume c.2.2.2 := by omega
    exact_mod_cast (show (diskVolume D : ℤ) - diskVolume c.2.2.1 =
      diskVolume c.2.2.2 - diskVolume E by omega)
  have hblue : |(diskVolume D : ℝ) / (2 * x.1.1) - diskVolume c.2.2.1 / (2 * x.1.1)| ≤
      (c.1.1 + c.1.2 : ℕ) / (2 * (x.1.1 : ℝ)) := abs_le.2 ⟨by linarith [hb.1, hb'.2], by linarith [hb.2, hb'.1]⟩
  cases side
  · rw [hD]
    exact hblue
  · rw [hE]
    change |(diskVolume E : ℝ) / (2 * x.1.1) - diskVolume c.2.2.2 / (2 * x.1.1)| ≤ _
    rw [← sub_div, ← neg_sub, neg_div, abs_neg, ← hdif, sub_div]
    exact hblue

#print axioms cut_fillingArea
end CriticalFK.P495
