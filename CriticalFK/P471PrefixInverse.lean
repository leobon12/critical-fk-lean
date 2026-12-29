import CriticalFK.P471PrefixClock
import Mathlib.Topology.Order.Monotone

/-! The right inverse of the quantum clock is determined by a common prefix. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05

theorem inf_truncate {A : Set ℝ≥0} {S : ℝ≥0} (hS : S ∈ A) :
    sInf A = sInf (A ∩ Iic S) := by
  apply le_antisymm
  · exact le_csInf (show (A ∩ Iic S).Nonempty from
        ⟨S, hS, show S ≤ S from le_rfl⟩)
      fun r hr => csInf_le (OrderBot.bddBelow A) hr.1
  · apply le_csInf ⟨S, hS⟩
    intro r hr
    rcases le_total r S with h | h
    · exact csInf_le (OrderBot.bddBelow _) ⟨hr, h⟩
    · exact (csInf_le (OrderBot.bddBelow (A ∩ Iic S))
        (show S ∈ A ∩ Iic S from ⟨hS, show S ≤ S from le_rfl⟩)).trans h

variable {d d' : MarkedD} {g g' : Geometry} {S : ℝ≥0}

theorem CommonPrefix.complete (H : CommonPrefix d d' g g' S)
    (hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r))
    {t : ℝ≥0} (ht : (t : ℝ) < quantumClock 2 d g S) :
    H.time (completeAt 2 d g t) = completeAt 2 d' g' t := by
  let A := {r : ℝ≥0 | (t : ℝ) < quantumClock 2 d g r}
  let B := {r : ℝ≥0 | (t : ℝ) < quantumClock 2 d' g' r}
  have hS : S ∈ A := ht
  have hS' : H.time S ∈ B := by
    change (t : ℝ) < quantumClock 2 d' g' (H.time S)
    rw [← hclock S le_rfl]; exact ht
  have ha : (A ∩ Iic S).Nonempty := ⟨S, hS, show S ≤ S from le_rfl⟩
  have hsub : A ∩ Iic S ⊆ Icc 0 S := fun _ hr => ⟨zero_le, hr.2⟩
  have hinf : sInf (A ∩ Iic S) ∈ Icc 0 S :=
    ⟨zero_le, csInf_le (OrderBot.bddBelow (A ∩ Iic S))
      ⟨hS, show S ≤ S from le_rfl⟩⟩
  have he : H.time '' (A ∩ Iic S) = B ∩ Iic (H.time S) := by
    obtain ⟨K, -, hr⟩ := H.inverse
    ext u
    constructor
    · rintro ⟨r, ⟨har, hrs⟩, rfl⟩
      refine ⟨?_, H.le_time hrs⟩
      change (t : ℝ) < quantumClock 2 d' g' (H.time r)
      rw [← hclock r hrs]
      exact har
    · rintro ⟨hbu, hus⟩
      refine ⟨K.time u, ⟨?_, (hr u hus).1⟩, (hr u hus).2⟩
      change (t : ℝ) < quantumClock 2 d g (K.time u)
      rw [hclock _ (hr u hus).1, (hr u hus).2]
      exact hbu
  change H.time (sInf A) = sInf B
  rw [inf_truncate hS, inf_truncate hS']
  rw [← he]
  exact MonotoneOn.map_csInf_of_continuousWithinAt
    ((H.cont _ hinf).mono hsub) (H.mono.monotoneOn.mono hsub) ha

/-- Corresponding completed states have exactly the same unmarked surface. -/
theorem CommonPrefix.completed_disk (H : CommonPrefix d d' g g' S)
    (hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r))
    (hf : d'.1.1 = d.1.1) {t : ℝ≥0} (ht : (t : ℝ) < quantumClock 2 d g S) :
    (stateAt 2 d g (completeAt 2 d g t)).disk.1 =
      (stateAt 2 d' g' (completeAt 2 d' g' t)).disk.1 := by
  rw [← H.complete hclock ht]
  have hs : completeAt 2 d g t ≤ S := csInf_le (OrderBot.bddBelow _) ht
  simp only [stateAt, H.domains _ hs, hf]

theorem CommonPrefix.completed_total (H : CommonPrefix d d' g g' S)
    (hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r))
    (hf : d'.1.1 = d.1.1) {t : ℝ≥0} (ht : (t : ℝ) < quantumClock 2 d g S) :
    (splitAt 2 d g (completeAt 2 d g t)).1 +
        (splitAt 2 d g (completeAt 2 d g t)).2 =
      (splitAt 2 d' g' (completeAt 2 d' g' t)).1 +
        (splitAt 2 d' g' (completeAt 2 d' g' t)).2 := by
  simp only [splitAt, add_sub_cancel]
  exact congrArg (fun D : S04.DiskState => (D.2.2 univ).toReal)
    (H.completed_disk hclock hf ht)

#print axioms CommonPrefix.complete
#print axioms CommonPrefix.completed_total
end CriticalFK.P471
