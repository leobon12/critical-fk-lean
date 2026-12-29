import CriticalFK.P70InterfaceCycle
import CriticalFK.P70SegmentFibers

noncomputable section
open scoped Classical
open Set Topology
namespace CriticalFK.P70
open ST1 S03

def orientedParameter {n : ℕ+} (t : ST1.Flag n) (s : unitInterval) : unitInterval :=
  if t.2 then s else unitInterval.symm s

theorem orientedParameter_involutive {n : ℕ+} (t : ST1.Flag n) :
    Function.Involutive (orientedParameter t) := by
  intro s
  cases ht : t.2 <;> simp [orientedParameter, ht]

def orientedSegment {n : ℕ+} (M : Decorated n) (t : ST1.Flag n) (s : unitInterval) : FlagSphere M.1.val :=
  flagInclusion M.1.val t (segmentPoint M.2 t (orientedParameter t s))

theorem orientedSegment_end {n : ℕ+} (M : Decorated n) (t : ST1.Flag n) :
    orientedSegment M t 1 = orientedSegment M (interfaceNext M t) 0 := by
  cases ht : t.2
  · have hu := across_bit M.1.val 1 t
    rw [ht] at hu
    simpa only [interfaceNext, ht, orientedSegment, orientedParameter, Bool.false_eq_true,
      eq_self, ite_true, ite_false, hu, Bool.not_false, unitInterval.symm_one] using segment_zero_glued M t
  · have hu := seam_bit M t
    rw [ht] at hu
    simpa only [interfaceNext, ht, orientedSegment, orientedParameter, Bool.false_eq_true,
      eq_self, ite_true, ite_false, hu, Bool.not_true, unitInterval.symm_zero] using segment_one_glued M t

theorem orientedSegment_fibers {n : ℕ+} (M : Decorated n) (t u : ST1.Flag n) (s r : unitInterval) :
    orientedSegment M t s = orientedSegment M u r ↔
      (t = u ∧ s = r) ∨ (s = 1 ∧ r = 0 ∧ interfaceNext M t = u) ∨
        (s = 0 ∧ r = 1 ∧ interfaceNext M u = t) := by
  constructor
  · intro h
    obtain ⟨hp, hf⟩ := (segment_fibers M t u (orientedParameter t s) (orientedParameter u r)).mp h
    rcases hf with ht | ⟨hs, ht⟩ | ⟨hs, ht⟩
    · subst u
      exact Or.inl ⟨rfl, (orientedParameter_involutive t).injective hp⟩
    · have hr := hp.symm.trans hs
      have hu := congrArg Prod.snd ht
      rw [across_bit] at hu
      cases hb : t.2
      · have hub : u.2 = true := by simpa only [hb, Bool.not_false] using hu.symm
        have hss : s = 1 := by simpa [orientedParameter, hb] using hs
        have hrr : r = 0 := by simpa [orientedParameter, hub] using hr
        exact Or.inr (Or.inl ⟨hss, hrr, by simpa [interfaceNext, hb] using ht⟩)
      · have hub : u.2 = false := by simpa only [hb, Bool.not_true] using hu.symm
        have hss : s = 0 := by simpa [orientedParameter, hb] using hs
        have hrr : r = 1 := by simpa [orientedParameter, hub] using hr
        refine Or.inr (Or.inr ⟨hss, hrr, ?_⟩)
        simp only [interfaceNext, hub, Bool.false_eq_true, ite_false]
        rw [← ht, across_involutive]
    · have hr := hp.symm.trans hs
      have hu := congrArg Prod.snd ht
      rw [seam_bit] at hu
      cases hb : t.2
      · have hub : u.2 = true := by simpa only [hb, Bool.not_false] using hu.symm
        have hss : s = 0 := by simpa [orientedParameter, hb] using hs
        have hrr : r = 1 := by simpa [orientedParameter, hub] using hr
        refine Or.inr (Or.inr ⟨hss, hrr, ?_⟩)
        simp only [interfaceNext, hub, ite_true]
        rw [← ht, seam_involutive]
      · have hub : u.2 = false := by simpa only [hb, Bool.not_true] using hu.symm
        have hss : s = 1 := by simpa [orientedParameter, hb] using hs
        have hrr : r = 0 := by simpa [orientedParameter, hub] using hr
        exact Or.inr (Or.inl ⟨hss, hrr, by simpa [interfaceNext, hb] using ht⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h⟩)
    · rfl
    · exact orientedSegment_end M t
    · rw [← h]
      exact (orientedSegment_end M u).symm

#print axioms orientedSegment_fibers
end CriticalFK.P70
