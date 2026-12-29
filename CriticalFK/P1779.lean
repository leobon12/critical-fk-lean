import CriticalFK.P1779Same
import CriticalFK.P1335Plan

/-! P1779: `P1335.Gap3`. The loop of a face step is the loop of the ring which the step exposes. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1779
open I01 S03 P84

/-- **The rings of the callers are loops.** -/
theorem Gap3_of : CriticalFK.P1335.Gap3 := by
  intro x hx
  have key : ∀ a i e side runs, (mosaicTrace x a)[i]? = some e → e.step = .face side runs →
      RingAt x a i (if h : ∃ L, RingAt x a i L then h.choose else P1335.center x) := by
    intro a i e side runs he hs
    have h := ring_exists hx he hs
    rw [dite_eq_left h]; exact h.choose_spec
  refine ⟨fun a i => if h : ∃ L, RingAt x a i L then h.choose else P1335.center x, ?_, ?_⟩
  · intro a i e side runs he hs
    have h := key a i e side runs he hs
    refine ⟨h.not_center, h.depth, ?_⟩
    obtain ⟨z, e', s, runs', S, -, he', hs', -, hL⟩ := h
    cases he.symm.trans he'
    cases hs.symm.trans hs'
    exact hL.size
  · intro a i e side runs a' i' e' side' runs' he hs he' hs' heq
    have h := key a i e side runs he hs
    have h' := key a' i' e' side' runs' he' hs'
    dsimp only at heq
    rw [← heq] at h'
    obtain ⟨t, ht⟩ : ∃ t, comp (Sp x) t = (if h : ∃ L, RingAt x a i L then h.choose else P1335.center x) := by
      obtain ⟨_, _, _, _, _, -, -, -, -, hL⟩ := id h; exact hL.ex
    obtain ⟨h1, c, h2, h3⟩ := same_of (h.mem ht) (h'.mem ht)
    exact ⟨h1, c, c, h2, h3, rfl⟩

end CriticalFK.P1779

#print axioms CriticalFK.P1779.Gap3_of
