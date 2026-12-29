import CriticalFK.I01StatementsSegments

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.I01

theorem firstWitness_spec (g : S19.SegmentGeometry ST1.Sphere ℕ)
    (e : S19.Exponents) (c : S19.Buffers) (scale T : ℝ) (k N : ℕ)
    (t : ℝ) (j : ℕ)
    (h : S19.firstWitness g e c scale T k N t = some j) :
    S19.GoodWitness g e c scale T k N t j := by
  classical
  unfold S19.firstWitness at h
  split at h
  next hgood =>
    have hj : Nat.find hgood = j := Option.some.inj h
    simpa only [hj] using Nat.find_spec hgood
  next => cases h

theorem D10_8_of (h : GoodEventMeasurable) : D10_8 := by
  intro red ξ p e c P k N he hc
  obtain ⟨h₁,h₂,h₃⟩ := h red ξ p e c P k N he hc
  exact ⟨h₁,h₂,h₃, fun x t j hj => firstWitness_spec _ _ _ _ _ _ _ _ _ hj⟩

theorem P11_13_of (h : AddressContradiction) : P11_13 := h

theorem P10_9_of (h : P11_13) : P10_9 := h

theorem BadTimeBound_of (h : P10_9) : BadTimeBound := by
  intro ξ e c B C he hc hB hC
  exact h ξ e c he hc B C hB hC

end CriticalFK.I01
