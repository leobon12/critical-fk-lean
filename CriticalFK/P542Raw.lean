import CriticalFK.P542Repair
import CriticalFK.P542Tests

/-! P542: Corollary 8.4b for the free exploration, from budgets along a subsequence. The limits of the countable tests
exist along the whole sequence, so a subsequence is enough. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P542
open CriticalFK.S15 CriticalFK.I01

/-- The bound for all tests which force a ring of the chart. -/
def TestBound (R c : ℝ) (L : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ z s q k, Allowed R z s → Forces q k z s → ENNReal.ofReal c ≤ L q k

theorem le_of_tendsto_subseq {v : ℕ → ℝ≥0∞} {L e : ℝ≥0∞} (h : Tendsto v atTop (𝓝 L)) {r : ℕ → ℕ}
    (hr : StrictMono r) (he : ∀ᶠ j in atTop, e ≤ v (r j)) : e ≤ L :=
  ge_of_tendsto (h.comp hr.tendsto_atTop) he

/-- One sample: from the smaller rings to the tests. -/
theorem testBound_of_rings {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere} {R c : ℝ} {L : ℕ → ℕ → ℝ≥0∞} {r : ℕ → ℕ}
    (hr : StrictMono r) (hL : ∀ q k, Tendsto (fun j => extremalLength roundArea (testFam (f j) q k)) atTop (𝓝 (L q k)))
    (h : ∀ z s, Allowed R z s → ∀ᶠ j in atTop,
      ENNReal.ofReal c ≤ extremalLength roundArea (ringFam (f (r j)) R (narrow z s))) : TestBound R c L := by
  intro z s q k hz hf
  refine le_of_tendsto_subseq (hL q k) hr ?_
  filter_upwards [h z s hz] with j hj using hj.trans (ring_le_test hz hf)

/-- One sample: from the tests to all rings, with half the constant. -/
theorem rings_of_testBound {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere} {R c : ℝ} (hc : 0 < c) {L : ℕ → ℕ → ℝ≥0∞}
    (hL : ∀ q k, Tendsto (fun j => extremalLength roundArea (testFam (f j) q k)) atTop (𝓝 (L q k)))
    (h : TestBound R c L) (z : ℂ) (s : ℝ) (hz : Allowed R z s) :
    ∀ᶠ j in atTop, ENNReal.ofReal (c / 2) ≤ extremalLength roundArea (ringFam (f j) R ⟨z, s, 1, 2⟩) := by
  obtain ⟨q, k, h1, h2, -⟩ := exists_test z hz.1
  have h3 := h z s q k hz h2
  have h4 : ENNReal.ofReal (c / 2) < L q k :=
    ((ENNReal.ofReal_lt_ofReal_iff hc).2 (by linarith)).trans_le h3
  filter_upwards [(hL q k).eventually_const_lt h4] with j hj
  exact hj.le.trans (test_le_ring (h1 k))

section Raw
variable {Ω : Type} [MeasurableSpace Ω]

theorem raw_limits {x : RawSurfaceData Ω} (hl : HasRawELLimits x (fun _ => 1)) :
    ∀ᵐ ω ∂x.primary.law, ∀ q k,
      Tendsto (fun j => extremalLength roundArea (testFam (primaryCoordinate x.primary ω j) q k)) atTop
        (𝓝 (liminf (fun j => extremalLength roundArea (testFam (primaryCoordinate x.primary ω j) q k)) atTop)) := by
  filter_upwards [hl.2] with ω hω q k
  have := hω q k
  simp only [ENNReal.ofReal_one, div_one] at this
  exact this

end Raw
end CriticalFK.P542
