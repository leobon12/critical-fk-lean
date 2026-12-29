import CriticalFK.P495MatchingCongr
import CriticalFK.P495RoundAreaTest

/-! P495: stability of the round tests under uniform approximation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

theorem loopOf_dist_le {f g : ParametrizedLoop} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t, dist (f t) (g t) ≤ δ) : dLoop (loopOf f) (loopOf g) ≤ δ := by
  change dist (P12.Curve.of f) (P12.Curve.of g) ≤ δ
  rw [P12.Curve.dist_of]
  exact (P12.frechet_le_dist f g).trans ((ContinuousMap.dist_le hδ).2 h)

theorem round_post_approximation {x : FiniteMarked} {side : Bool}
    {D : Set (RoundPlacement x side)}
    (hD : ∀ (p : RoundPlacement x side) ε, 0 < ε → ∃ q ∈ D,
      (∀ z, dist (q.place z) (p.place z) < ε) ∧ ∀ i t, dist (q.tour i t) (p.tour i t) < ε)
    (p : RoundPlacement x side) (H : Sphere ≃ₜ Sphere) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q ∈ D, (∀ z, dist (H (q.place z)) (H (p.place z)) < δ) ∧
      ∀ i, dLoop (loopOf (postTour H q.tour i)) (loopOf (postTour H p.tour i)) ≤ δ := by
  obtain ⟨β, hβ, hb⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous H.continuous) δ hδ
  obtain ⟨q, hq, hg, ht⟩ := hD p β hβ
  refine ⟨q, hq, fun z => hb (hg z), fun i => ?_⟩
  exact loopOf_dist_le hδ.le (fun t => (hb (ht i t)).le)

theorem roundFlagsBound_approx {x : FiniteMarked} {side : Bool}
    {p q : RoundPlacement x side} {e : SphereClosureMap} {ε δ : ℝ}
    (h : roundFlagsBound p ε e)
    (ha : ∀ z : sourceClosedSide x side, dist (q.chart e z) (p.chart e z) ≤ δ) :
    roundFlagsBound q (ε + 2 * δ) e := by
  intro t u v
  have hh := dist_triangle4 (q.chart e ⟨_, u.property⟩) (p.chart e ⟨_, u.property⟩)
    (p.chart e ⟨_, v.property⟩) (q.chart e ⟨_, v.property⟩)
  have h₁ := ha ⟨_, u.property⟩
  have h₂ := ha ⟨_, v.property⟩
  have h₀ := h t u v
  rw [dist_comm (p.chart e ⟨_, v.property⟩)] at hh
  linarith

theorem roundSeamBound_approx {x : FiniteMarked}
    {p₀ q₀ : RoundPlacement x false} {p₁ q₁ : RoundPlacement x true}
    {e : Bool → SphereClosureMap} {ε δ : ℝ}
    (h : roundSeamBound p₀ p₁ ε e)
    (ha₀ : ∀ z : sourceClosedSide x false, dist (q₀.chart (e false) z) (p₀.chart (e false) z) ≤ δ)
    (ha₁ : ∀ z : sourceClosedSide x true, dist (q₁.chart (e true) z) (p₁.chart (e true) z) ≤ δ) :
    roundSeamBound q₀ q₁ (ε + 2 * δ) e := by
  intro z
  let z₀ : sourceClosedSide x false := ⟨z.val, p₀.central_mem z.property⟩
  let z₁ : sourceClosedSide x true := ⟨z.val, p₁.central_mem z.property⟩
  have hh := dist_triangle4 (q₀.chart (e false) z₀) (p₀.chart (e false) z₀)
    (p₁.chart (e true) z₁) (q₁.chart (e true) z₁)
  have h₁ := ha₀ z₀
  have h₂ := ha₁ z₁
  have h₀ := h z
  rw [dist_comm (p₁.chart (e true) z₁)] at hh
  change dist (q₀.chart (e false) z₀) (q₁.chart (e true) z₁) ≤ _
  linarith

theorem roundLoopsTest_approx {x : FiniteMarked} {side : Bool}
    {p q : RoundPlacement x side} {r : CutRecord} {L : ST2.State × Loop → ℝ} {ε δ : ℝ}
    (hδ : 0 < δ) (h : roundLoopsTest p L ε r)
    (ha : ∀ i, P191.sourceTrace x.1 i ⊆ sourceClosedSide x side →
      dLoop (loopOf (q.readTour (r.2.2.1 side) i)) (loopOf (p.readTour (r.2.2.1 side) i)) ≤ δ) :
    roundLoopsTest q L (ε + 2 * δ) r := by
  apply FiniteLoopMatching.imp (fun _ => Iff.rfl) (fun _ => Iff.rfl) _ _ _ h
  · intro i j hi _ hj
    have hd := dist_triangle (loopOf (q.readTour (r.2.2.1 side) i))
      (loopOf (p.readTour (r.2.2.1 side) i)) (occurrenceLoop j)
    have hh := ha i hi.2
    change dLoop _ _ ≤ dLoop _ _ + dLoop _ _ at hd
    exact ⟨by linarith [hj.1], by linarith [hj.2.1], by linarith [hj.2.2]⟩
  · intro i hi hu
    have hd := diameter_lipschitz (loopOf (q.readTour (r.2.2.1 side) i))
      (loopOf (p.readTour (r.2.2.1 side) i))
    have hh := ha i hi.2
    have hl := le_abs_self ((loopOf (q.readTour (r.2.2.1 side) i)).diameter -
      (loopOf (p.readTour (r.2.2.1 side) i)).diameter)
    linarith
  · intro j _ hj
    linarith

#print axioms round_post_approximation
#print axioms roundLoopsTest_approx
end CriticalFK.P495
