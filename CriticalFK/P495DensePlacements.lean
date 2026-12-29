import CriticalFK.P495Seamed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! P495: countably many round placements suffice for uniform approximation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

theorem countable_observation_family {A B : Type*} [PseudoMetricSpace B]
    [SecondCountableTopology B] (f : A → B) :
    ∃ D : Set A, D.Countable ∧ ∀ a ε, 0 < ε → ∃ b ∈ D, dist (f b) (f a) < ε := by
  letI : PseudoMetricSpace A := PseudoMetricSpace.induced f inferInstance
  haveI : SecondCountableTopology A :=
    TopologicalSpace.secondCountableTopology_induced A B f
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense A
  refine ⟨D, hD, fun a ε hε => ?_⟩
  obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 (hd a) ε hε
  change dist (f a) (f b) < ε at hd
  exact ⟨b, hb, by rwa [dist_comm]⟩

structure RoundPlacement (x : FiniteMarked) (side : Bool) where
  place : Source x.1 ≃ₜ Sphere
  tour : SourceLoop x.1 → ParametrizedLoop
  placed : P191.Placed x.1 place tour
  rim : place '' P191.sourceTrace x.1 x.2.1 = OnePoint.some '' Metric.sphere (0 : ℂ) 1
  blue : place '' S03.blueSide (ST1.representative x.1.2.1) x.2.1 =
    if side then closedDiscᶜ else OnePoint.some '' Metric.ball (0 : ℂ) 1

def RoundPlacement.observe {x : FiniteMarked} {side : Bool} (p : RoundPlacement x side) :
    C(Source x.1, Sphere) × (SourceLoop x.1 → ParametrizedLoop) :=
  (⟨p.place, p.place.continuous⟩, p.tour)

theorem round_placements_countable (x : FiniteMarked) (side : Bool) :
    ∃ D : Set (RoundPlacement x side), D.Countable ∧
      ∀ (p : RoundPlacement x side) ε, 0 < ε → ∃ q ∈ D,
        (∀ z, dist (q.place z) (p.place z) < ε) ∧
        ∀ i t, dist (q.tour i t) (p.tour i t) < ε := by
  haveI : SecondCountableTopology Sphere := P10.sphere_secondCountable
  have := P70.flagSphere_t2 (ST1.representative x.1.2.1).1.val
  obtain ⟨D, hD, hd⟩ := countable_observation_family
    (RoundPlacement.observe (x := x) (side := side))
  refine ⟨D, hD, fun p ε hε => ?_⟩
  obtain ⟨q, hq, he⟩ := hd p ε hε
  have h₀ : dist q.observe.1 p.observe.1 < ε := (le_max_left _ _).trans_lt he
  have h₁ : dist q.tour p.tour < ε := (le_max_right _ _).trans_lt he
  refine ⟨q, hq, fun z => (ContinuousMap.dist_apply_le_dist z).trans_lt h₀, ?_⟩
  intro i t
  exact (ContinuousMap.dist_apply_le_dist t).trans_lt ((dist_le_pi_dist _ _ i).trans_lt h₁)

theorem collar_round {x : FiniteMarked} {c : P191.CutCode} {e} {side : Bool}
    {F : Frame (codeDisk c side)} {G : Source x.1 ≃ₜ Sphere}
    {η : SourceLoop x.1 → ParametrizedLoop} (hc : Collar x c e side F G η)
    (hf : PositivePlacement (capSample F.cap) F.place) :
    ∃ p : RoundPlacement x side, p.place = G ∧ p.tour = η := by
  exact ⟨⟨G, η, ⟨hc.2.1 hf, hc.1⟩, hc.2.2.1, hc.2.2.2.1⟩, rfl, rfl⟩

#print axioms round_placements_countable
#print axioms collar_round
end CriticalFK.P495
