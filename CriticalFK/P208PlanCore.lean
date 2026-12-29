import CriticalFK.P208Seed
import CriticalFK.P208GapExperiment
import CriticalFK.P208MarkedReverse
import CriticalFK.P208ExteriorGap
import CriticalFK.P208MeanRigidity
import CriticalFK.P208Local
import CriticalFK.P208AllContacts
import CriticalFK.P208Assembly

/-! Comparison interfaces for P208. Gaps 2–5 now have closed proofs.
The active remaining obligations and assembly are in P208Plan.lean.
The original five-gap assembly is retained for compatibility. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P208
open S10 P202

/-- Penetration is read from the cut layer, not from the future field. -/
def penetrates (U : Window) (A : Layer) : Prop :=
  (A.trace ∩ points U).Nonempty

/-- The geometric witness needed to exclude a polar remnant. A compact
piece of a child rim inside the test disk supplies such a continuum. -/
def InteriorContinuum (U : Window) (A : Layer) : Prop :=
  ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧ K.Nontrivial ∧
    K ⊆ A.trace ∩ points U

/-- The unconditioned cut-layer experiment. On nonpenetration it records
only the domain boundary with mean `d`; on penetration its cell labels
are the parent's two values. The characteristic identity is under the
original Gaussian marginal, before restricting to penetration. -/
structure ThinComparison (U : Window) (d c : ℝ)
    (P : Measure (Fld U × Layer)) : Prop where
  prob : IsProbabilityMeasure P
  field : P.map Prod.fst = gffLaw U (fun _ => d)
  valid : ∀ᵐ x ∂P, ValidLayer U x.2 ∧
    volume (x.2.trace ∩ points U) = 0 ∧ IsConnected (x.2.trace ∪ (points U)ᶜ)
  labels : ∀ᵐ x ∂P, ∀ n, CellIndex U x.2 n →
    if penetrates U x.2 then
      x.2.label n = c - 2 * heightGap ∨ x.2.label n = c + 2 * heightGap
    else x.2.label n = d
  parity : ∃ k : ℤ, c - d = (k : ℝ) * (2 * heightGap)
  thin : ∀ B : Set Layer, MeasurableSet B → ∀ φ : Test U,
    (∫ x in Prod.snd ⁻¹' B, cis (x.1 φ) ∂P) =
      ∫ x in Prod.snd ⁻¹' B,
        charGaussian (∫ z, layerMean U x.2 z * φ z)
          (greenCov (points U \ x.2.trace) φ φ) ∂P

/-- Deterministic potential-theory interface, with an actual strict
Green decrement rather than a claim based on nonemptiness alone. -/
def StrictInteriorVariance : Prop :=
  ∀ U : Window, IsDirichletDomain U → ∀ A : Layer,
    IsConnected (A.trace ∪ (points U)ᶜ) → penetrates U A → ∃ φ : Test U,
      greenCov (points U \ A.trace) φ φ < greenCov (points U) φ φ

/-- The analytic conclusion needed from each original comparison law. -/
def ComparisonConclusion : Prop :=
  ∀ U : Window, IsDirichletDomain U → ∀ d c : ℝ,
    ∀ P : Measure (Fld U × Layer), ThinComparison U d c P →
      ∀ᵐ x ∂P, penetrates U x.2 →
        c = d ∧ x.2.trace = (tv U d x.1).trace

/-- The resulting assertion on the actual two-copy experiment. The
parent mean is in the test wall's real lift. Traces include the test
boundary and remove only the coordinate pole. -/
def ConditionalPenetration : Prop := ∀ p : Bool,
  ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel p)),
    ∀ W P, Occurs x.2.1 W → Occurs x.2.2 P → ∀ s t,
      EnclosingParent x.2.2 (W.side s) P t →
        sideHeight (actualLevel (liftAtWall x.1 W) P) t = W.datum s ∧
        (closure (W.side s) ∩ (sideCarpet x.2.2 P t ∪ W.loop.trace)) \ {pole} =
          pt '' (sideLayer ((x.1, x.2.1), W) s).trace

/-- Build and transfer the original cut-layer comparison law. Use
`counted_marked_reverse` and `exterior_count_gap_product` for its initial
Gaussian marginal; `side_gap_experiment`, `marked_parent_layer_readout`,
`markedCarpetJoint_exchange`, and `side_gap_counted_avoidance` give its
two alternatives. Cut/reindex cells, use `U6_1c` to remove the carpet
residual, and descend through finite Campbell windows. -/
def Gap1 : Prop := S10.U6_1b → S10.U6_1c → S10.L6_2 → S10.L6_4 →
  ComparisonConclusion → ConditionalPenetration

/-- A boundary-connected trace meeting the interior has positive local capacity.
Use `Lib.N26_1.capacity_pos_of_annulus_crossing` (N26_1Capacity.lean), a
compact plateau, and the variational definition of `greenCov` to obtain a
strict loss for one smooth test. Empty windows and polar singletons are
excluded by connection to the nonempty exterior. No wall laws are needed. -/
def Gap2 : Prop := StrictInteriorVariance

/-- Exclude unequal means under the original Gaussian mixture. Parity
puts both parent labels on one weak side of `d`; `layer_mean_rigidity`
(P208MeanRigidity.lean) forces every active label to be `d`. The integrated
Gaussian characteristic identity then forces equality of Green variances,
contradicting the supplied strict decrement on penetration. Use countably
many tests, not an uncountable intersection of full-measure sets. -/
def Gap3 : Prop := StrictInteriorVariance →
  ∀ U : Window, IsDirichletDomain U → ∀ d c : ℝ,
    ∀ P : Measure (Fld U × Layer), ThinComparison U d c P →
      ∀ᵐ x ∂P, penetrates U x.2 → c = d

/-- At equal means, replace the boundary-only alternative by the canonical
full layer. The conditional characteristic identity makes its field
Gaussian given the old layer; prove the spliced joint law is a
`TwoValuedCoupling`, including boundary connection and thinness. Apply
`P201.U6_1a_new.2.1` full coupling uniqueness, not just harmonic-label
uniqueness. -/
def Gap4 : Prop := ∀ U : Window, IsDirichletDomain U → ∀ c : ℝ,
  ∀ P : Measure (Fld U × Layer), ThinComparison U c c P →
    ∀ᵐ x ∂P, penetrates U x.2 → x.2.trace = (tv U c x.1).trace

/-- Convert penetration identification to one shared loop. Use
`P209.exists_enc`, `conditional_pairs_nonempty`, preliminary null carpets
and `conditional_sameParity_disjoint_of` to choose an enclosing parent.
The identified cut carpet has the same holes as the test wall's canonical
carpet; `child_of_cell` and `child_match_of_carpet_eq` identify a shared
child. Handle an already shared parent immediately. Estimated 250–400
lines, using the comparison assertion as a geometric input. -/
def Gap5 : Prop := S10.U6_1b → S10.L6_2 → S10.L6_4 → ConditionalPenetration →
  ∀ p : Bool,
    ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel p)),
      ∃ W V, Occurs x.2.1 W ∧ Occurs x.2.2 V ∧ W.loop = V.loop

theorem comparisonConclusion_of (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) :
    ComparisonConclusion := by
  intro U hU d c P hP
  by_cases he : c = d
  · subst c
    exact (h4 U hU d P hP).mono fun x hx hp => ⟨rfl, hx hp⟩
  · exact (h3 h2 U hU d c P hP).mono fun x hx hp => (he (hx hp)).elim

/-- All unresolved obligations are explicit closed propositions. No
determination theorem or downstream statement is assumed. -/
theorem U6_1h_plan (hb : S10.U6_1b) (hc : S10.U6_1c)
    (hl : S10.L6_2) (h4 : S10.L6_4)
    (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) (g5 : Gap5) : S10.U6_1h :=
  (U6_1h_iff_shared_loop hb).2
    (g5 hb hl h4 (g1 hb hc hl h4 (comparisonConclusion_of g2 g3 g4)))

#print axioms U6_1h_plan
end CriticalFK.P208
