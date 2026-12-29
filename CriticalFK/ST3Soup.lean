import CriticalFK.ST3Loops
import CriticalFK.P13LoopIntensity
import BouRabeeGwynne.EuclideanWienerLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! A concrete Brownian loop-soup specification. The real coordinates of the
Wiener path have variance rate one. Central charge one is HALF the oriented
rooted loop intensity, hence density dz dt/(4 pi t^2) after forgetting the
root, orientation and clock. This fixes the factor-of-two convention explicitly.
No full-plane Brownian soup is used to define full-plane CLE. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical

namespace CriticalFK.ST3

abbrev WienerPath := BouRabeeGwynne.BrownianPath 2

def complexCoordinate (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

/-- Unit-time bridge, translated by z and scaled to duration t. Subtracting
W(0) makes the endpoints agree on every path, not only almost surely. -/
def bridgeValue (z : ℂ) (t : ℝ) (W : WienerPath) (s : ℝ) : Sphere :=
  OnePoint.some (z + (Real.sqrt t : ℂ) *
    (complexCoordinate (W s.toNNReal) - complexCoordinate (W 0) -
      (s : ℂ) * (complexCoordinate (W 1) - complexCoordinate (W 0))))

theorem bridgeCircle_continuous (z : ℂ) (t : ℝ) (W : WienerPath) :
    Continuous (AddCircle.liftIco (1 : ℝ) 0 (bridgeValue z t W)) := by
  apply AddCircle.liftIco_zero_continuous
  · simp [bridgeValue]
  · apply Continuous.continuousOn
    unfold bridgeValue complexCoordinate
    fun_prop

def bridgeLoop (z : ℂ) (t : ℝ) (W : WienerPath) : Loop :=
  loopOf ⟨AddCircle.liftIco (1 : ℝ) 0 (bridgeValue z t W),
    bridgeCircle_continuous z t W⟩

theorem bridgeLoop_measurable :
    Measurable (fun p : ℂ × ℝ × WienerPath => bridgeLoop p.1 p.2.1 p.2.2) := by
  let : MeasurableSpace ParametrizedLoop := borel ParametrizedLoop
  have hm : Measurable (fun p : ℂ × ℝ × WienerPath =>
      (⟨AddCircle.liftIco (1 : ℝ) 0 (bridgeValue p.1 p.2.1 p.2.2),
        bridgeCircle_continuous p.1 p.2.1 p.2.2⟩ : ParametrizedLoop)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    change Measurable (fun p : ℂ × ℝ × WienerPath =>
      AddCircle.liftIco (1 : ℝ) 0 (bridgeValue p.1 p.2.1 p.2.2) s)
    unfold AddCircle.liftIco
    apply Continuous.measurable
    unfold bridgeValue complexCoordinate
    fun_prop
  exact loopOf_continuous.measurable.comp hm

/-- Integral against the central-charge-one unoriented Brownian loop measure
restricted to loops whose entire trace stays in U. -/
def brownianLoopIntegral (U : Set Sphere) (f : Loop → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z : ℂ, ∫⁻ t : ℝ in Ioi 0,
    ENNReal.ofReal (1 / (4 * Real.pi * t ^ 2)) *
      ∫⁻ W : WienerPath,
        if (bridgeLoop z t W).trace ⊆ U then f (bridgeLoop z t W) else 0
        ∂BouRabeeGwynne.euclideanWienerLaw 2

/-- Extended exp(-x), with exp(-infinity)=0 (not exp(-infinity.toReal)). -/
def expNeg (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then 0 else ENNReal.ofReal (Real.exp (-x.toReal))

/-- The Laplace functional characterizes a Poisson random counting measure;
the sum ranges over occurrences, so multiplicities are counted. -/
def IsPoissonSoupIn (U : Set Sphere) (P : ProbabilityMeasure LoopCollection) : Prop :=
  ∀ f : Loop → ℝ≥0∞, Measurable f →
    (∫⁻ Γ, expNeg (loopSum Γ f) ∂(P : Measure LoopCollection)) =
      expNeg (brownianLoopIntegral U (fun a => 1 - expNeg (f a)))

def disk (R : ℝ) : Set Sphere := OnePoint.some '' Metric.ball (0 : ℂ) R

/-- Filling relative to infinity. For a closed planar cluster this is the
complement of the unbounded component of its complement. -/
def filled (K : Set Sphere) : Set Sphere :=
  (connectedComponentIn Kᶜ (OnePoint.infty : Sphere))ᶜ

def loopInterior (a : Loop) : Set Sphere :=
  (a.trace ∪ connectedComponentIn a.traceᶜ (OnePoint.infty : Sphere))ᶜ

/-- Clusters use finite chains of intersecting loops, not connected components
of the closure of the union (which could merge distinct clusters). -/
def SameCluster (S : LoopCollection) : Occurrence S → Occurrence S → Prop :=
  Relation.EqvGen (fun i j => ((occurrenceLoop i).trace ∩ (occurrenceLoop j).trace).Nonempty)

def clusterClosure (S : LoopCollection) (i : Occurrence S) : Set Sphere :=
  closure {z | ∃ j : Occurrence S, SameCluster S i j ∧ z ∈ (occurrenceLoop j).trace}

def IsOutermostCluster (S : LoopCollection) (i : Occurrence S) : Prop :=
  ¬ ∃ j : Occurrence S, ¬ SameCluster S i j ∧
    clusterClosure S i ⊆ filled (clusterClosure S j)

def IsOuterBoundary (S : LoopCollection) (a : Loop) : Prop :=
  a.IsSimple ∧ ∃ i : Occurrence S,
    IsOutermostCluster S i ∧ a.trace = frontier (filled (clusterClosure S i))

/-- Exactly one copy of every outer boundary of an outermost cluster. This
does not take the boundaries of ALL clusters to make one CLE generation. -/
def IsOuterBoundaryCollection (S Γ : LoopCollection) : Prop :=
  ∀ a : NonconstantLoop, Γ.multiplicity a = if IsOuterBoundary S a.val then 1 else 0

theorem poisson_disk_exists_unique (R : ℝ) (hR : 0 < R) :
    ∃! P : ProbabilityMeasure LoopCollection, IsPoissonSoupIn (disk R) P := by
  have hI (f : Loop → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ a, f a ∂P13.loopIntensity R) = brownianLoopIntegral (disk R) f :=
    P13.loopIntensity_integral R f hf
  have hmeas (f : Loop → ℝ≥0∞) (hf : Measurable f) :
      Measurable (fun a => 1 - MoT.POIA.nexp (f a)) :=
    measurable_const.sub (MoT.POIA.measurable_nexp.comp hf)
  obtain ⟨P, hP, hu⟩ := P13.poissonCollection_exists_unique (P13.loopIntensity R)
    (P13.loopIntensity_zero R) (P13.loopIntensity_large_finite R)
  refine ⟨P, ?_, ?_⟩
  · intro f hf
    have h := hP f hf
    rw [hI _ (hmeas f hf)] at h
    exact h
  · intro Q hQ
    apply hu Q
    intro f hf
    rw [hI _ (hmeas f hf)]
    exact hQ f hf

end CriticalFK.ST3
