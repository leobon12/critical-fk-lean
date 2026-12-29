import CriticalFK.S13DefsArea
import CriticalFK.S13StatementsProjection
import CriticalFK.S03DefsDisks

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace CriticalFK.S13

/-- U7.4-reservoir, pp.126–127. Uniform parity-correct residual triangle LLT
at P=B_n and triangle unit 2n. The multiplier is n, not 2n.
from: L3.2, L3.6, E3.8, L7.6, P5.18.
All integer residuals are included, even negative ones; d is zero there.
The reservoir is a fresh nuisance disk selected before seeing its interior. -/
def U7_4_reservoir : Prop :=
  (∀ ulo uhi : ℝ, 0 < ulo → ulo ≤ uhi → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ p : ℕ, ulo ≤ (p : ℝ) / S03.B n →
      (p : ℝ) / S03.B n ≤ uhi → ∀ outside : ℤ,
      Even (outside + (p : ℤ)) →
      |(n : ℝ) * S03.volumeMass p (2 * (n : ℤ) - outside) -
        S03.d ((p : ℝ) / S03.B n) (1 - (outside : ℝ) / (2 * n))| < ε) ∧
  (∀ p : ℕ, ∀ k : ℤ, ¬ Even (k + (p : ℤ)) → S03.volumeMass p k = 0) ∧
  (∀ ulo u a : ℝ, 0 < ulo → ulo ≤ u →
    0 ≤ S03.d u a ∧ S03.d u a ≤ 4 * Real.exp (-2) / ulo ^ 2)

/-- U7.4-reservoir-fresh, pp.126–127. The outside-selected reservoir's full
disk law is fresh jointly with every retained payload. Its local tuple and all
retained block volumes are outside measurable. This cannot be read as freshness
relative to the entire measured tree, which includes the reservoir interior.
from: L7.6, P5.18; predictable birth selection and compatible disk cutting. -/
def U7_4_reservoir_fresh {B U D L : Type}
    [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace D]
    (P : Measure ((B × U) × D)) (disk : Kernel B D)
    (localBefore : B → L) (localAfter : B → L) : Prop :=
  P = P.fst ⊗ₘ disk.comap Prod.fst measurable_fst ∧
    ∀ᵐ b ∂P.fst.fst, localBefore b = localAfter b

/-- U7.4-volume, p.127. Weighting by known residual area and substituting
ancestor volumes preserves the SAME kernel when local data are recoverable
after substitution. General finite-measure identity, before normalization.
from: E7.2, U7.4-reservoir; Tonelli and observable-kernel pushforward.
Repair G9: mere unchanged values do not suffice; K factors through tau. -/
def U7_4_volume : Prop :=
  ∀ (B Y U : Type) [MeasurableSpace B] [MeasurableSpace Y] [MeasurableSpace U]
    (ρ : Measure B) [IsFiniteMeasure ρ]
    (K : Kernel B U) [IsMarkovKernel K] (K' : Kernel Y U) [IsMarkovKernel K']
    (p a : B → ℝ) (tau : B → Y), Measurable p → Measurable a → Measurable tau →
    (∀ᵐ b ∂ρ, K b = K' (tau b)) →
    exactAreaVersion (ρ ⊗ₘ K) p a tau =
      ((ρ.withDensity (fun b => residualAreaWeight (p b) (a b))).map tau) ⊗ₘ K'

/-- P7.19-cylinder, pp.126–127. Exact-size joint limits are the residual-area
weighted/substituted outside law on EACH finite input cylinder and reservoir
success piece. The index may choose a deeper nuisance reservoir per cylinder.
from: U7.4-reservoir, P5.18, P3.1, E3.1, L3.6, E3.8, P5.17.
Continuous probes identify finite measures before passing to Borel probes. -/
def P7_19_cylinder {B Y U : Type} [MeasurableSpace B] [MeasurableSpace Y]
    [MeasurableSpace U] [TopologicalSpace Y] [TopologicalSpace U]
    (exact : ℕ → Measure (Y × U)) (outside : Measure (B × U))
    (p a : B → ℝ) (tau : B → Y) : Prop :=
  S03.WeakLimit exact (exactAreaVersion outside p a tau)

/-- P7.19-matched, pp.126–127. The actual exact-area tree/chart law, whose
finite-cylinder identification is P7.19-cylinder, has the reference product
from the SAME extraction at matched local inputs. This is the main transfer
target after cylinder determination and success exhaustion.
from: E7.2, P7.19-cylinder, U7.4-volume, L7.6, P5.18, C5.19. -/
def P7_19_matched {Y U : Type} [MeasurableSpace Y] [MeasurableSpace U]
    (unitArea : Measure (Y × U)) (matched : Kernel Y U) : Prop :=
  unitArea = unitArea.fst ⊗ₘ matched

/-- P7.19, pp.126–127. The product rule holds at exact unit area, and every
finite positive input-measurable Palm removal uses the same reference version.
The continuum law is supplied by the cylinder limits, not by conditioning on
the null event {area=1}. from: P7.19-matched, U7.4-volume, C5.19. -/
def P7_19 {Y U : Type} [MeasurableSpace Y] [MeasurableSpace U]
    (unitArea : Measure (Y × U)) (matched : Kernel Y U) : Prop :=
  unitArea = unitArea.fst ⊗ₘ matched ∧
  ∀ w : Y → ℝ≥0∞, Measurable w →
    (∫⁻ y, w y ∂unitArea.fst) ≠ 0 → (∫⁻ y, w y ∂unitArea.fst) ≠ ∞ →
    let Q := F08.tilt unitArea (fun z => w z.1)
    Q = Q.fst ⊗ₘ matched

end CriticalFK.S13
