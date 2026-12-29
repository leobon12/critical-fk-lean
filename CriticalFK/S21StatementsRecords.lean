import CriticalFK.S21DefsAuxiliary

/-! The analytic and auxiliary inputs on pp.202–204. No F10 statement module
is imported. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
open MeasureTheory ProbabilityTheory Filter
namespace CriticalFK.S21

/-- E11.10, p.202: strict exponent margins exist. from: none. -/
def E11_10 : Prop := ∀ lambda : ℝ, 0 < lambda → lambda < 1 / 2 →
  ∃ theta beta : ℝ, 2 * lambda < theta ∧ theta < beta ∧ beta < 1

/-- Single-target part of L11.6. Thresholds are uniform in the target depth. -/
def RecordSingle : Prop := ∀ lambda : ℝ, 0 < lambda → lambda < 1 / 2 →
  ∃ C W : ℝ, 0 < C ∧ 1 ≤ W ∧ ∀ x w : ℝ, W ≤ w → 4 * w ≤ x →
    F10.recordMass x w ≤ ENNReal.ofReal (C * (w / x) ^ lambda)

/-- Multiple-target part, uniform also in the number of targets. Empty products
are one; targets are fixed before sampling the infinite signed sequence. -/
def RecordProduct : Prop := ∀ lambda : ℝ, 0 < lambda → lambda < 1 / 2 →
  ∃ C W : ℝ, 0 < C ∧ 1 ≤ W ∧ ∀ (m : ℕ) (x w : Fin m → ℝ),
    (∀ i, W ≤ w i) → F10.SeparatedDepths x w →
    F10.recordsMass x w ≤ ∏ i, ENNReal.ofReal (C * (w i / F10.depthGap x i) ^ lambda)

/-- L11.6, pp.202–203: descending records hit separated targets with strict
sub-half-power cost. from: E5.1, L3.6, U11.3-Superharmonic. -/
def L11_6 : Prop := RecordSingle ∧ RecordProduct

/-- E11.11, p.203: existence of the symmetric PV, its exact value, monotonicity,
the half-power identity, and strict negativity. from: E11.10.
Integrability is asserted separately, so totalized integrals cannot hide failure. -/
def E11_11 : Prop :=
  (∀ lambda : ℝ, 0 < lambda → lambda < 1 →
    IntegrableOn (positiveIntegrand lambda) (Set.Ioo 0 1) ∧
    (∀ ε : ℝ, 0 < ε → IntegrableOn (cauchyIntegrand lambda) {t | ε ≤ |t|}) ∧
    Tendsto (fun ε : ℝ => ∫ t in {t : ℝ | ε ≤ |t|}, cauchyIntegrand lambda t)
      (𝓝[>] 0) (𝓝 (-1 + ∫ z in Set.Ioo (0 : ℝ) 1, positiveIntegrand lambda z)) ∧
    cauchyPV lambda = -1 + ∫ z in Set.Ioo (0 : ℝ) 1, positiveIntegrand lambda z) ∧
  StrictMonoOn (fun lambda : ℝ => ∫ z in Set.Ioo (0 : ℝ) 1, positiveIntegrand lambda z)
    (Set.Ioo 0 1) ∧
  (∫ z in Set.Ioo (0 : ℝ) 1, positiveIntegrand (1 / 2) z) = 1 ∧
  (∀ lambda : ℝ, 0 < lambda → lambda < 1 / 2 → cauchyPV lambda < 0)

/-- U11.3-Superharmonic, p.203: generator convergence for the actual thinned
law, uniformly over fractional offsets, and the lattice barrier inequality.
from: L3.6, E5.1, L5.10, E11.11. No superharmonicity below zero is claimed. -/
def U11_3_Superharmonic : Prop := ∀ lambda : ℝ, 0 < lambda → lambda < 1 / 2 →
  (∀ s : ℝ, 0 ≤ s → Summable (fun z : ℤ =>
    (F10.rawWeight z).toReal * barrier lambda (s + z))) ∧
  Tendsto (fun s : ℝ => s / Real.log s *
    (generatorIncrement lambda s - barrier lambda s) / barrier lambda s)
    atTop (𝓝 ((2 / Real.pi ^ 2) * cauchyPV lambda)) ∧
  ∃ S : ℤ, 1 ≤ S ∧ ∀ s : ℤ, S ≤ s →
    (∑' z : ℤ, F10.rawWeight z * F10.recordBarrier lambda (s + z)) ≤
      F10.recordBarrier lambda s

/-- U11.3-Thinning, p.203: the interleaving of independent signed sequences
and fair side choices has the raw joint law, tested against every nonnegative
functional. from: E5.1. Independence is before stopping or selection. -/
def U11_3_Thinning : Prop := ∀ n : ℕ,
  ∀ F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞,
    rawIntegral n F = ∑ side : Fin n → Fin 2,
      (1 / 2 : ℝ≥0∞) ^ n * ∑' left : Fin n → ℤ, ∑' right : Fin n → ℤ,
        F10.wordWeight F10.rawWeight left * F10.wordWeight F10.rawWeight right *
          F (interleaved side left right)

/-- U11.3-MultipleRecords, p.203: the separately reusable displayed product.
from: L11.6 (single-target part), E5.1. Restarts, not independence of records. -/
def U11_3_MultipleRecords : Prop := RecordProduct

/-- U11.3-DepthPacking, p.204: an injective allocation at every level plus
a total logarithmic budget. from: E11.1, E11.2, U11.1-Separation,
U11.1-Consumption. General deterministic finite packing statement. The last
scale is at least `R`, so that consecutive heights have ratio at most `2R`
(for a last scale near one the ratio is unbounded and no `M(m,R)` works). -/
def U11_3_DepthPacking : Prop := ∀ m R : ℕ, 2 ≤ R →
  ∃ M A C : ℝ, 4 ≤ M ∧ 0 < A ∧ 0 < C ∧
  ∀ (s : Scales) (x w : Fin m → ℝ) (requests : ℕ → Finset (Fin m)),
    s.R = R → (R : ℝ) ≤ s.r (s.J + 1) →
    (∀ i, 0 < w i ∧ M * w i < x i) → Function.Injective x →
    (∀ j ≤ s.J, ∀ i ∈ requests j, w i ≤ s.P (j + 1) ∧ A * s.P j < x i) →
    (∀ j ≤ s.J, ∀ i ∈ requests j, ∀ k ∈ requests j, i ≠ k →
      A * s.P j < |x i - x k|) →
    let S := retainedDepths x w M
    (∀ i ∈ S, 4 * w i ≤ precedingGap x S i) ∧
    (∀ i ∈ S, ∀ k ∈ S, x k < x i → 4 * w k ≤ x i - x k) ∧
    (∃ pay : ℕ → Fin m → Fin m, ∀ j ≤ s.J,
      Set.InjOn (pay j) (requests j : Set (Fin m)) ∧
      ∀ i ∈ requests j, pay j i ∈ S ∧ w (pay j i) ≤ s.P (j + 1) ∧
        s.P j ≤ precedingGap x S (pay j i)) ∧
    s.g * (∑ j ∈ Finset.range (s.J + 1), ((requests j).card : ℝ)) - C * m ≤
      ∑ i ∈ S, Real.log (precedingGap x S i / w i)

/-- U11.3-OriginShell, p.204: independent forward-origin specialization of
L11.11–L11.12. from: E5.1, L5.10, the one-sided Cauchy survival/oscillation
estimate only. Deliberately no L11.7, chunks, forced moves or equality input. -/
def U11_3_OriginShell : Prop := ∀ lambda theta C c M : ℝ,
  0 < lambda → lambda < 1 / 2 → lambda < theta → theta < 1 →
  0 < C → 0 < c → 1 ≤ M →
  ∃ Cpath Cshell : ℝ, 1 ≤ Cpath ∧ 0 ≤ Cshell ∧
  ∃ R₀ : ℕ, 2 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
    ∃ t₀ : ℝ, 1 < t₀ ∧ ∀ (s : Scales) (n : ℕ),
      s.R = R → t₀ ≤ s.r (s.J + 1) →
      Real.log (s.r 0) ≤ M * Real.log (s.r (s.J + 1)) → 2 * s.T ≤ n →
      ∀ (levels : Finset ℕ) (bits : ℕ → Bit) (singular : ℕ → Bool),
      (∀ j ∈ levels, j ≤ s.J) →
      forwardOriginMass s levels bits singular C c n ≤
        ENNReal.ofReal (Cpath * Real.exp ((-lambda * s.g + Cshell) * levels.card))

/-- U11.3-BackwardIntegration, p.204: uniform conditional step bounds multiply
in the prescribed history order, also against arbitrary main weights.
from: L3.2, L10.4. This is general in kernels and history spaces. -/
def U11_3_BackwardIntegration : Prop :=
  ∀ (H : Type*) [MeasurableSpace H] (K : ℕ → Kernel H H)
    (E : ℕ → H → H → Prop) (p : ℕ → ℝ≥0∞) (m : ℕ),
    (∀ k, MeasurableSet {z : H × H | E k z.1 z.2}) →
    (∀ k < m, ∀ h, K k h {h' | E k h h'} ≤ p k) →
    (∀ h, scheduleMass K E 0 m h ≤ ∏ k ∈ Finset.range m, p k) ∧
    (∀ (μ : Measure H) (W : H → ℝ≥0∞), Measurable W →
      (∫⁻ h, W h * scheduleMass K E 0 m h ∂ μ) ≤
        (∏ k ∈ Finset.range m, p k) * ∫⁻ h, W h ∂ μ)

end CriticalFK.S21
