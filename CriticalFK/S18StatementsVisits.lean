import CriticalFK.S18DefsData
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S18

/-- E9.9, p.167. Optimality gives fixed distinct anchors with strict compact
exit safety under one fixed slab law. All thresholds are continuity values.
The slab may depend on η, but is fixed before the mesh N.
from: D9.1, L9.4, L9.2, P8.9, L2.10, X-Brownian-maximum. -/
def E9_9 {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {O : Window} {W : ℕ → Type}
    (E : S17.PassageData Ω O W) (d : Ω → P02.Distance O)
    (slabs : Set (Measure Ω)) (C : ℝ) : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → η₀ < C →
    ∃ (η : ℝ) (v : Witness O) (μ : Measure Ω), 0 < η ∧ η < η₀ ∧
      μ ∈ slabs ∧ IsProbabilityMeasure μ ∧
      v.Safe ∧ MeasurableSet (v.event E d C η) ∧ 0 < μ (v.event E d C η) ∧
      μ {ω | v.length (d ω) = ENNReal.ofReal v.A} = 0 ∧
      μ {ω | v.length (d ω) = ENNReal.ofReal v.A₁} = 0 ∧
      (∀ p ∈ ({v.p₀, v.p₁} : Set O),
        μ {ω | v.exit (d ω) p = ENNReal.ofReal v.s₀ * v.length (d ω)} = 0) ∧
      μ {ω | S17.F_U E ω v.U v.p₀ v.p₁ =
        ENNReal.ofReal (C - η) * v.length (d ω)} = 0

/-- U9.5a, pp.167–168. Attainment, unique oriented arclength version and
measurable selection, for fixed anchors and the specified countable laws.
The path sigma algebra is the Borel algebra of compact-open convergence on ℝ.
from: E9.9, L2.10, P8.9, X-DG-geodesic, X-Cameron-Martin. -/
def U9_5a {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {O : Window} {W : ℕ → Type}
    (E : S17.PassageData Ω O W) (d : Ω → P02.Distance O)
    (laws : ℕ → Measure Ω) (v : Witness O) (C η : ℝ) : Prop :=
  ∃ γ : Ω → C(ℝ, O), Measurable[‹MeasurableSpace Ω›, borel (C(ℝ, O))] γ ∧
    ∀ n, ∀ᵐ ω ∂laws n, ω ∈ v.event E d C η →
      let L := (v.length (d ω)).toReal
      ArcGeodesic (d ω) v.W v.p₀ v.p₁ L (γ ω) ∧ range (γ ω) ⊆ v.K ∧
      ∀ γ' : C(ℝ, O), ArcGeodesic (d ω) v.W v.p₀ v.p₁ L γ' → γ' = γ ω

/-- E9.10, p.168. Expected input weight, with the constant fixed BEFORE
η and the positive-probability event. Further restrictions with probability
tending to one are allowed, without independence from that event.
from: P8.1, U9.4b, U9.5a, E9.9. -/
def E9_10 {Ω : Type} [MeasurableSpace Ω]
    (family : ℝ → VisitInput Ω) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ η : ℝ, 0 < η →
    let v := family η
    ∀ (H : ℕ → Set Ω), (∀ N, MeasurableSet (H N)) →
      Tendsto (fun N => v.inputLaw (H N)ᶜ) atTop (𝓝 0) →
      0 < v.A → 0 < v.inputLaw v.event →
      ∀ᶠ N : ℕ in atTop, ENNReal.ofReal (c₀ * v.A * N) * v.inputLaw v.event ≤
        ∫⁻ ω in H N, v.inputWeight N ω ∂v.inputLaw

/-- U9.5b, pp.168–169. Each restricted hit transports to at most Λ times
ONE common output law, retaining the complete inner/exterior vector jointly.
No hit is normalized and no simultaneous coupling across entries is claimed.
from: L8.8, P8.7, E7.2, P8.9, L9.6, X-Cameron-Martin. -/
def U9_5b {Ω R : Type} [MeasurableSpace Ω] [MeasurableSpace R]
    [StandardBorelSpace Ω] [StandardBorelSpace R]
    (family : ℝ → VisitInput Ω)
    (old new : ℝ → ℕ → ℕ → Ω → R) : Prop :=
  ∃ Λ : ℝ≥0∞, 0 < Λ ∧ Λ < ∞ ∧ ∀ η : ℝ, 0 < η →
    let v := family η
    ∀ N e, e ∈ v.entries N → ∃ T : Kernel Ω Ω,
      RetainedTransport v.inputLaw v.outputLaw (v.event ∩ v.hit N e)
        (old η N e) (new η N e) T Λ (v.eligible N e)

/-- U9.5c, p.169. A common deterministic decreasing error works for EVERY
eligible shrinking entry. Certificate control is one-sided and uniform over
all compact protections in F_U. The relaxed-event probabilities converge.
from: L9.4, L8.8, U9.5b, L2.10, E9.9. -/
def U9_5c {Ω : Type} [MeasurableSpace Ω] (v : VisitInput Ω)
    (oldDistance newDistance : ℕ → ℕ → Ω → ℝ)
    (oldExit newExit : Fin 2 → ℕ → ℕ → Ω → ℝ)
    (oldCertificate newCertificate : ℕ → ℕ → Ω → ℝ≥0∞) : Prop :=
  ∃ (ε : ℕ → ℝ) (H : ℕ → Set Ω),
    (∀ N, 0 ≤ ε N ∧ MeasurableSet (H N) ∧ MeasurableSet (v.relaxed N)) ∧
    Antitone ε ∧ Tendsto ε atTop (𝓝 0) ∧
    Tendsto (fun N => v.inputLaw (H N)ᶜ) atTop (𝓝 0) ∧
    (∀ N e, e ∈ v.entries N → ∀ᵐ ω ∂v.inputLaw.restrict (H N ∩ v.event ∩ v.hit N e),
      |newDistance N e ω - oldDistance N e ω| ≤ ε N ∧
      (∀ j, |newExit j N e ω - oldExit j N e ω| ≤ ε N) ∧
      oldCertificate N e ω ≤ newCertificate N e ω + ENNReal.ofReal (ε N)) ∧
    Tendsto (fun N => v.outputLaw (v.relaxed N)) atTop (𝓝 (v.inputLaw v.event))

/-- U9.5d, pp.169–170. Spatial multiplicity plus positive in-disk duration
bounds time multiplicity; the closed intervals can then be colored with
disjoint interiors. This remains a theorem about arbitrary finite families.
from: P8.1, L9.6, U9.4e. -/
def U9_5d : Prop :=
  ∀ (n M : ℕ) (B b : ℝ) (l r : Fin n → ℝ) (occupation : Fin n → Set ℝ),
    0 < B → 0 < b →
    (∀ i, l i ≤ r i ∧ r i - l i ≤ B ∧ MeasurableSet (occupation i) ∧
      occupation i ⊆ Icc (l i) (r i) ∧ ENNReal.ofReal b ≤ volume (occupation i)) →
    (∀ t : ℝ, (Finset.univ.filter (fun i => t ∈ occupation i)).card ≤ M) →
    (∀ t : ℝ, ((Finset.univ.filter (fun i => t ∈ Icc (l i) (r i))).card : ℝ) * b
      ≤ 2 * M * B) ∧
    ∃ (Q : ℕ) (color : Fin n → Fin Q), (Q : ℝ) ≤ 2 * M * B / b + 1 ∧
      ∀ i j, i ≠ j → color i = color j → Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))

/-- E9.11, p.170. Output weight on the relaxed witness; the same entry
convention as E9.10 is used, including finite recipe multiplicity.
from: U9.5d, U9.5c, L9.4, E9.9, E9.4. -/
def E9_11 {Ω : Type} [MeasurableSpace Ω]
    (family : ℝ → VisitInput Ω) : Prop :=
  ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ η : ℝ, 0 < η →
    let v := family η
    ∀ᶠ N in atTop, ∀ᵐ ω ∂v.outputLaw,
      (ω ∉ v.relaxed N → v.outputWeight N ω = 0) ∧
      (ω ∈ v.relaxed N → v.outputWeight N ω ≤ ENNReal.ofReal (C₂ * η * v.A * N))

/-- U9.5e, p.170. Scalar contradiction, keeping p_E fixed and positive
before N grows. No estimate uniform over positive-probability events is needed.
from: E9.10, U9.5b, E9.11. -/
def U9_5e : Prop :=
  ∀ c₀ Λ C₂ η A p : ℝ, 0 < c₀ → 0 < Λ → 0 < C₂ → 0 < A → 0 < p →
    0 < η → η < c₀ / (2 * Λ * C₂) →
    ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) →
    (∀ᶠ N in atTop, c₀ * A * p * N ≤ Λ * C₂ * η * A * (p + ε N) * N) → False

/-- P9.7, pp.167–170. Equality, attained comparisons, determinism and
ALL integer offsets. The supplied input is the actual joint extraction.
from: D9.1, L9.5, L9.6, E9.9, U9.5a, E9.10, U9.5b, U9.5c, U9.5d, E9.11, U9.5e. -/
def P9_7 {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (x : ComparisonInput Ω O W) : Prop :=
  (x.passage 0).DivergingUnits → 0 < x.C 0 → x.C 0 < ∞ →
    ∃ a : ℝ≥0, 0 < a ∧ x.Rigid a

/-- The gap-elimination endpoint of the visit argument, separated for the
logical P9.7 assembly. This is an obligation, never an assumed model field.
from: L9.6, E9.9, U9.5a, E9.10, U9.5b, U9.5c, U9.5d, E9.11, U9.5e. -/
def P9_7_no_gap {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (x : ComparisonInput Ω O W) : Prop :=
  (x.passage 0).DivergingUnits → 0 < x.C 0 → x.C 0 < ∞ → x.C 0 ≤ x.c 0

/-- D9.1's order, attainment, and fixed-offset conversion obligations, kept
separate from gap elimination and never stored in ComparisonInput.
from: D9.1, L7.21, L9.4. -/
def P9_7_optima {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (x : ComparisonInput Ω O W) : Prop :=
  x.c 0 ≤ x.C 0 ∧ ∀ a : ℝ≥0, x.C 0 = a → x.c 0 = a → x.Rigid a

end CriticalFK.S18
