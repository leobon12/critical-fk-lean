import CriticalFK.S18DefsData
import CriticalFK.S16DefsLocality
import Mathlib.Probability.Kernel.Composition.Prod

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S18

/-- U9.4a, p.162. Finite nested safe caps, uniformly cheap terminal joins,
a bounded chamber connection, and local determination retain positive mass.
The enclosing O-disk is required to lie in the owner field buffer; localRead
reads BOTH fields there. This is a model-facing schema.
from: E9.5, L8.8, P8.7, L2.10. -/
def U9_4a {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {O : Window} (μ : Measure Ω) (d : Ω → P02.Distance O)
    (q : Fin 2 → Ω → O) (shortcut : Set Ω) (u : ℝ)
    (rectangle ambient : Set O) (fields : Ω → PlaneField × S10.AuxiliaryField)
    (buffer : ℕ → Window) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ (n bins : ℕ) (K p : ℝ)
    (cap safe : Fin bins → Fin 2 → Set O) (V S : Fin bins → Set O)
    (event : Fin bins → Set Ω),
    let determined : Set Ω := {ω | ∃ wall side,
      S16.WholeWallAround (fields ω) (Subtype.val '' ambient) (buffer n) wall side}
    0 < K ∧ 0 < p ∧
    (∀ b, IsOpen (V b) ∧ IsOpen (S b) ∧ rectangle ⊆ V b ∧
      IsCompact (closure (V b)) ∧ closure (V b) ⊆ S b ∧
      IsCompact (closure (S b)) ∧ closure (S b) ⊆ ambient) ∧
    (∀ b j, IsOpen (cap b j) ∧ IsOpen (safe b j) ∧
      IsCompact (closure (safe b j)) ∧ closure (safe b j) ⊆ cap b j ∧
      closure (cap b j) ⊆ V b) ∧
    (∀ b, Disjoint (closure (cap b 0)) (closure (cap b 1))) ∧
    ENNReal.ofReal p ≤ μ (⋃ b, event b) ∧
    (∀ b, MeasurableSet (event b) ∧ event b ⊆ shortcut ∩ determined ∧
      ∃ localEvent : Set (S15.LocalPair (buffer n)), MeasurableSet localEvent ∧
        event b = (fun ω => S16.localFields (buffer n) (fields ω)) ⁻¹' localEvent ∩ determined) ∧
    ∀ b ω, ω ∈ event b →
      (∀ j, q j ω ∈ safe b j ∧ ∀ z ∈ safe b j,
        P02.internalDistance (d ω) (cap b j) z (q j ω) ≤ ENNReal.ofReal (e * u)) ∧
      P02.internalDistance (d ω) (V b) (q 0 ω) (q 1 ω) ≤ ENNReal.ofReal (K * u)

/-- U9.4b, pp.162–163. Quantitative conditional amplification: p₂ is chosen
BEFORE the compartment count and inner offset. The conditional joint law is
the product of the supplied local kernels, on good exterior backgrounds.
The statement includes the uniform lower bound; it does not assume it.
from: U9.4a, L7.21, L8.8, P8.1, X-GFF-Markov, X-Cameron-Martin. -/
def U9_4b {H Z : Type} [MeasurableSpace H] [MeasurableSpace Z]
    [StandardBorelSpace H] [StandardBorelSpace Z]
    (exterior : ℕ → ℕ → Measure H)
    (trial : (M m : ℕ) → Fin M → Kernel H Z)
    (good : ℝ → (M m : ℕ) → Fin M → Set H)
    (success : (M m : ℕ) → Fin M → Set Z)
    (joint : (M m : ℕ) → Kernel H (Fin M → Z)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ (p₂ cutoff : ℝ), 0 < p₂ ∧ p₂ ≤ 1 ∧ 0 < cutoff ∧
      ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M ≥ M₀,
      ε / 2 + (1 - p₂) ^ (M / 2) ≤ ε ∧ ∀ m : ℕ,
      ENNReal.ofReal (1 - ε / 2) ≤ exterior M m
        {h | M / 2 ≤ (Finset.univ.filter (fun j => h ∈ good cutoff M m j)).card} ∧
      (∀ j, ∀ᵐ h ∂exterior M m, h ∈ good cutoff M m j →
        ENNReal.ofReal p₂ ≤ trial M m j h (success M m j)) ∧
      (∀ᵐ h ∂exterior M m, joint M m h =
        Measure.pi (fun j => trial M m j h)) ∧
      (exterior M m).bind (joint M m)
        {z | ∀ j, z j ∉ success M m j} ≤ ENNReal.ofReal ε

/-- E9.7, p.163. An old geodesic hitting the hole pays two disjoint outer
charges in addition to the independent first-hit infima. The four times are
first attachment, first hole, last hole, last attachment; equality is allowed.
from: L2.10, E9.4. -/
def E9_7 : Prop :=
  ∀ (L l₀ l₁ a w t₀ t₁ t₂ t₃ : ℝ),
    0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₃ → t₃ ≤ L →
    l₀ ≤ t₀ → l₁ ≤ L - t₃ → a * w ≤ t₁ - t₀ → a * w ≤ t₃ - t₂ →
    l₀ + l₁ + 2 * a * w ≤ L

/-- U9.4c, pp.164–165. Two separated prescribed access arcs in the actual
twice-punctured disk, followed by smooth plateau construction. Merely assuming
the available region is connected would be insufficient.
from: U9.4a, E9.7, L2.10, X-DG-topology. -/
def U9_4c : Prop :=
  (∀ (r R : ℝ) (z : ℂ) (x q : Fin 2 → ℂ), 0 < r → 0 < R →
    Metric.closedBall z R ⊆ Metric.ball (0 : ℂ) 2 →
    Disjoint (Metric.closedBall z R) (Metric.closedBall (0 : ℂ) r) →
    (∀ j, ‖x j‖ = 2 ∧ dist (q j) z = R) → x 0 ≠ x 1 → q 0 ≠ q 1 →
    ∃ γ : Fin 2 → C(unitInterval, ℂ),
      (∀ j, γ j 0 = x j ∧ γ j 1 = q j ∧ Function.Injective (γ j) ∧
        ∀ t : unitInterval, 0 < t → t < 1 →
          γ j t ∈ Metric.ball (0 : ℂ) 2 \ 
            (Metric.closedBall (0 : ℂ) r ∪ Metric.closedBall z R)) ∧
      Disjoint (range (γ 0)) (range (γ 1))) ∧
  (∀ (n : ℕ) (K : Fin n → Set ℂ) (V : Fin n → Set ℂ) (b : Fin n → ℝ),
    (∀ j, IsCompact (K j) ∧ IsOpen (V j) ∧ K j ⊆ V j) →
    (∀ i j, i ≠ j → Disjoint (V i) (V j)) →
    ∃ f : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ ⋃ j, V j ∧ ∀ j z, z ∈ K j → f z = b j)

/-- U9.4d, pp.164,166. Affordable tube transits in BOTH directions meet
a point cheaply joined to the corresponding preserved terminal. The cutoff
works uniformly for all transits, including encounters approaching χ=0.
from: U9.4c, L2.10, X-DG-metric, X-DG-topology. -/
def U9_4d {O : Window} (modified : ℝ → P02.Distance O)
    (tube : Fin 2 → Set O) (outer terminal : Fin 2 → Set O)
    (core : Fin 2 → Set O) (stop : Fin 2 → Fin 2 → O)
    (q : Fin 2 → O) (disk : Set O) (e B₀ : ℝ) : Prop :=
  ∃ J₀ : ℝ, 0 ≤ J₀ ∧ ∀ J ≥ J₀, ∀ j : Fin 2,
    P02.internalDistance (modified J) (core j) (stop j 0) (stop j 1) ≤ ENNReal.ofReal e ∧
    ∀ γ : C(unitInterval, O), range γ ⊆ tube j →
    ((γ 0 ∈ outer j ∧ γ 1 ∈ terminal j) ∨
      (γ 1 ∈ outer j ∧ γ 0 ∈ terminal j)) →
    P02.curveLength (modified J) γ ≤ ENNReal.ofReal B₀ →
      ∃ t : unitInterval,
        P02.internalDistance (modified J) disk (γ t) (q j) ≤ ENNReal.ofReal (2 * e)

/-- E9.8, p.166. The competitor has two exterior pieces, a chamber piece,
and AT MOST twelve joins. All costs refer to actual concatenatable paths.
from: E9.7, E9.6, U9.4d, L8.8. -/
def E9_8 : Prop :=
  ∀ {O : Window} (d : P02.Distance O) (V : Set O) (v : Fin 16 → O)
    (l₀ l₁ K u e L : ℝ),
    P02.internalDistance d V (v 0) (v 1) ≤ ENNReal.ofReal l₀ →
    P02.internalDistance d V (v 14) (v 15) ≤ ENNReal.ofReal l₁ →
    P02.internalDistance d V (v 7) (v 8) ≤ ENNReal.ofReal (K * u) →
    (∀ j : Fin 15, j ≠ 0 → j ≠ 7 → j ≠ 14 →
      P02.internalDistance d V (v j.castSucc) (v j.succ) ≤ ENNReal.ofReal e) →
    P02.IsLocalLengthMetric d → 0 ≤ l₀ → 0 ≤ l₁ → 0 ≤ K → 0 ≤ u → 0 ≤ e →
    l₀ + l₁ + K * u + 12 * e < L →
    P02.internalDistance d V (v 0) (v 15) ≤
      ENNReal.ofReal (l₀ + l₁ + K * u + 12 * e) ∧
    P02.internalDistance d V (v 0) (v 15) < ENNReal.ofReal L

/-- U9.4e, pp.166–167. The strict-gain algebra after the finite four-region
itinerary: the coefficient is 6C, and positive lower factor c is unnecessary.
from: E9.8, U9.4c, U9.4d, E9.5, L9.4, P8.9. -/
def U9_4e : Prop :=
  ∀ C c₁ a' e u d t F : ℝ,
    0 < C → 0 ≤ c₁ → c₁ < C → 0 < a' → 0 < u → 0 ≤ e →
    e ≤ a' / 4 → e < (C - c₁) * a' / (12 * C) →
    a' * u ≤ d → d - 2 * e * u ≤ t → F ≤ c₁ * d + 4 * C * e * u →
    a' * u / 2 ≤ t ∧
      (C - c₁) * a' * u / 2 < C * t - F

/-- L9.6-effect, pp.163–167. Full finite-recipe effect, including the joint
retention and every modified minimizing path. This schema is evaluated at the
actual successful-shell input, not universally at arbitrary invented laws.
from: E9.5, E9.6, E9.7, U9.4c, U9.4d, E9.8, U9.4e, L8.8, P8.9, L9.4. -/
def L9_6_effect {Ω I X : Type} [MeasurableSpace Ω] [MeasurableSpace I]
    [MeasurableSpace X] [StandardBorelSpace Ω] [StandardBorelSpace I]
    [StandardBorelSpace X] {O : Window} {W : ℕ → Type}
    (x : ModificationInput Ω I X O W) (m : ℕ) (K e a' : ℝ)
    {n : ℕ} (recipes : Fin n → Recipe) (δ : ℝ) : Prop :=
    ∀ s : S15.Shell, 0 < s.radius →
      ∀ (V : Set O) (p₀ p₁ : O), IsOpen V →
      (∀ z : O, z.1 ∈ S15.enlargedDisk x.geometry s → z ∈ V) →
      p₀.1 ∉ S15.enlargedDisk x.geometry s → p₁.1 ∉ S15.enlargedDisk x.geometry s →
      ∃ (choose : Ω → Fin n) (T : Kernel Ω Ω), Measurable choose ∧ IsMarkovKernel T ∧
        ∀ᵐ ω ∂x.law, ω ∈ x.successful s →
        (∃ (L : ℝ) (γ : C(ℝ, O)), ArcGeodesic (x.metric ω) V p₀ p₁ L γ ∧
          ∃ t ∈ Icc 0 L, (γ t).1 ∈ S15.shellHole x.geometry s) →
        ∀ᵐ ω' ∂T ω,
          x.field ω' = x.field ω + regular O ((recipes (choose ω)).placed s) ∧
          (x.inner s ω', x.exterior s ω') = (x.inner s ω, x.exterior s ω) ∧
          ∀ (U : Set O) (L' : ℝ) (γ' : C(ℝ, O)), IsOpen U →
            (∀ z : O, z.1 ∈ S15.enlargedDisk x.geometry s → z ∈ U) →
            ArcGeodesic (x.metric ω') V p₀ p₁ L' γ' →
            (∃ K' : Set O, IsCompact K' ∧ K' ⊆ U ∧ range γ' ⊆ K') →
            ∃ s' t' : ℝ, GainInterval x.passage ω' U
              {z | z.1 ∈ S15.enlargedDisk x.geometry s} γ' L' x.C δ
              (weight x.ξ (s.label + m))
              ((K + 12 * e) * weight x.ξ (s.label + m)) a' s' t'

/-- L9.6, pp.163–167. A finite supported list and one positive saving
constant force the stated effect on every modified minimizing path.
from: E9.5, E9.6, E9.7, U9.4c, U9.4d, E9.8, U9.4e, L9_6_effect,
L8.8, P8.9, L9.4. -/
def L9_6 {Ω I X : Type} [MeasurableSpace Ω] [MeasurableSpace I]
    [MeasurableSpace X] [StandardBorelSpace Ω] [StandardBorelSpace I]
    [StandardBorelSpace X] {O : Window} {W : ℕ → Type}
    (x : ModificationInput Ω I X O W) (m : ℕ) (K e a' : ℝ) : Prop :=
  ∃ (n : ℕ) (recipes : Fin n → Recipe) (δ : ℝ), 0 < n ∧ 0 < δ ∧
    (∀ a, (recipes a).Supported
      (Metric.closedBall 0 (x.geometry.inner - x.geometry.clearance)) (Metric.ball 0 2)) ∧
    L9_6_effect x m K e a' recipes δ

end CriticalFK.S18
