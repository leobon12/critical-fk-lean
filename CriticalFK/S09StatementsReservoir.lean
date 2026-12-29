import CriticalFK.S09DefsReservoir

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.S09

/-- U5.18a, p.83: the base ring Riemann sum, for arbitrary probability
observation kernels with the compact sequential pair limit. Taking the
kernels to be the JOINT paths/volumes/phase readout gives the printed result.
from: P3_1, E3_1, E5_1, L5_10, P5_17. -/
def U5_18a : Prop :=
  ∀ (E : Type) [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (Q : ℕ → ℕ → ℕ → Measure E) (K : ℝ → Measure E),
    (∀ n k l, IsProbabilityMeasure (Q n k l)) →
    (∀ s > 0, IsProbabilityMeasure (K s)) → Measurable K →
    (∀ (k l : ℕ → ℕ) (s : ℝ), 0 < s →
      Tendsto (fun n => k n / S03.B n) atTop (𝓝 s) →
      Tendsto (fun n => l n / S03.B n) atTop (𝓝 s) →
      FiniteWeakly (fun n => Q n (k n) (l n)) (K s)) →
    ∀ a b, 0 < a → a < b → FiniteWeakly (baseMixture a b Q) (perimeterMixture a b K)

/-- Exact outside-kernel identity, including n=0 and impossible residuals.
from: L3_2 (fresh filling), elementary kernel integration. -/
def ReservoirIdentity : Prop :=
  ∀ (O : Type) [MeasurableSpace O] (ρ : Measure O) [IsFiniteMeasure ρ]
    (p N : O → ℕ), Measurable p → Measurable N → ∀ n : ℕ,
      (exactVolumeIntensity (outsideFillings ρ p) (outsideTotal N) n).map Prod.fst =
        ρ.withDensity (outsideDensity n p N)

/-- Uniform parity local limit after integrating the fresh filling. Negative
and zero residual area are retained and have limiting density zero.
from: L3_6, E3_8. -/
def ReservoirLocalLimit : Prop :=
  ∀ ulo uhi : ℝ, 0 < ulo → ulo < uhi →
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ p out : ℕ,
      ulo ≤ p / S03.B n → p / S03.B n ≤ uhi → out % 2 = p % 2 →
      |(n : ℝ) * S03.volumeMass p (2 * (n : ℤ) - out) -
        S03.d (p / S03.B n) (1 - (out : ℝ) / (2 * n))| < ε) ∧
    (∀ u v, ulo ≤ u → u ≤ uhi →
      0 ≤ S03.d u v ∧ S03.d u v ≤ 4 * Real.exp (-2) / ulo ^ 2) ∧
    ContinuousOn (fun uv : ℝ × ℝ => S03.d uv.1 (1 - uv.2)) (Icc ulo uhi ×ˢ Ici 0)

/-- Simultaneous ancestor substitution: no ancestor total is put in the
outside sigma algebra. The same residual replaces every containing probe.
from: L3_2, ReservoirIdentity. -/
def ReservoirSubstitution : Prop :=
  ∀ (O : Type) [MeasurableSpace O] (ρ : Measure O) [IsFiniteMeasure ρ]
    (p N : O → ℕ), Measurable p → Measurable N →
    ∀ (n J : ℕ), 0 < n → ∀ (contains : Fin J → Bool) (a : O → Fin J → ℝ),
    Measurable a → ∀ F : O × (Fin J → ℝ) → ℝ≥0∞, Measurable F →
      (∫⁻ x, exactVolumeMultiplier (outsideTotal N) n x *
        F (x.1, fun j => a x.1 j + if contains j then
          (S03.diskVolume x.2.2 : ℝ) / (2 * n) else 0) ∂outsideFillings ρ p) =
      ∫⁻ o, outsideDensity n p N o *
        F (o, substituteAncestorMass contains (a o) ((N o : ℝ) / (2 * n))) ∂ρ

/-- U5.18b, pp.83–84: the fresh-reservoir identity, uniformly bounded parity
LLT, and simultaneous ancestor substitution. Repair R7 is explicit.
from: L3_2, L3_6, E3_8, L5_10, L5_11, P5_17. -/
def U5_18b : Prop := ReservoirIdentity ∧ ReservoirLocalLimit ∧ ReservoirSubstitution

/-- U5.18c density calculation, p.84: scale disintegration rather than an
arbitrary conditional probability at total area one.
from: U5_18b, P5_9, P3_1. -/
def ScaleDensityIdentity : Prop :=
  ∀ s u a : ℝ, 0 < s → 0 < u →
    s ^ (-2 : ℤ) * S03.d (u / s) (s ^ (-2 : ℤ) - a) =
      S03.d u (1 - s ^ 2 * a)

/-- The actual change-of-variables identity underlying the prescribed
area-one version; valid for arbitrary measurable outside data and success
sets. C=1/(2π²), and C/2 is the area-disintegration Jacobian.
from: ScaleDensityIdentity, P5_9. -/
def ScaleDisintegration : Prop :=
  ∀ (O : Type) [MeasurableSpace O] (ρ : Measure O) [IsFiniteMeasure ρ]
    (a u : O → ℝ), Measurable a → Measurable u →
    (∀ o, 0 ≤ a o ∧ 0 < u o) →
    let C : ℝ := 1 / (2 * Real.pi ^ 2)
    ((ρ.prod volume).withDensity (fun x : O × ℝ =>
      ENNReal.ofReal ((C / 2) * (a x.1 + x.2) ^ 2 * S03.d (u x.1) x.2))).map
        (fun x => (x.1, 1 / Real.sqrt (a x.1 + x.2))) =
      (ρ.prod volume).withDensity (fun x : O × ℝ =>
        if 0 < x.2 then ENNReal.ofReal
          (C * x.2 ^ (-5 : ℤ) * S03.d (x.2 * u x.1) (1 - x.2 ^ 2 * a x.1)) else 0)

/-- U5.18c, p.84. from: ScaleDensityIdentity, ScaleDisintegration, P5_9. -/
def U5_18c : Prop := ScaleDensityIdentity ∧ ScaleDisintegration

end CriticalFK.S09
