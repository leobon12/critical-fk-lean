import CriticalFK.S20DefsPassageData

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace CriticalFK.S20

structure SparseSystem (Ω : Type*) [MeasurableSpace Ω] where
  tangents : TangentSystem Ω
  helpers : ℕ → (Ω × (Fin tangents.scales.moment → ℤ)) → ℤ →
    Fin tangents.scales.moment → HelperObservation tangents.scales.moment

def sparseLaw {Ω : Type*} [MeasurableSpace Ω] (S : SparseSystem Ω) (n m : ℕ) :
    Measure ((Ω × (Fin S.tangents.scales.moment → ℤ)) × ℕ) :=
  (liftedLaw S.tangents.scales S.tangents.mainExperiment n).prod
    (uniformOn (Finset.range m))

/-- All chosen times and filling positions precede the later independent grid
translation. The only new randomization here is the independent sparse phase. -/
def FiniteWitnessEvent {Ω : Type*} [MeasurableSpace Ω] (S : SparseSystem Ω)
    (n m omission : ℕ) (ε c C : ℝ) :
    Set ((Ω × (Fin S.tangents.scales.moment → ℤ)) × ℕ) :=
  let pars := S.tangents.scales
  let E := S.tangents.mainExperiment
  let s := shellScales pars (E.parameters n)
  let L := Real.log pars.shellRatio * m
  {z | ∃ good : Finset ℤ, good ⊆ probes pars (E.parameters n) m z.2 ∧
    ((probes pars (E.parameters n) m z.2 \ good).card : ℝ) ≤
      ε * (E.parameters n).N / L ∧
    ∃ (tags : ℤ → Fin pars.moment → S21.WitnessTag pars.moment)
      (q : ℤ → Fin pars.moment → ℤ),
      (∀ i ∈ good, ∀ a,
        ProbeWitness (E.path n z.1.1) (S.helpers n z.1 i a)
          s m omission L c C i (z.1.2 a) (tags i a) (q i a)) ∧
      (∀ i ∈ good, ∀ a b h,
        tags i a = .auxiliary b h → h.kind = .origin →
          |((S.helpers n z.1 i a).placement h).originOffset| ≤ ε * s.P i.toNat) ∧
      (∀ i ∈ good, ∀ a b mainA mainB hA hB,
        tags i a = .auxiliary mainA hA → tags i b = .auxiliary mainB hB →
        s.r i.toNat < |((z.1.2 a - z.1.2 b : ℤ) : ℝ)| →
        (S.helpers n z.1 i a).filling hA = (S.helpers n z.1 i b).filling hB →
        c * Real.exp (2 * L) * s.P i.toNat ≤
          cyclicSeparation ((S.helpers n z.1 i a).circumference hA)
            ((S.helpers n z.1 i a).position hA) ((S.helpers n z.1 i b).position hB))}

def residualTagCount (d probes : ℕ) : ℕ :=
  Fintype.card (S21.WitnessTag d) ^ (d * probes)

example (d : ℕ) : residualTagCount d 0 = 1 := by simp [residualTagCount]
example (S : SparseSystem Unit) (n : ℕ) : sparseLaw S n 0 = 0 := by
  simp [sparseLaw, uniformOn]

end CriticalFK.S20
