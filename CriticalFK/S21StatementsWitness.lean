import CriticalFK.S21DefsEvents
import CriticalFK.S08DefsSlots

noncomputable section
open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter
namespace CriticalFK.S21

/-- L11.1, pp.197–198: one witness for all assigned levels, simultaneously
for all labeled bases, before U is sampled. from: E10.1, L10.11, L10.12,
P10.13, L10.14, E11.1, E11.2. General observation-law interface: the actual
map-to-record reader is still owned by S20; its finite tangent input is explicit. -/
def SparseWitnessExtraction : Prop := ∀ (Ω : Type*) [MeasurableSpace Ω] (d : ℕ), 0 < d →
  ∀ (Q : ℕ → Measure Ω) (o : ℕ → Ω → WitnessObservation d)
    (a : ScaleSequence) (R h : ℕ) (aPlus bMinus C c : ℝ),
    a.Admissible → 2 ≤ R → a.exponent.a < aPlus → aPlus < bMinus →
    bMinus < a.exponent.b → 0 < C → 0 < c →
    (∀ n, IsProbabilityMeasure (Q n)) →
    TypicalFiniteTests Q o (a.scale R) aPlus bMinus C c h →
    ∃ K : ℕ → ℕ, ∃ η α : ℕ → ℝ,
      SlowStride (a.scale R) K ∧ UniformError η ∧ UniformError α ∧
      (∀ n, 0 < α n) ∧
      Tendsto (fun n =>
        ((Q n).prod (S20.uniformOn (Finset.range (K n))))
          {z | η n * (a.N n : ℝ) / ((a.scale R n).g * K n) <
            (failedProbes (o n z.1) (a.scale R n) aPlus bMinus
              (K n) h z.2 C c (α n) : ℝ)}) atTop (𝓝 0)

/-- L11.1, pp.197–198, on the actual S20 with-replacement bad-address lift.
from: SparseWitnessExtraction, E10.1, L10.11, L10.12, P10.13, L10.14.
The missing map-to-record specialization is the explicit finite-window input;
no growing-window or sparse-phase conclusion is assumed. -/
def L11_1 : Prop := ∀ (X : Type) [MeasurableSpace X] (d : ℕ), 0 < d →
  ∀ (P : ℕ → Measure X) (E : ℕ → Set X) (bad : ℕ → X → Finset ℤ)
    (o : ℕ → (X × (Fin d → ℤ)) → WitnessObservation d)
    (a : ScaleSequence) (R h : ℕ) (aPlus bMinus C c : ℝ),
    a.Admissible → 2 ≤ R → a.exponent.a < aPlus → aPlus < bMinus →
    bMinus < a.exponent.b → 0 < C → 0 < c →
    let Q := fun n => S20.badAddressLift (P n) (E n) (bad n) d
    (∀ n, IsProbabilityMeasure (Q n)) →
    (∀ n z, (o n z).base = z.2) →
    TypicalFiniteTests Q o (a.scale R) aPlus bMinus C c h →
    ∃ K : ℕ → ℕ, ∃ η α : ℕ → ℝ,
      SlowStride (a.scale R) K ∧ UniformError η ∧ UniformError α ∧
      (∀ n, 0 < α n) ∧
      Tendsto (fun n =>
        ((Q n).prod (S20.uniformOn (Finset.range (K n))))
          {z | η n * (a.N n : ℝ) / ((a.scale R n).g * K n) <
            (failedProbes (o n z.1) (a.scale R n) aPlus bMinus
              (K n) h z.2 C c (α n) : ℝ)}) atTop (𝓝 0)

/-- U11.1-Separation, p.198: cyclic ring transfer of the lifted original-label
clearance, including the seam. from: L10.11, L10.12, L10.14, E11.1, E11.2.
General deterministic interface to the owner's order-preserving ring chart;
time separation alone is deliberately not used as height separation. -/
def U11_1_Separation : Prop := ∀ (f : ℝ → ℝ) (a b p c D x y : ℝ),
  0 < c → 0 ≤ D → a ≤ x → x ≤ b → a ≤ y → y ≤ b →
  f a = 0 → f b = p → MonotoneOn f (Set.Icc a b) →
  (∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, c * |u - v| ≤ |f u - f v|) →
  D ≤ |x - y| → D ≤ x - a → D ≤ b - x → D ≤ y - a → D ≤ b - y →
  c * D ≤ min |f x - f y| (p - |f x - f y|)

/-- from: L3.2, L10.11, P10.13. Generic exact S08 incidence history;
localization at CP(i) follows by the displayed neighborhood clause. -/
def U11_1_Consumption : Prop := ∀ (n : ℕ) (frames : Fin (n + 1) → S08.SlotFrame)
    (moves : Fin n → S08.SlotInstruction),
    (∀ t, S08.applySlot (frames t.castSucc) (moves t) = some (frames t.succ)) →
    (∀ t, (frames t).Valid) → (∀ t, FreshOriginal (frames 0) (moves t)) →
    ∀ (side : F14.Side) (z : ℕ), z ∈ (frames 0).sideList side →
    (∀ t : Fin n,
      (∀ u : Fin (n + 1), u.val ≤ t.val → z ∈ (frames u).sideList side) →
      Consumes (frames t.succ) z (moves t) →
      let x : ℝ := ((frames 0).sideList side).length -
        ((frames 0).sideList side).idxOf z
      let w : Fin n → ℤ := fun k =>
        (((frames k.succ).sideList side).length : ℤ) -
          ((frames k.castSucc).sideList side).length
      F10.recordIn w x 1 ∧ ∀ y width : ℝ, |x - y| ≤ width →
        F10.recordIn w y (width + 1)) ∧
    (∀ t u : Fin (n + 1), t ≤ u → z ∉ (frames t).slots → z ∉ (frames u).slots)

/-- U11.1-Tags, p.198: finite residual choices have exponential cost in the
number of probes, with no freely chosen filling time. from: L10.11, L11.1,
E11.2. Exact positions are separate address entries. -/
def U11_1_Tags : Prop := ∀ (d : ℕ) (b : ℝ), 1 < b → ∃ C : ℝ, 0 < C ∧
  ∀ (N L : ℝ) (k : ℕ), 0 ≤ N → 0 < L → (k : ℝ) ≤ 2 + b * N / L →
    (Fintype.card (Fin (d * k) → WitnessTag d) : ℝ) ≤ Real.exp (C * (1 + N / L))

end CriticalFK.S21
