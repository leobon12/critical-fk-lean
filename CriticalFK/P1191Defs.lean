import CriticalFK.P1191Averages
import CriticalFK.P1300Chain
import CriticalFK.P564Plan

/-! P1191: the target and its two separate resampling operations, with the chart readers
as a parameter. `P1300.At.fixed` uses the repaired terminal ports and bridge ownership. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1191
open I01 P564

/-- The readers currently installed, including the unique-terminal-owner clause. -/
def currentRules : P1300.At.Rules :=
  ⟨MosaicPiece.inputs, MosaicPiece.ownedDarts, P1300.At.fixed.clause⟩

section Readers
variable (R : P1300.At.Rules) {Ω : Type} [MeasurableSpace Ω]
  (p : PrimaryData Ω) (c : FiniteChartCode)

def keptTapes (j : ℕ) (z : Ω × MosaicMarks) : Fin c.blocks → BlockSeeds := fun b =>
  P1300.At.actualBlockSeeds R c b (p.finite j z.1) (p.scale j) z.2

def entryHeader (j : ℕ) (z : Ω × MosaicMarks) : Header :=
  let rest := (outsideOf c (P1300.At.finiteChartCut R c
    (p.finite j z.1) (p.scale j) z.2)).2
  ((rest.1,rest.2.1),fun i => (entryAt p c j z i).map (·.disk.filling.1))

def conditional (bound j : ℕ) (k : RawChartKey c) : Measure (Ω × MosaicMarks) :=
  (P1300.At.finiteChartMeasure R p c bound j)[|{z | P1300.At.finiteKey R p c j z = k}]

def Along (bound : ℕ) (s : ChartScales) (a : ℕ → RawChartKey c) : Prop :=
  (∀ᶠ j in atTop,
    P1300.At.finiteChartMeasure R p c bound j {z | P1300.At.finiteKey R p c j z = a j} ≠ 0 ∧
      KeyTypical c (p.scale j) (a j)) ∧
    Tendsto (fun j => keyScales c (p.scale j) (a j)) atTop (𝓝 s)

/-- P564's entire-tape assertion, with only the chart definitions replaced by R. -/
def Fresh (bound : ℕ) (s : ChartScales) : Prop :=
  ∀ a, Along R p c bound s a → ∀ (I : Finset ℕ)
    (Φ : ℕ → (Fin c.blocks → BlockSeeds) × Header × (I → S08.Filling × Seeds) → ℝ) (B : ℝ),
    (∀ j, Measurable (Φ j)) → (∀ j e, |Φ j e| ≤ B) → Tendsto (fun j =>
      ∫ z, Φ j (keptTapes R p c j z,entryHeader R p c j z,fun i => tapeOfEntry p c j z i)
          ∂conditional R p c bound j (a j) -
        ∫ z, (∫ w, ∫ v, Φ j (w,entryHeader R p c j z,v)
            ∂freshDisks I (entryHeader R p c j z).2
          ∂blockTapesLaw c) ∂conditional R p c bound j (a j)) atTop (𝓝 0)

/-- Resample tapes only. The actual nuisance fillings remain fixed. -/
def Tapes (bound : ℕ) (s : ChartScales) : Prop :=
  ∀ a, Along R p c bound s a → ∀ (I : Finset ℕ)
    (Φ : ℕ → (Fin c.blocks → BlockSeeds) × Header × (I → S08.Filling × Seeds) → ℝ) (B : ℝ),
    (∀ j, Measurable (Φ j)) → (∀ j e, |Φ j e| ≤ B) → Tendsto (fun j =>
      ∫ z, Φ j (keptTapes R p c j z,entryHeader R p c j z,fun i => tapeOfEntry p c j z i)
          ∂conditional R p c bound j (a j) -
        ∫ z, tapeMean c I (Φ j) (entryHeader R p c j z,fun i => (tapeOfEntry p c j z i).1)
          ∂conditional R p c bound j (a j)) atTop (𝓝 0)

/-- Resample fillings only. This assertion has no private tape coordinates. -/
def Fillings (bound : ℕ) (s : ChartScales) : Prop :=
  ∀ a, Along R p c bound s a → ∀ (I : Finset ℕ)
    (Ψ : ℕ → Header × (I → S08.Filling) → ℝ) (B : ℝ),
    (∀ j, Measurable (Ψ j)) → (∀ j e, |Ψ j e| ≤ B) → Tendsto (fun j =>
      ∫ z, Ψ j (entryHeader R p c j z,fun i => (tapeOfEntry p c j z i).1)
          ∂conditional R p c bound j (a j) -
        ∫ z, ∫ d, Ψ j (entryHeader R p c j z,d)
          ∂fillingsLaw I (entryHeader R p c j z).2
          ∂conditional R p c bound j (a j)) atTop (𝓝 0)

end Readers

/-- Full-measure supported scales for a property at the corrected chart. -/
def Supported (R : P1300.At.Rules)
    (Q : ∀ {Ω : Type} [MeasurableSpace Ω], PrimaryData Ω → FiniteChartCode → ℕ →
      ChartScales → Prop) : Prop :=
  P1300.At.OnBlockCharts R fun p _ L c => ∀ bound, ∃ A : Set ChartScales,
    (∀ᵐ s ∂(P1300.At.limitChartMeasure R p c bound).map (fun z => (L.cut c z).1), s ∈ A) ∧
    ∀ s ∈ A, Q p c bound s

def FreshStatement (R : P1300.At.Rules) : Prop := Supported R (Fresh R)

def FreshTapesRepaired : Prop := FreshStatement P1300.At.fixed

/-- The parameterized statement at the current readers gives the original target, which asks for fair keys only. -/
theorem fresh_current (h : FreshStatement currentRules) : P564.Gap3 := fun Ω _ p F L hp c hc bound =>
  let ⟨A,hA,hF⟩ := h Ω p F L hp c hc bound
  ⟨A,hA,fun s hs a ha => hF s hs a ⟨ha.1.mono fun _ k => ⟨k.1,k.2.1⟩,ha.2⟩⟩

end CriticalFK.P1191
