import CriticalFK.P2126Defs

/-! P2164: `P2126.Gap1` is false as first stated. A disk which is kept whole (`.terminal a .start`) and inherits its
list shows its target in its interface, so the CODE of the chart restricts labels which are not in the key. The repair: the new labels are
free seeds, conditioned to give the code c again. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2164
open I01 P564 P1192 P2126

/-- Key of the pool of the caller a. -/
def poolAt (x : PalmSample) (a : S12.Address) : List ℕ := ((mosaicCaller x a).map (·.poolKey)).getD []

/-- The map with new seeds for the labels in S. -/
def relabel (x : PalmSample) (S : Finset (S12.Address × ℕ)) (r : S → ℝ) : PalmSample :=
  P1302.setTape x fun q => if h : ∃ e : S, q = (2,poolAt x e.1.1,e.1.2) then r h.choose else x.2.1.2 q

/-- New seeds which are no slot of `Barred`, and with which the code of the chart is c again. The second clause speaks only of the targets of
disks which are kept whole and inherit their list. -/
def Fits (c : FiniteChartCode) (S : Finset (S12.Address × ℕ)) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Set (S → ℝ) :=
  {r | (∀ e : S, r e ∈ freeSeeds c x e.1.1 e.1.2) ∧ finiteChartCode (relabel x S r) P c.key.requests m c.groups = c}

/-- Joint law of the labels in S and of the central coin, given everything else. -/
def jointLaw (c : FiniteChartCode) (S : Finset (S12.Address × ℕ)) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Measure ((S → ℝ) × Bool) :=
  (((Measure.pi fun _ : S => seedLaw)[|Fits c S x P m]).map fun r e => seedLabel x e.1.1 (r e)).prod fairCoin

/-- The corrected text of `P2126.freeMean`. -/
def freeMean (c : FiniteChartCode) (S : Finset (S12.Address × ℕ)) (f : (S → ℝ) × Bool → ℝ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℝ :=
  ∫ y, f y ∂jointLaw c S x P m

/-- The corrected text of `P2126.Gap1`. -/
def Gap1 : Prop := OnBlockCharts fun p _ _ c => Started c → ∀ (bound j : ℕ) (κ : RawChartKey c) (S : Finset (S12.Address × ℕ)),
  (∀ e ∈ S, Free c e) → ∀ f : (S → ℝ) × Bool → ℝ, Measurable f → (∀ y, |f y| ≤ 1) →
    Measurable (fun z : PalmSample × MosaicMarks => freeMean c S f z.1 (p.scale j) z.2) ∧
    |∫ z, f (fun e => poolLabel (p.finite j z.1) e.1.1 e.1.2,centralCoin (p.finite j z.1)) ∂givenKey p c bound j κ -
      ∫ z, freeMean c S f (p.finite j z.1) (p.scale j) z.2 ∂givenKey p c bound j κ| ≤
        2 * (givenKey p c bound j κ {z | ¬ ∀ e ∈ S, Born (p.finite j z.1) e.1}).toReal

end CriticalFK.P2164
