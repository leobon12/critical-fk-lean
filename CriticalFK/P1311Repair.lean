import CriticalFK.P552Plan

/-! P1311: the clause which the extraction contract lacks. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1311
open I01

/-- `RingBalance` is the case of the whole ring. -/
theorem _root_.CriticalFK.I01.SliceBalance.ring {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} (h : SliceBalance p ω) :
    RingBalance p ω := by
  intro a ε hε
  filter_upwards [(h ε hε).2 a] with j hj e he side runs hr
  have h1 := hj e he side runs hr 0 runs.length (Nat.zero_le _) le_rfl
  rw [abs_sub_comm]
  simpa using h1

/-- `P552.Gap1` for extractions with balanced slices. -/
def Gap1_repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    IsMarkedPrimaryExtraction p → (∀ᵐ ω ∂p.law, SliceBalance p ω) →
    ∀ c : FiniteChartCode, c.Compilable → ∀ bound,
      ∀ᵐ z ∂limitChartMeasure p c bound, ∀ (b : Fin c.blocks) s t rev k,
        SlotRowQuery.transport s t rev k ∈ c.rows[b] →
        liminf (fun j => (branchValue p c z s t rev k j : ℝ) / p.scale j) atTop =
          (compiledRow c (.transport s t rev k)).compile.macroscopic (fun i => limitCoordinate p c z i)

theorem Gap1_of_contract (h : Gap1_repaired)
    (hs : ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
      ∀ᵐ ω ∂p.law, SliceBalance p ω) : P552.Gap1 :=
  fun Ω _ p hp => h Ω p hp (hs Ω p hp)

end CriticalFK.P1311
