import CriticalFK.P1622Plan
import CriticalFK.P1629Normal

/-! P2067: the text of `P1622.Gap5` (good charts exist) with one more clause: the codes of the charts which occur are normal. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P2067
open I01 P701 P1621 P1622 P598

/-- **`P1622.Gap5` for normal codes**: almost every sample of a surface of any kind has a good chart whose block covers K and stays in W, for a set of marks of positive mass, and every code which occurs is
normal (`P1629.Normal`). -/
def ChartsNormal : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω),
  IsSurfaceBlocks κ x T F L → ∀ (K : Set ℂ) (W : Window), IsCompact K → K ⊆ points W → IsCompact (closure (points W)) →
    ∃ D : LocalChartType → Set (Ω × MosaicMarks), (∀ e, ((D e).Nonempty → P1629.Normal e.1) ∧ MeasurableSet (D e) ∧ ∀ p ∈ D e, Good .marks x K (points W) e p) ∧
      ∀ᵐ ω ∂x.primary.law, ∃ e, mosaicMarkLaw {u | (ω,u) ∈ D e} ≠ 0

theorem ChartsNormal.old (h : ChartsNormal) : P1622.Gap5 := by
  intro κ Ω _ _ x T F L hx K W hK hKW hW
  obtain ⟨D,h1,h2⟩ := h κ Ω x T F L hx K W hK hKW hW
  exact ⟨D,fun e => (h1 e).2,h2⟩

end CriticalFK.P2067
