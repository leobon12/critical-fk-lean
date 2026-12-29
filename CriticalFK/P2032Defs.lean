import CriticalFK.P1899Rel
import CriticalFK.P873Outline
import CriticalFK.P1629

/-! P2032: repaired texts of `P1899.Gap5`, `Gap6`, `Gap7`. In `P1899.ChartsHave` the number m of the link has nothing to do with the chart, so the link need not know the node of a
caller whose remaining cell is a terminal of the chart. `Below m`: all callers which the chart names are among the first m addresses. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2032
open S15 I01 P701 P557 P1899
open P1602 hiding Full SliceAlike SharedSlices PooledShells

/-- Every request of the chart c follows one of the first m addresses of the tree. -/
def Below {Ω : Type} [MeasurableSpace Ω] (m : ℕ) (x : RawSurfaceData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) : Prop :=
  ∀ r ∈ mosaicRequests c.key.requests, ∃ a : S12.Address, Encodable.encode a < m ∧ P873.Follows x.primary z.1 r.address a

theorem Below.mono {Ω : Type} [MeasurableSpace Ω] {m n : ℕ} (hmn : m ≤ n) {x : RawSurfaceData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks} (h : Below m x c z) : Below n x c z :=
  fun r hr => let ⟨a, h1, h2⟩ := h r hr; ⟨a, h1.trans_le hmn, h2⟩

/-- `P1899.ChartsHave` for charts below the number m of the link. -/
def ChartsHave (S : ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'], GridCode → RawSurfaceData Ω → RawSurfaceData Ω' → BlockLimits Ω → BlockLimits Ω' →
    LocalChartType → (Ω × MosaicMarks) × (Ω' × MosaicMarks) → Prop) : Prop :=
  ForShells fun c i _ _ _ _ x y L N => ∀ (m : ℕ) Λ, P1622.Couples (ptLaw x) (ptLaw y) Λ → (∀ᵐ q ∂Λ, Linked c i m (ptInput x q.1) (ptInput y q.2)) →
    ∀ᵐ q ∂Λ, ∀ e, OneChart c x y e (ptChart q.1,ptChart q.2) → Below m x e.1 (ptChart q.1) → S c x y L N e (ptChart q.1,ptChart q.2)

/-- `P1899.Gap5`; new: the common chart is below m. -/
def Gap5 : Prop := ForShells fun c i _ _ _ _ x y _ _ =>
  ∀ (e : LocalChartType) (G : Set (_ × MosaicMarks)), (G.Nonempty → P1629.Normal e.1) → MeasurableSet G → (∀ p ∈ G, P598.Good .marks x (shellBandOf c) (points (shellInner c)) e p) →
    ∃ E : ℕ → Set (_ × MosaicMarks), (∀ m, MeasurableSet (E m) ∧ E m ⊆ G) ∧ (∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, p ∈ G → ∃ m, p ∈ E m) ∧
      ∀ m Γ, P1622.Couples (surfaceLaw .marks x) (surfaceLaw .marks y) Γ → (∀ᵐ r ∂Γ, Linked c i m (fieldInput x r.1) (fieldInput y r.2)) →
        ∃ Λ, P1622.Couples (ptLaw x) (ptLaw y) Λ ∧ Λ.map P1622.samples ≪ Γ ∧
          Γ.restrict {r | mosaicMarkLaw {u | (r.1.1,u) ∈ E m} ≠ 0} ≪ Λ.map P1622.samples ∧
          ∀ᵐ q ∂Λ, ∃ e', P1629.Normal e'.1 ∧ OneChart c x y e' (ptChart q.1,ptChart q.2) ∧ Below m x e'.1 (ptChart q.1)

/-- `P1899.Gap6` for charts below m. -/
def Gap6 : Prop := ChartsHave fun c x y _ _ e q =>
  ∀ r, pieceSet y e.1 e.2 q.2 r = affineSphere (shellShift c) (size c) ⁻¹' pieceSet x e.1 e.2 q.1 r ∧ pieceSet y e.1 e.2 q.2 r ⊆ pt '' closure (points innerWindow)

/-- `P1899.Gap7` for charts below m. -/
def Gap7 : Prop := ChartsHave fun _ _ _ L N e q => SameNames L N e.1 e.2 q

end CriticalFK.P2032
