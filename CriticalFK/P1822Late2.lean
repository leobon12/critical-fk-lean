import CriticalFK.P1822Gauge
import CriticalFK.P1471

/-! P1822: `LateRead` (A). Whether a caller lies below an entry is one Borel function of tree and marks for two surfaces. Uses the reader
`P1471.all_reader`, for the sum of the two laws of tree and marks. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1822
open I01 P1819

section one
variable {Ω : Type} [MeasurableSpace Ω]

/-- Tree and marks of a sample. -/
def pairAt (p : PrimaryData Ω) (z : Ω × MosaicMarks) : S12.PrimaryInput × MosaicMarks := ((p.limit z.1).tree,z.2)

/-- The law of tree and marks. -/
def pairLaw (p : PrimaryData Ω) : Measure (S12.PrimaryInput × MosaicMarks) := (p.law.prod mosaicMarkLaw).map (pairAt p)

theorem late_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) {c : FiniteChartCode} {B : Set S12.PrimaryInput} (hB : ∀ᵐ ω ∂x.primary.law, (x.primary.limit ω).tree ∈ B)
    {b : Fin c.blocks} {i : ℕ} {a e : S12.Address} {Φ : S12.PrimaryInput × MosaicMarks → Bool}
    (hΦ : ∀ᵐ v ∂pairLaw x.primary, ∀ y : ℕ → PalmSample, P1471.Knots c B x.primary.scale (y,v) →
      ((∀ᶠ j in atTop, Under c b i a (y j) (x.primary.scale j) v.2 e) ↔ Φ v = true)) :
    ∀ᵐ s ∂allChartMeasure x.primary c, Late x c b i a s e ↔ Φ (pairAt x.primary s) = true := by
  have hp := P599.marked_of_surface κ x hx
  obtain ⟨-,mt,-,mf,-⟩ := (P1471.kind_of hp).basic
  have mp : Measurable (pairAt x.primary) := (mt.comp measurable_fst).prodMk measurable_snd
  have h2 := ae_of_ae_map mp.aemeasurable hΦ
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (mf j)))
  refine (ae_restrict_iff' hS).2 ?_
  filter_upwards [P1471.knots_ae h1 h3 hp c hB bound,h2] with z a1 a2 hz
  exact a2 _ (a1 hz)

end one

/-- **(A)** -/
theorem lateRead (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : LateRead := by
  intro c hc b i a e κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy _
  have hp := P599.marked_of_surface κ x hx.1
  have hq := P599.marked_of_surface κ' y hy.1
  have := (P589.surface_core κ x hx.1).1
  have := (P589.surface_core κ' y hy.1).1
  have := P599.Cut.markLaw_sfinite
  obtain ⟨ν,D,-,mD,hD,dx⟩ := P1471.trees h1 h3 κ
  obtain ⟨ν',D',-,mD',hD',dy⟩ := P1471.trees h1 h3 κ'
  have : SFinite (pairLaw x.primary) := by unfold pairLaw; infer_instance
  have : SFinite (pairLaw y.primary) := by unfold pairLaw; infer_instance
  obtain ⟨Φ,hΦ,h⟩ := P1471.all_reader c (mD.union mD') (fun t ht => ht.elim (hD t) (hD' t)) (pairLaw x.primary + pairLaw y.primary) b i a e
  refine ⟨fun v => Φ (P1621.treeOf v) = true,?_,?_,?_⟩
  · exact (measurable_of_countable fun w : Bool => w = true).comp (hΦ.comp P1621.treeOf_measurable)
  · exact late_ae h1 h3 hx.1 ((dx Ω x.primary hp).2.mono fun ω h => .inl h)
      (ae_add_measure_iff.1 (h _ (P1471.kind_of hp).basic.2.2.1)).1
  · exact late_ae h1 h3 hy.1 ((dy Ω' y.primary hq).2.mono fun ω h => .inr h)
      (ae_add_measure_iff.1 (h _ (P1471.kind_of hq).basic.2.2.1)).2

end CriticalFK.P1822
#print axioms CriticalFK.P1822.lateRead
