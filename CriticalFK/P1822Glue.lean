import CriticalFK.P1822Read
import CriticalFK.P1822Gauge

/-! P1822: `P1621.Gap4` from the statements A, B and C (`LateRead`, `CellFromNodes`, `NodeIsSide`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1822
open I01 P701
open P591 (placesOf)

theorem closure_union {ι : Type} (S : Set ι) (A B : ι → Set ST1.Sphere) (h : ∀ e ∈ S, A e = closure (B e)) :
    closure (⋃ e ∈ S, A e) = closure (⋃ e ∈ S, B e) := by
  refine subset_antisymm (closure_minimal (iUnion₂_subset fun e he => ?_) isClosed_closure)
    (closure_mono (iUnion₂_mono fun e he => ?_))
  · rw [h e he]; exact closure_mono (subset_biUnion_of_mem (u := B) he)
  · rw [h e he]; exact subset_closure

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- At a good sample the reader gives the places of the limit of the refined cell. -/
theorem read_at {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} {a : S12.Address} {s : Ω × MosaicMarks}
    {D : S12.Address → ChartView → Prop} (hy : P705.GoodSample (x.sphere s.1).1)
    (hD : ∀ e, Late x c b i a s e ↔ D e (chartView x s))
    (hB : (spatialUpperLimit fun j => x.primary.placement s.1 j ''
        refinedCell c b (x.primary.finite j s.1) (x.primary.scale j) s.2 (.inl (i,a))) =
      ⋂ n : ℕ, closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ Node (x.primary.limit s.1).tree e ∧ Late x c b i a s e},
        limitCell x s.1 e))
    (hS : ∀ e, Node (x.primary.limit s.1).tree e →
      limitCell x s.1 e = closure (sidesOf (x.sphere s.1).1.1 (x.height s.1) (nodeArea (x.primary.limit s.1).tree e))) :
    placesOf (spatialUpperLimit fun j => gaugePlacement .marks x s.1 j ''
      refinedCell c b (x.primary.finite j s.1) (x.primary.scale j) s.2 (.inl (i,a))) =
      placesOf (leftBy D (chartView x s)) := by
  let g := gaugeMap .marks (x.sphere s.1).1
  rw [P591.gaugePlacement_image, hB]
  congr 1
  rw [image_iInter g.bijective]
  refine iInter_congr fun n => ?_
  have h1 : g '' closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ Node (x.primary.limit s.1).tree e ∧ Late x c b i a s e},
      limitCell x s.1 e) = closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ Node (x.primary.limit s.1).tree e ∧
        Late x c b i a s e}, g '' limitCell x s.1 e) := by
    rw [g.image_closure, image_iUnion₂]
  refine h1.trans ?_
  have h2 : {e | n ≤ Encodable.encode e ∧ Node (x.primary.limit s.1).tree e ∧ Late x c b i a s e} =
      {e | n ≤ Encodable.encode e ∧ Node (chartView x s).1.2 e ∧ D e (chartView x s)} := by
    ext e
    exact and_congr_right fun _ => and_congr_right fun _ => hD e
  rw [← h2]
  refine closure_union _ _ _ fun e he => ?_
  rw [hS e he.2.1, g.image_closure]
  exact congrArg closure (sides_gauge hy _ _).symm

end

/-- **`P1621.Gap4` from A, B and C.** -/
theorem pairCells_of (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hA : LateRead) (hB : CellFromNodes) (hS : NodeIsSide) :
    P1621.PairCells := by
  intro c hc b i a κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy hk
  choose D mD d1 d2 using fun e => hA c hc b i a e κ κ' Ω Ω' x y T T' F F' L N hx hy hk
  refine ⟨fun v => placesOf (leftBy D v),leftBy_measurable mD,?_,?_⟩
  · have h1 := (P1621.charts_ac x c).ae_le (Measure.quasiMeasurePreserving_fst.ae ((good_surface hC h9 hx.1).and (hS κ Ω x hx.1)))
    filter_upwards [ae_all_iff.2 d1,hB κ Ω x T F L hx c hc b i a,h1] with s h2 h3 h4
    exact read_at h4.1 h2 h3 h4.2
  · have h1 := (P1621.charts_ac y c).ae_le (Measure.quasiMeasurePreserving_fst.ae ((good_surface hC h9 hy.1).and (hS κ' Ω' y hy.1)))
    filter_upwards [ae_all_iff.2 d2,hB κ' Ω' y T' F' N hy c hc b i a,h1] with s h2 h3 h4
    exact read_at h4.1 h2 h3 h4.2

end CriticalFK.P1822
#print axioms CriticalFK.P1822.pairCells_of
