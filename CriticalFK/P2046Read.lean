import CriticalFK.P2046Defs
import CriticalFK.P1822Late2
import CriticalFK.P1822Glue
import CriticalFK.P1822Cell
import CriticalFK.P1822Side
import CriticalFK.P1824Area
import CriticalFK.P1772

/-! P2046: mode, tree and places of an entry are read from the marked input. The places are the sides of the late positive nodes (`P1822`),
here for one surface and without the condition `P1621.Used` on the code. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2046
open I01 P1856 P701
open P591 (placesOf)

section one
variable {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}

theorem cut_read (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hb : IsSurfaceBlocks κ x T F L) {c : FiniteChartCode}
    (hc : c.Separable) : ∃ G : SurfaceInput × MosaicMarks → ChartCut c, Measurable G ∧
      ∀ᵐ z ∂allChartMeasure x.primary c, L.cut c z = G (markedInput x z) := by
  have hp := P599.marked_of_surface κ x hb.1
  obtain ⟨A, mA, hA⟩ := P1468.Gap1_of h1 h3 κ c hc
  obtain ⟨B, mB, hB⟩ := P1469.Gap2_of h1 h3 κ c hc
  have hlim : ∀ᵐ z ∂allChartMeasure x.primary c, Tendsto (fun j => finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2) atTop
      (𝓝 ((fun q => (A (P599.treeMarks q), B (P599.treeMarks q)) : SurfaceInput × MosaicMarks → ChartCut c) (markedInput x z))) := by
    filter_upwards [hA Ω x.primary hp, hB Ω x.primary hp] with z q1 q2 using q1.prodMk_nhds q2
  have mG := (mA.comp P599.treeMarks_measurable).prodMk (mB.comp P599.treeMarks_measurable)
  exact ⟨_, mG, P599.Cut.cut_eq P967.cut_borel P551.BlockReadoutBorel_of hb c _ mG hlim⟩

/-- Is the node e below the caller a of the entry i? -/
theorem late_read (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hx : IsSurface κ x) (c : FiniteChartCode)
    (b : Fin c.blocks) (i : ℕ) (a e : S12.Address) : ∃ D : ChartView → Prop, Measurable D ∧
      ∀ᵐ s ∂allChartMeasure x.primary c, ∀ v : ChartView, P1621.treeOf v = P1822.pairAt x.primary s → (P1822.Late x c b i a s e ↔ D v) := by
  have hp := P599.marked_of_surface κ x hx
  have := (P589.surface_core κ x hx).1
  have := P599.Cut.markLaw_sfinite
  obtain ⟨ν, D, -, mD, hD, dx⟩ := P1471.trees h1 h3 κ
  have : SFinite (P1822.pairLaw x.primary) := by unfold P1822.pairLaw; infer_instance
  obtain ⟨Φ, hΦ, h⟩ := P1471.all_reader c mD hD (P1822.pairLaw x.primary) b i a e
  refine ⟨fun v => Φ (P1621.treeOf v) = true, (measurable_of_countable fun w : Bool => w = true).comp (hΦ.comp P1621.treeOf_measurable), ?_⟩
  filter_upwards [P1822.late_ae h1 h3 hx (dx Ω x.primary hp).2 (h _ (P1471.kind_of hp).basic.2.2.1)] with s hs v hv
  rw [hs, hv]

theorem cell_read (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hx : IsSurface κ x) (c : FiniteChartCode)
    (b : Fin c.blocks) (i : ℕ) (a : S12.Address) : ∀ᵐ s ∂allChartMeasure x.primary c,
    (spatialUpperLimit fun j => x.primary.placement s.1 j ''
      I01.refinedCell c b (x.primary.finite j s.1) (x.primary.scale j) s.2 (.inl (i,a))) =
    ⋂ n : ℕ, closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ P1822.Node (x.primary.limit s.1).tree e ∧ P1822.Late x c b i a s e},
      P1822.limitCell x s.1 e) := by
  have hp := P599.marked_of_surface κ x hx
  obtain ⟨ν, B, -, -, hB, dx⟩ := P1471.trees h1 h3 κ
  obtain ⟨-, -, hP, mf, -⟩ := (P1471.kind_of hp).basic
  have := P599.Cut.markLaw_sfinite
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (mf j)))
  refine (ae_restrict_iff' hS).2 ?_
  filter_upwards [P1471.knots_ae h1 h3 hp c (dx Ω x.primary hp).2 bound,
    Measure.quasiMeasurePreserving_fst.ae ((P1471.spot_ae h1 h3 hp).and (P1822.positive_kid h1 h3 (P1471.kind_of hp)))] with z a1 a2 hz
  exact P1822.cell_nodes a2.1 a2.2 (P1471.Knots.rope hB hP (a1 hz)) b i a

/-- Sphere without a chart, height, tree and marks. -/
def bareView (q : SurfaceInput × MosaicMarks) : ChartView := (((q.1.2.1.1.1.1,q.1.2.1.1.2,q.1.2.1.2),q.1.1),q.2)

theorem bareView_measurable : Measurable bareView := by unfold bareView; fun_prop

/-- **Places in the chart g of a caller below an entry.** -/
theorem place_read (h : Base) (hx : IsSurface κ x) (c : FiniteChartCode) (b : Fin c.blocks) (g : ReadChart) (i : ℕ) (a : S12.Address) :
    ∃ W : SurfaceInput × MosaicMarks → ℕ → Bool, Measurable W ∧
      ∀ᵐ s ∂allChartMeasure x.primary c, P1856.blockPlaces g x c b s (Encodable.encode (Sum.inl (i,a) : RefineCode)) = W (markedInput x s) := by
  obtain ⟨h1, h3, h2, hC, h9⟩ := h
  choose D mD hD using late_read h1 h3 hx c b i a
  have hN := P1822.nodeIsSide_of hC h9 (P1824.nodeHasSide h1 h3 h2 h9) κ Ω x hx
  refine ⟨fun q => P591.gaugeRead g (q.1.2.1.1.1,placesOf (P1822.leftBy D (bareView q))),
    (P591.gaugeRead_measurable g).comp (Measurable.prodMk (by fun_prop) ((P1822.leftBy_measurable mD).comp bareView_measurable)), ?_⟩
  have hN' := (P1621.charts_ac x c).ae_le (Measure.quasiMeasurePreserving_fst.ae hN)
  filter_upwards [ae_all_iff.2 hD, cell_read h1 h3 hx c b i a, hN'] with s a1 a2 a3
  have e : refineCode (Encodable.encode (Sum.inl (i,a) : RefineCode)) = .inl (i,a) := by
    unfold refineCode; rw [Encodable.encodek]; rfl
  have e1 : P1856.blockPlaces g x c b s (Encodable.encode (Sum.inl (i,a) : RefineCode)) =
      placesOf (spatialUpperLimit fun j => gaugePlacement g x s.1 j '' I01.refinedCell c b (x.primary.finite j s.1) (x.primary.scale j) s.2 (.inl (i,a))) := by
    funext l; unfold P1856.blockPlaces placesOf; rw [e] <;> rfl
  rw [e1, P591.gaugePlacement_image, P591.gaugeRead_eq, a2]
  change P591.gaugeRead g ((x.sphere s.1).1,_) = P591.gaugeRead g ((x.sphere s.1).1,_)
  refine congrArg (fun U => P591.gaugeRead g ((x.sphere s.1).1,placesOf U)) (iInter_congr fun n => ?_)
  have h4 : {e | n ≤ Encodable.encode e ∧ P1822.Node (x.primary.limit s.1).tree e ∧ P1822.Late x c b i a s e} =
      {e | n ≤ Encodable.encode e ∧ P1822.Node (bareView (markedInput x s)).1.2 e ∧ D e (bareView (markedInput x s))} := by
    ext e
    exact and_congr_right fun _ => and_congr_right fun _ => a1 e _ rfl
  rw [← h4]
  exact P1822.closure_union _ _ _ fun e he => a3 e he.2.1

end one

/-- **The look at an entry is read from the marked input.** -/
theorem look_read (h : Base) (C : Case) (e : ℕ) : ∃ R : MarkedReading → Look, Measurable R ∧
    ∀ᵐ s ∂allChartMeasure C.x.primary C.c, look e (C.sight s).1 = R (markedReading C.x C.T s) := by
  obtain ⟨G, mG, hG⟩ := cut_read h.1 h.2.1 C.blocks C.sep
  choose W mW hW using place_read h C.blocks.1 C.c C.b C.g e
  have mE := (P599.entryData_measurable C.c C.b).comp mG
  refine ⟨fun r => ((entryData C.c C.b (G r.1)).2.1 e,(entryData C.c C.b (G r.1)).2.2 e,fun a l =>
      decide (∃ i', ballUnion i' ⊆ P701.affineSphere C.z C.a '' ballUnion l ∧ W a r.1 i' = true)), ?_, ?_⟩
  · refine (((measurable_pi_apply e).comp mE.snd.fst).comp measurable_fst).prodMk
      ((((measurable_pi_apply e).comp mE.snd.snd).comp measurable_fst).prodMk (measurable_pi_iff.2 fun a => ?_))
    have h1 : Measurable fun r : MarkedReading => P1625.movedPlaces C.z C.a (fun _ => W a r.1) 0 :=
      (measurable_pi_apply 0).comp ((P1625.movedPlaces_measurable C.z C.a).comp (measurable_pi_iff.2 fun _ => (mW a).comp measurable_fst))
    exact h1
  · filter_upwards [hG, ae_all_iff.2 hW] with s a1 a2
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (entryData C.c C.b (C.L.cut C.c s)).2.1 e = _
      rw [a1]; rfl
    · change (entryData C.c C.b (C.L.cut C.c s)).2.2 e = _
      rw [a1]; rfl
    · funext a l
      change decide (∃ i', ballUnion i' ⊆ P701.affineSphere C.z C.a '' ballUnion l ∧
        P1856.blockPlaces C.g C.x C.c C.b s (Encodable.encode (Sum.inl (e,a) : RefineCode)) i' = true) = _
      rw [a2 a]; rfl

end CriticalFK.P2046
#print axioms CriticalFK.P2046.look_read
