import CriticalFK.P1621Readers
import CriticalFK.P701FieldsLaw
import CriticalFK.P560Plan
import CriticalFK.P967Disks

/-! P1621: readers for TWO given surfaces (`PairReaders`). This is all that the plan of P701 uses of `UniversalView`
(`P1621Use.lean`). A Borel function may now depend on the two surfaces, so null sets do no harm. A pair with a surface of random
size and one of exact size is split by the height, which is 0 for exact sizes only (`both_mixed`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1621
open I01 P701
open P591 (placesOf uncovered)
open P599 (FlagSets)

/-- One system of Borel readers for any two given surfaces with blocks. -/
def PairReaders : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders) (L : BlockLimits Ω) (N : BlockLimits Ω'),
    IsSurfaceBlocks κ x T F L → IsSurfaceBlocks κ' y T' F' N →
    ∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N

theorem pairs_of_universal (h : UniversalReaders) : PairReaders := by
  obtain ⟨V,hV,h⟩ := h
  exact fun κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy => ⟨V,hV,h κ Ω x T F L hx,h κ' Ω' y T' F' N hy⟩

section Both
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- One Borel function f of the view has the property p for x and q for y. -/
def Both (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (μ : Measure (Ω × MosaicMarks)) (ν : Measure (Ω' × MosaicMarks))
    {β : Type} [MeasurableSpace β] (p : Ω × MosaicMarks → β → Prop) (q : Ω' × MosaicMarks → β → Prop) : Prop :=
  ∃ f : ChartView → β, Measurable f ∧ (∀ᵐ s ∂μ, p s (f (chartView x s))) ∧ ∀ᵐ s ∂ν, q s (f (chartView y s))

/-- The height of a view. -/
def heightOf (v : ChartView) : ℝ := v.1.1.2.2

theorem heightOf_measurable : Measurable heightOf := measurable_fst.fst.snd.snd

theorem height_free (hC : S02.CLE4SphereLaw) {x : RawSurfaceData Ω} (hx : IsSurface .free x) :
    ∀ᵐ ω ∂x.primary.law, x.height ω ≠ 0 := by
  obtain ⟨hm,h1,-⟩ := target_law hC hx
  have h2 : ∀ᵐ r ∂heightLaw .free, r ≠ 0 := by
    have : NullSingletonClass (gaussianReal (0 : ℝ) 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := gaussianReal (0 : ℝ) 1) 0)
  have h3 : ∀ᵐ p ∂sphereLoops.prod (heightLaw .free), p.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae h2
  exact ae_of_ae_map hm.aemeasurable (h1.ae_le h3)

theorem height_unit {n : ℕ → ℕ} {x : RawSurfaceData Ω} (hx : IsSurface (.unit n) x) :
    ∀ᵐ ω ∂x.primary.law, x.height ω = 0 := hx.2.2.2.2.1

theorem Both.symm {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {μ ν} {β : Type} [MeasurableSpace β]
    {p : Ω × MosaicMarks → β → Prop} {q : Ω' × MosaicMarks → β → Prop} (h : Both x y μ ν p q) : Both y x ν μ q p :=
  let ⟨f,hf,h1,h2⟩ := h
  ⟨f,hf,h2,h1⟩

/-- **Random size next to exact size**: each surface may have its own function. -/
theorem both_mixed (hC : S02.CLE4SphereLaw) {n : ℕ → ℕ} {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}
    (hx : IsSurface .free x) (hy : IsSurface (.unit n) y) {μ ν} (hμ : μ ≪ x.primary.law.prod mosaicMarkLaw)
    (hν : ν ≪ y.primary.law.prod mosaicMarkLaw) {β : Type} [MeasurableSpace β]
    {p : Ω × MosaicMarks → β → Prop} {q : Ω' × MosaicMarks → β → Prop} (h1 : Both x x μ μ p p) (h2 : Both y y ν ν q q) :
    Both x y μ ν p q := by
  have := P599.Cut.markLaw_sfinite
  obtain ⟨f,hf,f1,-⟩ := h1
  obtain ⟨g,hg,g1,-⟩ := h2
  refine ⟨fun v => if heightOf v = 0 then g v else f v,
    Measurable.ite (heightOf_measurable (measurableSet_singleton 0)) hg hf,?_,?_⟩
  · filter_upwards [f1,hμ.ae_le (Measure.quasiMeasurePreserving_fst.ae (height_free hC hx))] with s h3 h4
    have : heightOf (chartView x s) ≠ 0 := h4
    simpa only [this,ite_false] using h3
  · filter_upwards [g1,hν.ae_le (Measure.quasiMeasurePreserving_fst.ae (height_unit hy))] with s h3 h4
    have : heightOf (chartView y s) = 0 := h4
    simpa only [this,ite_true] using h3

end Both

/-- Both of random size, or both of exact sizes. -/
def Alike : SurfaceKind → SurfaceKind → Prop
  | .free, .free | .unit _, .unit _ => True
  | _, _ => False

/-- A statement about a chart and one surface with blocks: the measure and the property which are read. -/
structure Reading (β : Type) (c : FiniteChartCode) where
  measure : ∀ {Ω : Type} [MeasurableSpace Ω], RawSurfaceData Ω → Measure (Ω × MosaicMarks)
  holds : ∀ {Ω : Type} [MeasurableSpace Ω], RawSurfaceData Ω → BlockLimits Ω → Ω × MosaicMarks → β → Prop
  ac : ∀ {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω), measure x ≪ x.primary.law.prod mosaicMarkLaw

/-- One Borel function of the view for two surfaces whose kinds are related by R. -/
def ReadBy (R : SurfaceKind → SurfaceKind → Prop) {β : Type} [MeasurableSpace β] {c : FiniteChartCode} (P : Reading β c) : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders) (L : BlockLimits Ω) (N : BlockLimits Ω'),
    IsSurfaceBlocks κ x T F L → IsSurfaceBlocks κ' y T' F' N → R κ κ' →
    Both x y (P.measure x) (P.measure y) (P.holds x L) (P.holds y N)

/-- **It is enough to compare surfaces of like kinds.** -/
theorem readBy_all (hC : S02.CLE4SphereLaw) {β : Type} [MeasurableSpace β] {c : FiniteChartCode} {P : Reading β c}
    (h : ReadBy Alike P) : ReadBy (fun _ _ => True) P := by
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy _
  cases κ with
  | free => cases κ' with
    | free => exact h _ _ Ω Ω' x y T T' F F' L N hx hy trivial
    | unit n =>
      exact both_mixed (p := P.holds x L) (q := P.holds y N) hC hx.1 hy.1 (P.ac x) (P.ac y)
        (h _ _ Ω Ω x x T T F F L L hx hx trivial) (h _ _ Ω' Ω' y y T' T' F' F' N N hy hy trivial)
  | unit n => cases κ' with
    | free =>
      exact (both_mixed (p := P.holds y N) (q := P.holds x L) hC hy.1 hx.1 (P.ac y) (P.ac x)
        (h _ _ Ω' Ω' y y T' T' F' F' N N hy hy trivial) (h _ _ Ω Ω x x T T F F L L hx hx trivial)).symm
    | unit n' => exact h _ _ Ω Ω' x y T T' F F' L N hx hy trivial

/-! The readings. -/

theorem charts_ac {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) :
    allChartMeasure x.primary c ≪ x.primary.law.prod mosaicMarkLaw := Measure.absolutelyContinuous_of_le Measure.restrict_le_self

/-- The axes of the limit cut. -/
def axesReading (c : FiniteChartCode) : Reading ChartScales c where
  measure x := allChartMeasure x.primary c
  holds _ L s v := (L.cut c s).1 = v
  ac x := charts_ac x c

/-- The chart is stable. -/
def eventReading (c : FiniteChartCode) : Reading Prop c where
  measure x := x.primary.law.prod mosaicMarkLaw
  holds x _ s v := s ∈ (⋃ bound, stableChartEvent x.primary c bound) ↔ v
  ac _ := Measure.AbsolutelyContinuous.rfl

/-- The places, in the chart `marks`, of the limit of the finite sets A. -/
def placeReading (c : FiniteChartCode) (A : FlagSets) : Reading (ℕ → Bool) c where
  measure x := allChartMeasure x.primary c
  holds x _ s v := placesOf (spatialUpperLimit fun j => gaugePlacement .marks x s.1 j ''
    A (x.primary.finite j s.1) (x.primary.scale j) s.2) = v
  ac x := charts_ac x c

/-- The limit tree and the axes give the whole cut, by one Borel function for two surfaces. -/
def PairRest : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders) (L : BlockLimits Ω)
    (N : BlockLimits Ω'), IsSurfaceBlocks κ x T F L → IsSurfaceBlocks κ' y T' F' N →
    ∃ g : ChartInput → ChartCut c, Measurable g ∧
      (∀ᵐ s ∂allChartMeasure x.primary c, g ((x.primary.limit s.1).tree,(L.cut c s).1) = L.cut c s) ∧
      ∀ᵐ s ∂allChartMeasure y.primary c, g ((y.primary.limit s.1).tree,(N.cut c s).1) = N.cut c s

theorem kind_of_surface {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    P560.Kind x.primary := by
  cases κ with
  | free => exact .inl hx.1.1
  | unit n => exact .inr ⟨n,hx.1⟩

theorem pairRest_of (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hF : P560.FineTrees) (hQ : P560.Quality)
    (h : P560.ReadUnique) : PairRest := by
  intro c hc κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy
  obtain ⟨R,mR,r1,r2⟩ := P560.reached (kind_of_surface hx.1) hx.2.2.2.1 hx.2.2.2.2.2.1 P967.cut_borel P967.readout_borel
    h1 h3 hF hQ hc
  obtain ⟨R',mR',r1',r2'⟩ := P560.reached (kind_of_surface hy.1) hy.2.2.2.1 hy.2.2.2.2.2.1 P967.cut_borel P967.readout_borel
    h1 h3 hF hQ hc
  obtain ⟨g,mg,hg⟩ := P560.read_set h hc (mR.union mR') fun v hv => hv.elim (r1 v) (r1' v)
  refine ⟨fun u => P1163.unpackCut c (g u),(P1163.measurable_unpackCut c).comp mg,?_,?_⟩
  · filter_upwards [r2] with s hs
    have := hg _ (Or.inl hs)
    exact (congrArg (P1163.unpackCut c) this).trans (P1163.unpackCut_packCut c _)
  · filter_upwards [r2'] with s hs
    have := hg _ (Or.inr hs)
    exact (congrArg (P1163.unpackCut c) this).trans (P1163.unpackCut_packCut c _)

/-- **The pair of readers of one chart.** -/
theorem pair_chart (hC : S02.CLE4SphereLaw) (hR : PairRest) {c : FiniteChartCode} (hc : c.Separable)
    (h1 : ReadBy Alike (axesReading c)) (h3 : ReadBy Alike (eventReading c))
    (h4 : ∀ (b : Fin c.blocks) (r : ℕ), ReadBy Alike (placeReading c fun x P m => refinedCell c b x P m (refineCode r)))
    (h6 : ∀ b : Fin c.blocks, ReadBy Alike (placeReading c fun x P m => uncovered c b x P m))
    (h7 : ∀ i : ℕ, ReadBy Alike (placeReading c fun x P m => P591.pieceRegion c i x P m))
    {κ κ' : SurfaceKind} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
    {y : RawSurfaceData Ω'} {T T' : CostUnits} {F F' : LocalReaders} {L : BlockLimits Ω} {N : BlockLimits Ω'}
    (hx : IsSurfaceBlocks κ x T F L) (hy : IsSurfaceBlocks κ' y T' F' N) :
    ∃ (S : Set ChartView) (C : ChartView → ChartCut c)
      (W : Fin c.blocks → ChartView → ℕ → ℕ → Bool) (D : Fin c.blocks → Set ℂ → Set ChartView),
      (MeasurableSet S ∧ Measurable C ∧ ∀ b, Measurable (W b) ∧ ∀ K, IsCompact K → MeasurableSet (D b K)) ∧
      ((∀ᵐ s ∂x.primary.law.prod mosaicMarkLaw,
          s ∈ (⋃ bound, stableChartEvent x.primary c bound) ↔ chartView x s ∈ S) ∧
        ∀ᵐ s ∂allChartMeasure x.primary c, L.cut c s = C (chartView x s) ∧
          ∀ b, blockPlaces .marks x c b s = W b (chartView x s) ∧
            ∀ K : Set ℂ, IsCompact K → (BlockProtects .marks x c b K s ↔ chartView x s ∈ D b K)) ∧
      (∀ᵐ s ∂y.primary.law.prod mosaicMarkLaw,
          s ∈ (⋃ bound, stableChartEvent y.primary c bound) ↔ chartView y s ∈ S) ∧
        ∀ᵐ s ∂allChartMeasure y.primary c, N.cut c s = C (chartView y s) ∧
          ∀ b, blockPlaces .marks y c b s = W b (chartView y s) ∧
            ∀ K : Set ℂ, IsCompact K → (BlockProtects .marks y c b K s ↔ chartView y s ∈ D b K) := by
  obtain ⟨g,mg,g1,g2⟩ := hR c hc κ κ' Ω Ω' x y T T' F F' L N hx hy
  obtain ⟨a,ma,a1,a2⟩ := readBy_all hC h1 κ κ' Ω Ω' x y T T' F F' L N hx hy trivial
  obtain ⟨e,me,e1,e2⟩ := readBy_all hC h3 κ κ' Ω Ω' x y T T' F F' L N hx hy trivial
  choose w mw w1 w2 using fun b r => readBy_all hC (h4 b r) κ κ' Ω Ω' x y T T' F F' L N hx hy trivial
  choose u mu u1 u2 using fun b => readBy_all hC (h6 b) κ κ' Ω Ω' x y T T' F F' L N hx hy trivial
  choose t mt t1 t2 using fun i => readBy_all hC (h7 i) κ κ' Ω Ω' x y T T' F F' L N hx hy trivial
  refine ⟨{v | e v},fun v => g (v.1.2,a v),fun b v r => w b r v,
    fun b K => {v | (∃ l, (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ ballUnion l ∧ u b v l = false) ∧
      ∀ i, i ∉ c.groups.getD b.val [] → ∃ l, (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ ballUnion l ∧ t i v l = false},
    ⟨measurableSet_setOfPred.2 me,mg.comp (measurable_fst.snd.prodMk ma),fun b => ⟨measurable_pi_iff.2 fun r => mw b r,
      fun K _ => P591.protects_measurable (mu b) mt _ _⟩⟩,⟨e1,?_⟩,e2,?_⟩
  · filter_upwards [g1,a1,ae_all_iff.2 fun b => ae_all_iff.2 fun r => w1 b r,ae_all_iff.2 u1,ae_all_iff.2 t1] with s h1 h2 h3 h4 h6
    have h2 : (L.cut c s).1 = a (chartView x s) := h2
    refine ⟨by rw [← h1,h2]; rfl,fun b => ⟨funext fun r => h3 b r,fun K hK => ?_⟩⟩
    have h5 : placesOf _ = u b (chartView x s) := h4 b
    have h7 : ∀ i, placesOf _ = t i (chartView x s) := h6
    rw [protects_marks x c b K hK s,h5]
    simp only [h7]
  · filter_upwards [g2,a2,ae_all_iff.2 fun b => ae_all_iff.2 fun r => w2 b r,ae_all_iff.2 u2,ae_all_iff.2 t2] with s h1 h2 h3 h4 h6
    have h2 : (N.cut c s).1 = a (chartView y s) := h2
    refine ⟨by rw [← h1,h2]; rfl,fun b => ⟨funext fun r => h3 b r,fun K hK => ?_⟩⟩
    have h5 : placesOf _ = u b (chartView y s) := h4 b
    have h7 : ∀ i, placesOf _ = t i (chartView y s) := h6
    rw [protects_marks y c b K hK s,h5]
    simp only [h7]

end CriticalFK.P1621
