import CriticalFK.P865Clean
import CriticalFK.P596Charts
import CriticalFK.P1158Integral
import CriticalFK.P589Surface
import CriticalFK.P879Repair
import CriticalFK.I01TopSeparable

/-! P865: the supply of charts in Lemma 7.20 (P596) with the corrected compiler. P596 chooses
its protected sets itself, from a countable family, so it can choose clean ones (`exists_clean`).
Texts and proofs are those of `P596Charts` and of `P596Plan`; only `CleanAt` is new.
They are meant to replace `P596.ChartSupply`, `P596.covering_charts`, `P596.Gap2` and the two supplies. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P865.Products
open I01 P596

/-- Surfaces of both kinds supply the hypotheses. -/
theorem surface_measurable {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) :
    (∀ j, Measurable (x.primary.finite j)) ∧ HasMeasurableCharts x.primary := by
  cases κ with
  | free => exact ⟨fun j => (hx.1.1.1.2.1 j).2.1, hx.2.1⟩
  | unit n => exact ⟨fun j => (hx.1.2.2.1 j).1, hx.2.2.2.2.2.2.2.2.1⟩

/-- Charts of positive mass at clean samples of all separated buffers which leave some room. -/
def ChartSupply (κ : SurfaceKind) {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  ∀ (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere), b.Separated →
    (interior (reserveRegion b)).Nonempty →
      ∀ᵐ ω ∂p.law, CleanAt p b ω → P550.SupportedCharts p b ω (GoodCode κ)

/-- `P596.Gap2` with `CleanAt`. Exactly n edges, pp.112-118 and p.126 ("leave at least one positive-size unexamined
nuisance terminal"): the same for `IsUnitPrimaryExtraction`, with a free piece, when the
buffers leave room. Take the proofs for random size (L7.6 with reservoir: P537Plan, P872Final,
P873Final, P874; compiler: P550Plan; absorption: P879.AbsorbingRefinement) and replace the hypothesis
`IsMarkedPrimaryExtraction p` by the clauses which they read (`PrimaryLabels`,
`PrimaryCellComparison`, `ExplorationMesh`, `PrimaryCellsFill`, `PrimaryRequests`, `D7_1`,
`HasMosaicLimits`): these are the same in both predicates, `pairLaw` is not used.
`HasReservoir` is `Retention.Reservoir` read in the groups. -/
def Gap2 : Prop :=
  ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    IsUnitPrimaryExtraction n p → HasMosaicLimits p →
    ∀ (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere), b.Separated →
      (interior (reserveRegion b)).Nonempty →
        ∀ᵐ ω ∂p.law, CleanAt p b ω → P550.SupportedCharts p b ω fun c =>
          (c.Compilable ∧ P879.Absorbs c) ∧ c.HasReservoir

/-- Exactly n edges, pp.116-118: Lemma 7.11 for the codes of positive retained mass: the exact
lattice splits over the blocks and the retained coordinates are free. For random size these are
`I01.U7_11a` with `L7_11_split_of` and `I01.U7_11a_first` (P553: P553First needs no law; the atoms
of P553Plan are read on finite realizations of the code). The proofs use the law only for
"positive mass gives a realization at every large size". -/
def Gap3 : Prop :=
  ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    IsUnitPrimaryExtraction n p → HasMosaicLimits p →
    ∀ (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere), b.Separated →
      ∀ h, compiledChartLaw p b h ≠ 0 →
        F07.SplitImage (compiledProgram (chartIndex h).1).compile.M ∧
        ∀ (a : Fin (chartIndex h).1.blocks)
          (z : F07.IntVec (firstPositions (chartIndex h).1 a).length),
          ∃ y : F07.IntVec (chartIndex h).1.key.schema.first.length,
            (LinearMap.funLeft ℤ ℤ (fun i => (firstPositions (chartIndex h).1 a)[i]))
              ((compiledProgram (chartIndex h).1).compile.M y a) = z

/-- A code of positive retained mass uses every terminal in one block only (clause of `Separable`). -/
theorem terminals_of_law {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) {B : ℕ}
    (b : S12.PrivateBuffers B ST1.Sphere) (h : ℕ) (hcomp : (chartIndex h).1.Compilable)
    (hc : compiledChartLaw p b h ≠ 0) (a a' : Fin (chartIndex h).1.blocks) (i : ℕ)
    (h1 : SlotRowQuery.terminal i ∈ (chartIndex h).1.rows[a])
    (h2 : SlotRowQuery.terminal i ∈ (chartIndex h).1.rows[a']) : a = a' := by
  have hx : ∃ x P m, (chartIndex h).1.Realized x P m := by
    by_contra hn
    have he := hcomp.1 (.unit 0) (.unit 1) fun x P m hx => (hn ⟨x, P, m, hx⟩).elim
    have := congrArg S12.IntegerRow.constant he
    norm_num [S12.SlotExpression.compile] at this
  have hr : {z | (chartIndex h).1.Absorbs ∧ RetainedChart p b (chartIndex h).1 z}.Nonempty := by
    by_contra hn
    rw [compiledChartLaw_of p b h hcomp, Set.not_nonempty_iff_eq_empty.mp hn,
      Measure.restrict_empty] at hc
    exact hc rfl
  obtain ⟨w, hw⟩ := hr
  exact terminals_once p b hx hw.2 a a' i h1 h2

/-- A code of positive retained mass has no doubled piece in a group (clause of `Separable`). -/
theorem groups_of_law {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) {B : ℕ}
    (b : S12.PrivateBuffers B ST1.Sphere) (h : ℕ) (hcomp : (chartIndex h).1.Compilable)
    (hc : compiledChartLaw p b h ≠ 0) : ∀ g ∈ (chartIndex h).1.groups, g.Nodup := by
  have hr : {z | (chartIndex h).1.Absorbs ∧ RetainedChart p b (chartIndex h).1 z}.Nonempty := by
    by_contra hn
    rw [compiledChartLaw_of p b h hcomp, Set.not_nonempty_iff_eq_empty.mp hn,
      Measure.restrict_empty] at hc
    exact hc rfl
  obtain ⟨w, hw⟩ := hr
  exact groups_nodup p b hw.2

/-- Charts with a property R of the code can be taken among the codes of positive mass; `Q` is any
condition on the sample, here `CleanAt`. -/
theorem supported_positive {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) {B : ℕ}
    (b : S12.PrivateBuffers B ST1.Sphere) [SFinite p.law] {R : FiniteChartCode → Prop} {Q : Ω → Prop}
    (hR : ∀ c, R c → c.Compilable ∧ c.Absorbs) (h : ∀ᵐ ω ∂p.law, Q ω → P550.SupportedCharts p b ω R) :
    ∀ᵐ ω ∂p.law, Q ω → P550.SupportedCharts p b ω fun c =>
      R c ∧ ∃ i, (chartIndex i).1 = c ∧ compiledChartLaw p b i ≠ 0 := by
  have h1 : ∀ᵐ ω ∂p.law, ∀ q : FiniteChartCode × ℕ, q.1.Compilable ∧ q.1.Absorbs →
      compiledChartLaw p b (Encodable.encode q) = 0 →
      ∀ᵐ m ∂mosaicMarkLaw, ¬ ((ω,m) ∈ stableChartEvent p q.1 q.2 ∧ RetainedChart p b q.1 (ω,m)) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q.1.Compilable ∧ q.1.Absorbs) ∧ compiledChartLaw p b (Encodable.encode q) = 0
    swap; · exact .of_forall fun ω h1 h2 => (hq ⟨h1,h2⟩).elim
    have hi : chartIndex (Encodable.encode q) = q := by simp [chartIndex]
    have h0 : (limitChartMeasure p q.1 q.2) {z | RetainedChart p b q.1 z} = 0 := by
      have h0 := hq.2
      rw [compiledChartLaw_of p b _ (by rw [hi]; exact hq.1.1), Measure.restrict_eq_zero, hi] at h0
      simpa only [hq.1.2, true_and] using h0
    have h2 : (p.law.prod mosaicMarkLaw)
        ({z | RetainedChart p b q.1 z} ∩ stableChartEvent p q.1 q.2) = 0 :=
      le_antisymm ((Measure.le_restrict_apply _ _).trans h0.le) zero_le
    have h3 := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 h2)
    filter_upwards [h3] with ω hω _ _
    exact hω.mono fun m hm h => hm ⟨h.2,h.1⟩
  filter_upwards [h, h1] with ω hω h1 hq
  obtain ⟨i, E, hE, hpos, H⟩ := hω hq
  have h2 : ∀ᵐ m ∂mosaicMarkLaw, ∀ q : FiniteChartCode × ℕ, q.1.Compilable ∧ q.1.Absorbs →
      compiledChartLaw p b (Encodable.encode q) = 0 →
      ¬ ((ω,m) ∈ stableChartEvent p q.1 q.2 ∧ RetainedChart p b q.1 (ω,m)) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q.1.Compilable ∧ q.1.Absorbs) ∧ compiledChartLaw p b (Encodable.encode q) = 0
    · exact (h1 q hq.1 hq.2).mono fun _ h _ _ => h
    · exact .of_forall fun m h1 h2 => (hq ⟨h1,h2⟩).elim
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have he : mosaicMarkLaw (E \ N) = mosaicMarkLaw E := measure_sdiff_null hN0
  refine ⟨i, E \ N, hE.diff hNm, by rw [S12.positiveChartSupport, he]; exact hpos, fun m hm => ?_⟩
  obtain ⟨c, hc, h3, h4, h5⟩ := H m hm.1
  refine ⟨c, ⟨hc, ?_⟩, h3, h4, h5⟩
  have hi : c.key.requests = i := P550.stable_code_requests p b ω i m c (h5.mono fun _ h => h.2.2.2)
  subst hi
  obtain ⟨bound, hb⟩ := stable_of (h5.mono fun _ h => h.2.2.1)
  refine ⟨Encodable.encode (c,bound), by simp [chartIndex], fun h0 => ?_⟩
  have h6 : m ∉ {m | ¬ _} := fun h => hm.2 (hN h)
  exact not_not.1 h6 (c,bound) (hR c hc) h0 ⟨hb, h3, h4, h5.mono fun _ h =>
    ⟨h.1, h.2.1, congrArg FiniteChartCode.groups h.2.2.2⟩⟩

theorem supply_free (g1 : I01.FiniteChartCompilation) (h1 : I01.U7_11a) (h2 : I01.U7_11a_first) {Ω : Type}
    [MeasurableSpace Ω] (x : RawSurfaceData Ω) (hx : IsSurface .free x) :
    ChartSupply .free x.primary := by
  intro B b hb _
  have := (P589.SurfaceInputMeasurable_of .free Ω x hx).1
  have hp : IsMarkedPrimaryExtraction x.primary := hx.1.1
  have h0 : ∀ᵐ ω ∂x.primary.law, CleanAt x.primary b ω → P550.SupportedCharts x.primary b ω fun c => c.Compilable ∧ c.Absorbs := by
    filter_upwards [g1 Ω x.primary (Or.inl hp.1) hp.2 B b hb] with ω hω hc
    obtain ⟨k, E, hE, hs, hm⟩ := hω hc
    exact ⟨k, E, hE, hs, fun m hE' => let ⟨c, h1, h2, h3⟩ := hm m hE'; ⟨c, ⟨h1, h2⟩, h3⟩⟩
  filter_upwards [supported_positive x.primary b (fun c hc => hc) h0] with ω hω hc
  refine (hω hc).mono _ _ _ fun c hc => ?_
  obtain ⟨⟨hcomp, habs⟩, i, rfl, hi⟩ := hc
  have hs := L7_11_split_of h1 Ω x.primary B b (noAtoms Ω) hb hp i
  have hf := h2 Ω x.primary B b (noAtoms Ω) hb hp i
  have : (ae ((chartProjections x.primary b (noAtoms Ω)).law i)).NeBot := ae_neBot.2 hi
  obtain ⟨z, hz₁, hz₂⟩ := (hs.and hf).exists
  exact ⟨⟨hcomp, hz₁, ⟨⟨hz₂, groups_of_law _ b i hcomp hi⟩, terminals_of_law _ b i hcomp hi⟩, habs⟩, fun n hn => by cases hn⟩

theorem supply_unit (g2 : Gap2) (g3 : Gap3) (n : ℕ → ℕ) {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (hx : IsSurface (.unit n) x) : ChartSupply (.unit n) x.primary := by
  intro B b hb hroom
  have := (P589.SurfaceInputMeasurable_of (.unit n) Ω x hx).1
  filter_upwards [supported_positive x.primary b (fun c hc => hc.1)
    (g2 n Ω x.primary hx.1 hx.2.1 B b hb hroom)] with ω hω hc
  refine (hω hc).mono _ _ _ fun c hc => ?_
  obtain ⟨⟨⟨hcomp, habs⟩, hres⟩, i, rfl, hi⟩ := hc
  obtain ⟨h1, h2⟩ := g3 n Ω x.primary hx.1 hx.2.1 B b hb i hi
  exact ⟨⟨hcomp, h1, ⟨⟨h2, groups_of_law _ b i hcomp hi⟩, terminals_of_law _ b i hcomp hi⟩, habs⟩, fun _ _ => hres⟩

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- At almost every sample there are one chart and different blocks which cover the given
disjoint compact sets, with positive mass of the marks. -/
theorem covering_charts {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    (hs : ChartSupply κ x.primary)
    (g : ReadChart) {n : ℕ} {K : Fin n → Set ℂ} (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise fun i l => Disjoint (K i) (K l)) :
    ∀ᵐ ω ∂x.primary.law, ∃ (c : FiniteChartCode) (β : Fin n → Fin c.blocks), GoodCode κ c ∧
      Function.Injective β ∧ mosaicMarkLaw {m | (ω,m) ∈ ⋃ bound, stableChartEvent x.primary c bound ∧
        ∀ i, BlockProtects g x c (β i) (K i) (ω,m)} ≠ 0 := by
  have := (P589.SurfaceInputMeasurable_of κ Ω x hx).1
  obtain ⟨hf, hc⟩ := surface_measurable hx
  choose β hβ _ _ hin _ hfree hclean using fun A : BufferIndex ST1.Sphere n =>
    exists_clean x.primary hf hc A.buffers A.separated one_pos
  have h1 : ∀ᵐ ω ∂x.primary.law, ∀ A : BufferIndex ST1.Sphere n,
      P550.SupportedCharts x.primary (β A) ω (GoodCode κ) :=
    ae_all_iff.2 fun A => by
      filter_upwards [hs n (β A) (hβ A) (hfree A A.room), hclean A] with ω h1 h2 using h1 h2
  filter_upwards [h1] with ω h1
  let G := gaugeMap g (x.sphere ω).1
  have hcomp : ∀ i, IsCompact (G.symm '' (IGBlueprint.pt '' K i)) := fun i =>
    ((hK i).image OnePoint.continuous_coe).image G.symm.continuous
  have hdis : Pairwise fun i l => Disjoint (G.symm '' (IGBlueprint.pt '' K i))
      (G.symm '' (IGBlueprint.pt '' K l)) := fun i l hil =>
    (disjoint_image_iff G.symm.injective).2 ((disjoint_image_iff OnePoint.coe_injective).2 (hd hil))
  have hfree : ∀ i, G.symm (OnePoint.infty : ST1.Sphere) ∉ G.symm '' (IGBlueprint.pt '' K i) := by
    rintro i ⟨_, ⟨w, _, rfl⟩, he⟩
    exact OnePoint.coe_ne_infty w (G.symm.injective he)
  obtain ⟨A, hA⟩ := exists_buffers hcomp hdis hfree
  obtain ⟨h, E, _, hpos, H⟩ := h1 A
  let D : FiniteChartCode → Set MosaicMarks := fun c => {m | GoodCode κ c ∧ c.key.requests = h ∧
    ∀ᶠ j in atTop, (finiteRetention x.primary (β A) j ω h m).Complete (β A) ∧
      finiteProtectionCovered x.primary (β A) j ω h m ∧
      c.Realized (x.primary.finite j ω) (x.primary.scale j) m ∧
      retainedChartCode x.primary (β A) j ω h m = c}
  have hE : E ⊆ ⋃ c, D c := by
    intro m hm
    obtain ⟨c, hc, _, _, hj⟩ := H m hm
    exact mem_iUnion.2 ⟨c, hc, P550.stable_code_requests _ _ ω h m c (hj.mono fun _ h => h.2.2.2),
      hj⟩
  obtain ⟨c, hc⟩ : ∃ c, mosaicMarkLaw (D c) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hpos.1.ne' (measure_mono_null hE (measure_iUnion_null hn))
  obtain ⟨m₀, hm₀⟩ := nonempty_of_measure_ne_zero hc
  obtain ⟨j₀, hj₀⟩ := hm₀.2.2.exists
  have hB : c.blocks = n := blocks_eq hj₀.2.2.2
  refine ⟨c, Fin.cast hB.symm, hm₀.1, Fin.cast_injective _, fun h0 => hc (measure_mono_null ?_ h0)⟩
  rintro m ⟨_, hr, hj⟩
  subst hr
  exact ⟨mem_iUnion.2 (stable_of (hj.mono fun _ h => h.2.2.1)), fun i =>
    protects_of g x (hj.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩) i _ rfl ((hA i).trans (interior_subset.trans (hin A i)))⟩

end

#print axioms supply_free
#print axioms supply_unit
#print axioms covering_charts
end CriticalFK.P865.Products
