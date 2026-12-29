import CriticalFK.P1603Local
import CriticalFK.P596Plan
import CriticalFK.P704Reduce
import CriticalFK.P557Plan
import CriticalFK.P553First

/-! P1603. Lemma 7.20, products (pp. 127-128) for disjoint rings. The chart argument of P596 serves all finite families of
disjoint compact sets, also when they surround each other: a protected buffer need not be connected. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1603
open I01
open P596 hiding ChartSupply covering_charts
open P865.Products (ChartSupply covering_charts supply_free)

/-- Conditional law of all profiles given the embedded input. -/
abbrev profileKernel {Ω : Type} [MeasurableSpace Ω] (g : ReadChart) (x : RawSurfaceData Ω) (T : CostUnits)
    [IsFiniteMeasure x.primary.law] : Kernel SurfaceInput SurfaceProfiles :=
  condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law

theorem restrict_measurable (K : Set ℂ) : Measurable (restrictProfiles K) := by
  unfold restrictProfiles; fun_prop

/-- P596.product_on_blocks for arbitrary disjoint compact sets. -/
theorem compact_on_blocks (hC : ChartsFromInput) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} [IsFiniteMeasure x.primary.law] {T : CostUnits} {Φ : UnitReading}
    (hΦ : IsProfileReading Φ) {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T (stageReaders Φ T) L)
    {g : ReadChart} (hg : g ≠ .finite)
    (N : (c : FiniteChartCode) → Fin c.blocks → Kernel EntryData BlockPayload)
    [∀ c b, IsMarkovKernel (N c b)] (hN : ∀ c, GoodCode κ c → ProductRule x L c (N c))
    (hs : ChartSupply κ x.primary) {n : ℕ} {K : Fin n → Set ℂ} (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise fun i l => Disjoint (K i) (K l)) :
    ∀ᵐ ω ∂x.primary.law, ∃ ν : Fin n → Measure SurfaceProfiles, (∀ i, IsProbabilityMeasure (ν i)) ∧
      (profileKernel g x T (surfaceInput x ω)).map (fun v i => restrictProfiles (K i) v) = Measure.pi ν := by
  choose R hR using fun i => hΦ.2.2 g hg (K i) (hK i)
  have h1 : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, ∀ (c : FiniteChartCode)
      (β : Fin n → Fin c.blocks), GoodCode κ c → Function.Injective β →
      z ∈ ⋃ bound, stableChartEvent x.primary c bound →
      (∀ i, BlockProtects g x c (β i) (K i) z) →
      ∃ ν : Fin n → Measure SurfaceProfiles, (∀ i, IsProbabilityMeasure (ν i)) ∧
        (profileKernel g x T (surfaceInput x z.1)).map (fun v i => restrictProfiles (K i) v) = Measure.pi ν := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun β => ?_
    by_cases hc : GoodCode κ c ∧ Function.Injective β
    swap; · exact .of_forall fun z h1 h2 => (hc ⟨h1,h2⟩).elim
    have h2 := chart_rule hC hx hg hc.1.1 (N c) (hN c hc.1) hc.2 hK (R := fun i _ _ => R i) fun i => hR i
    filter_upwards [ae_imp_of_ae_restrict h2] with z hz _ _ h3 h4
    refine ⟨_, fun i => ?_, hz h3 h4⟩
    exact (Measure.isProbabilityMeasure_map_iff
      (((hR i).1 c (β i)).comp measurable_prodMk_left).aemeasurable).2 inferInstance
  filter_upwards [covering_charts hx.1 hs g hK hd, Measure.ae_ae_of_ae_prod h1] with ω ⟨c, β, hc, hβ, hpos⟩ h2
  obtain ⟨m, hm, hm'⟩ : ∃ m, ((ω,m) ∈ ⋃ bound, stableChartEvent x.primary c bound ∧
      ∀ i, BlockProtects g x c (β i) (K i) (ω,m)) ∧ _ :=
    ((frequently_ae_iff.2 hpos).and_eventually h2).exists
  exact hm' c β hc hβ hm.1 hm.2

/-- Readings of disjoint compact sets are independent given the embedded input. -/
theorem compact_product (hC : ChartsFromInput) (hE : E7_2_embedded_actual) (hr : L7_20_readout_actual)
    (hB : SurfaceBlockExtractionExists) (hs : ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
      IsSurface .free x → ChartSupply .free x.primary) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    [IsFiniteMeasure x.primary.law] {T : CostUnits} (hx : IsSurface .free x) (hT : T.Positive)
    (hl : HasSurfaceLimits x T) {g : ReadChart} (hg : g ≠ .finite) {n : ℕ} {K : Fin n → Set ℂ}
    (hK : ∀ i, IsCompact (K i)) (hd : Pairwise fun i l => Disjoint (K i) (K l))
    {D : Fin n → Set SurfaceProfiles} (hD : ∀ i, MeasurableSet (D i)) :
    ∀ᵐ a ∂x.primary.law.map (surfaceInput x),
      profileKernel g x T a {v | ∀ i, restrictProfiles (K i) v ∈ D i} =
        ∏ i, profileKernel g x T a {v | restrictProfiles (K i) v ∈ D i} := by
  obtain ⟨Φ, hΦ⟩ := hr
  obtain ⟨r, Ω', _, y, L, hrm, _, hlaw, hy⟩ :=
    hB .free Ω x T (stageReaders Φ T) hx hT hl fun j c b => hΦ.1 _ c b
  have hy' : IsSurfaceBlocks .free y (T.restrict r) (stageReaders Φ (T.restrict r)) L := hy
  obtain ⟨hyp, hyX⟩ := P589.SurfaceInputMeasurable_of .free Ω' y hy'.1
  have hX := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  obtain ⟨N, hN, _, hNr⟩ := hE L.reference
  have hmain := compact_on_blocks hC hΦ hy' hg N
    (fun c hc => hNr .free Ω' y (T.restrict r) _ L hy' rfl c hc.1 hc.2) (hs Ω' y hy'.1) hK hd
  have hVx : Measurable (surfaceProfiles g x T) := (hl g).2.1
  have hVy : Measurable (surfaceProfiles g y (T.restrict r)) := (hy'.2.2.1 g).2.1
  have hj : y.primary.law.map (fun ω => (surfaceInput y ω,surfaceProfiles g y (T.restrict r) ω)) =
      x.primary.law.map (fun ω => (surfaceInput x ω,surfaceProfiles g x T ω)) := by
    have hJ : Measurable fun (p : SurfaceInput × (ReadChart → SurfaceProfiles)) => (p.1,p.2 g) := by fun_prop
    have h1 := congrArg (fun μ => μ.map fun (p : SurfaceInput × (ReadChart → SurfaceProfiles)) => (p.1,p.2 g)) hlaw
    have a1 : AEMeasurable (fun ω => (surfaceInput y ω,fun g => surfaceProfiles g y (T.restrict r) ω))
        y.primary.law := hyX.prodMk (measurable_pi_iff.2 fun g => (hy'.2.2.1 g).2.1).aemeasurable
    have a2 : AEMeasurable (fun ω => (surfaceInput x ω,fun g => surfaceProfiles g x T ω))
        x.primary.law := hX.prodMk (measurable_pi_iff.2 fun g => (hl g).2.1).aemeasurable
    rw [AEMeasurable.map_map_of_aemeasurable hJ.aemeasurable a1,
      AEMeasurable.map_map_of_aemeasurable hJ.aemeasurable a2] at h1
    exact h1
  have hk : profileKernel g y (T.restrict r) = profileKernel g x T := by
    rw [profileKernel, profileKernel, condDistrib, condDistrib]
    congr 1
  have hb : y.primary.law.map (surfaceInput y) = x.primary.law.map (surfaceInput x) := by
    have := congrArg Measure.fst hj
    rwa [Measure.fst_map_prodMk₀ hyX hVy.aemeasurable, Measure.fst_map_prodMk₀ hX hVx.aemeasurable] at this
  have hE1 : MeasurableSet {v : SurfaceProfiles | ∀ i, restrictProfiles (K i) v ∈ D i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => restrict_measurable _ (hD i)
  have hE2 : ∀ i, MeasurableSet {v : SurfaceProfiles | restrictProfiles (K i) v ∈ D i} :=
    fun i => restrict_measurable _ (hD i)
  rw [← hb, ← hk]
  refine (ae_map_iff hyX (measurableSet_eq_fun (Kernel.measurable_coe _ hE1)
    (Finset.measurable_fun_prod _ fun i _ => Kernel.measurable_coe _ (hE2 i)))).2 ?_
  filter_upwards [hmain] with ω ⟨ν, hν, he⟩
  have hm : Measurable fun (v : SurfaceProfiles) (i : Fin n) => restrictProfiles (K i) v :=
    measurable_pi_iff.2 fun i => restrict_measurable _
  have h1 : ∀ i, profileKernel g y (T.restrict r) (surfaceInput y ω) {v | restrictProfiles (K i) v ∈ D i} =
      ν i (D i) := by
    intro i
    rw [← (measurePreserving_eval ν i).map_eq, ← he, Measure.map_map (measurable_pi_apply i) hm,
      Measure.map_apply ((measurable_pi_apply i).comp hm) (hD i)]
    rfl
  simp only [h1]
  rw [← Measure.pi_pi, ← he, Measure.map_apply hm (.univ_pi hD)]
  congr 1
  ext v
  simp

/-- The products, from a supply of charts. -/
theorem shellProducts_of_supply (hF : FieldInputMeasurable) (hC : ChartsFromInput) (hE : E7_2_embedded_actual)
    (hr : L7_20_readout_actual) (hB : SurfaceBlockExtractionExists)
    (hs : ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ChartSupply .free x.primary) :
    P557.ShellProducts := by
  intro Ω _ x T hx hT hl _ s hsep _ D A hD hA
  have := (P589.SurfaceInputMeasurable_of .free Ω x hx).1
  obtain ⟨_, hfst, hin, -⟩ := hF .free Ω x hx .marks (by decide)
  set V := surfaceProfiles .marks x T with hV
  have hVm : Measurable V := (hl .marks).2.1
  let E : S15.GridCode → Set SurfaceProfiles := fun c => {v | shellRead c (restrictProfiles (shellCore c) v) ∈ D c}
  have hEm : ∀ c, MeasurableSet (E c) := fun c =>
    (shellRead_measurable c).comp (restrict_measurable _) (hD c)
  let Q := condDistrib (fun z : Ω × S10.WallSample => V z.1) (fieldInput x) (P557.fieldLaw x)
  have hVa : AEMeasurable (fun z : Ω × S10.WallSample => V z.1) (P557.fieldLaw x) :=
    (hVm.comp measurable_fst).aemeasurable
  -- the kernel of the shell c is the image of Q
  have hshell : ∀ c, ∀ᵐ v ∂P557.inputLaw x, P557.shellKernel x T c v (D c) = Q v (E c) := by
    intro c
    have h1 := condDistrib_comp hin hVa ((shellRead_measurable c).comp (restrict_measurable (shellCore c)))
    have h2 : P557.shellReading x T c =
        (shellRead c ∘ restrictProfiles (shellCore c)) ∘ fun z : Ω × S10.WallSample => V z.1 :=
      funext fun z => shellReading_eq x T c z
    have h3 : P557.shellKernel x T c = condDistrib ((shellRead c ∘ restrictProfiles (shellCore c)) ∘
        fun z : Ω × S10.WallSample => V z.1) (fieldInput x) (P557.fieldLaw x) := by
      unfold P557.shellKernel; rw [h2]
    rw [h3]
    filter_upwards [h1] with v hv
    rw [hv, Kernel.map_apply' _ ((shellRead_measurable c).comp (restrict_measurable _)) _ (hD c)]
    rfl
  -- independence given the embedded input
  let e := s.equivFin
  let K : Fin s.card → Set ℂ := fun i => shellCore (e.symm i)
  have hd : Pairwise fun i l => Disjoint (K i) (K l) := fun i l hil =>
    (hsep _ (e.symm i).2 _ (e.symm l).2 fun h => hil (e.symm.injective (Subtype.ext h))).mono
      (shellCore_sub _) (shellCore_sub _)
  have h0 := compact_product hC hE hr hB hs hx hT hl (g := .marks) (by decide) (fun i => shellCore_compact _) hd
    (D := fun i => shellRead (e.symm i) ⁻¹' D (e.symm i)) fun i => shellRead_measurable _ (hD _)
  have hset : {v : SurfaceProfiles | ∀ i, restrictProfiles (K i) v ∈ shellRead (e.symm i) ⁻¹' D (e.symm i)} =
      {v | ∀ c ∈ s, v ∈ E c} := by
    ext v
    exact ⟨fun H c hc => by simpa [K, E] using H (e ⟨c,hc⟩), fun H i => H _ (e.symm i).2⟩
  have hEs : MeasurableSet {v : SurfaceProfiles | ∀ c ∈ s, v ∈ E c} := by
    simp only [Set.ofPred_forall]
    exact Finset.measurableSet_biInter s fun c _ => hEm c
  have hprod : ∀ᵐ v ∂P557.inputLaw x, Q v {v | ∀ c ∈ s, v ∈ E c} = ∏ c ∈ s, Q v (E c) := by
    refine (ae_map_iff hin (measurableSet_eq_fun (Kernel.measurable_coe _ hEs)
      (Finset.measurable_fun_prod _ fun c _ => Kernel.measurable_coe _ (hEm c)))).2 ?_
    have hX := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
    have h1 := ae_of_ae_map hX h0
    have h2 : ∀ᵐ z ∂P557.fieldLaw x, _ :=
      ae_of_ae_map measurable_fst.aemeasurable (by rw [show (P557.fieldLaw x).map Prod.fst = _ from hfst]; exact h1)
    filter_upwards [h2, P704.given_fieldInput hF hx (g := .marks) (by decide) hVm] with z h3 h4
    change Q (fieldInput x z) _ = ∏ c ∈ s, Q (fieldInput x z) _
    rw [show Q (fieldInput x z) = _ from h4, ← hset]
    refine h3.trans ?_
    rw [← Finset.prod_coe_sort s, ← e.symm.prod_comp]
    rfl
  have hpre : {ω | fieldInput x ω ∈ A ∧ ∀ c ∈ s, P557.shellReading x T c ω ∈ D c} =
      (fun z : Ω × S10.WallSample => (fieldInput x z,V z.1)) ⁻¹' (A ×ˢ {v | ∀ c ∈ s, v ∈ E c}) := by
    ext z
    simp only [shellReading_eq]
    rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hin.prodMk hVa) (hA.prod hEs),
    ← compProd_map_condDistrib hin hVa, Measure.compProd_apply_prod hA hEs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hprod, (Finset.eventually_all s).2 fun c _ => hshell c] with v h1 h2
  rw [show condDistrib (fun z : Ω × S10.WallSample => V z.1) (fieldInput x) (P557.fieldLaw x) v _ = _ from h1]
  exact Finset.prod_congr rfl fun c hc => (h2 c hc).symm

/-- L7.20, products for disjoint rings, pp. 127-128. -/
theorem Gap5_of (hF : CriticalFK.I01.FieldInputMeasurable) (hC : CriticalFK.I01.ChartsFromInput)
    (hE : CriticalFK.I01.E7_2_embedded_actual) (hr : CriticalFK.I01.L7_20_readout_actual)
    (hB : CriticalFK.I01.SurfaceBlockExtractionExists) (hc : CriticalFK.I01.FiniteChartCompilation)
    (h1 : CriticalFK.I01.U7_11a) : CriticalFK.P557.Gap5 :=
  shellProducts_of_supply hF hC hE hr hB fun _ _ x hx => supply_free hc h1 P553.U7_11a_first_of x hx

#print axioms Gap5_of

end CriticalFK.P1603
