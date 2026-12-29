import CriticalFK.P596Rule
import CriticalFK.P865Supply

/-! P865: Lemma 7.20, products, from the corrected compiler and two pieces for exact sizes. Text and
proofs are those of `P596Product` and `P596Plan`, with the clean supply. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P865.Products
open I01 P596

/-- Two kernels which agree at almost every value of X. -/
theorem kernel_ae_of_ae {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace.CountablyGenerated B] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → A}
    (hX : AEMeasurable X P) {k k' : Kernel A B} [IsFiniteKernel k] [IsFiniteKernel k']
    (h : ∀ᵐ ω ∂P, k (X ω) = k' (X ω)) : ∀ᵐ a ∂P.map X, k a = k' a := by
  refine Kernel.ae_eq_of_compProd_eq ?_
  ext s hs
  rw [Measure.compProd_apply hs, Measure.compProd_apply hs,
    lintegral_map' (Kernel.measurable_kernel_prodMk_left hs).aemeasurable hX,
    lintegral_map' (Kernel.measurable_kernel_prodMk_left hs).aemeasurable hX]
  exact lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])

theorem products_congr {Ω Ω' F Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace F] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsFiniteMeasure P] (P' : Measure Ω') [IsFiniteMeasure P']
    {X : Ω → F} {X' : Ω' → F} {Z : Ω → ℕ → Y} {Z' : Ω' → ℕ → Y} (hX : AEMeasurable X P)
    (hX' : AEMeasurable X' P') (hZ : AEMeasurable Z P) (hZ' : AEMeasurable Z' P')
    (h : P.map (fun ω => (X ω,Z ω)) = P'.map fun ω => (X' ω,Z' ω)) {S : Finset ℕ → Prop}
    (hp : S16.ProductsGiven P X Z S) : S16.ProductsGiven P' X' Z' S := by
  have h1 : condDistrib Z X P = condDistrib Z' X' P' := by
    rw [condDistrib, condDistrib]
    congr 1
  have h2 : P.map X = P'.map X' := by
    have := congrArg Measure.fst h
    rwa [Measure.fst_map_prodMk₀ hX hZ, Measure.fst_map_prodMk₀ hX' hZ'] at this
  unfold S16.ProductsGiven at hp ⊢
  rwa [← h1, ← h2]

/-- Independence of all finite families of different separated indices gives the products. -/
theorem products_of_pi {Ω F Y : Type} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → F}
    {Z : Ω → ℕ → Y} (hX : AEMeasurable X P) {S : Finset ℕ → Prop}
    (h : ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : Fin n → ℕ), Function.Injective t → S (Finset.univ.image t) →
      (condDistrib Z X P (X ω)).map (fun z i => z (t i)) =
        Measure.pi fun i => (condDistrib Z X P (X ω)).map fun z => z (t i)) :
    S16.ProductsGiven P X Z S := by
  have hm : ∀ {n : ℕ} (t : Fin n → ℕ), Measurable fun (z : ℕ → Y) (i : Fin n) => z (t i) :=
    fun t => by fun_prop
  have hm1 : ∀ i : ℕ, Measurable fun z : ℕ → Y => z i := measurable_pi_apply
  have : ∀ i : ℕ, IsMarkovKernel ((condDistrib Z X P).map fun z => z i) := fun i =>
    Kernel.IsMarkovKernel.map _ (hm1 i)
  have h1 : ∀ᵐ f ∂P.map X, ∀ q : Σ n : ℕ, Fin n → ℕ, Function.Injective q.2 →
      S (Finset.univ.image q.2) → (condDistrib Z X P).map (fun z i => z (q.2 i)) f =
        F08.piKernel (fun i => (condDistrib Z X P).map fun z => z (q.2 i)) f := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : Function.Injective q.2 ∧ S (Finset.univ.image q.2)
    · refine (kernel_ae_of_ae hX ?_).mono fun f hf _ _ => hf
      filter_upwards [h] with ω hω
      rw [Kernel.map_apply _ (hm q.2), hω q.1 q.2 hq.1 hq.2, F08.piKernel_apply]
      congr 1; funext i
      rw [Kernel.map_apply _ (hm1 _)]
    · exact .of_forall fun f h1 h2 => (hq ⟨h1,h2⟩).elim
  filter_upwards [h1] with f hf s hs A hA
  let e := s.equivFin
  have himg : Finset.univ.image (fun i => (e.symm i : ℕ)) = s := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).2, fun ha => ⟨e ⟨a,ha⟩, by simp⟩⟩
  have h2 := congrArg (fun μ => μ (univ.pi fun i => A (e.symm i)))
    (hf ⟨s.card, fun i => (e.symm i : ℕ)⟩ (Subtype.val_injective.comp e.symm.injective)
      (by rw [himg]; exact hs))
  simp only [F08.piKernel_apply] at h2
  rw [Measure.pi_pi, Kernel.map_apply' _ (hm _) _ (.univ_pi fun i => hA _)] at h2
  have h3 : (fun (z : ℕ → Y) (i : Fin s.card) => z (e.symm i : ℕ)) ⁻¹' univ.pi (fun i => A (e.symm i)) =
      {z | ∀ i ∈ s, z i ∈ A i} := by
    ext z
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_ofPred_eq]
    exact ⟨fun H i hi => by simpa using H (e ⟨i,hi⟩), fun H i => H _ (e.symm i).2⟩
  rw [h3] at h2
  rw [h2, ← Finset.prod_coe_sort s, ← e.symm.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Kernel.map_apply' _ (hm1 _) _ (hA _)]
  rfl

theorem product_on_blocks (hC : ChartsFromInput) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} [IsFiniteMeasure x.primary.law] {T : CostUnits} {Φ : UnitReading}
    (hΦ : IsProfileReading Φ) {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T (stageReaders Φ T) L)
    {g : ReadChart} (hg : g ≠ .finite)
    (N : (c : FiniteChartCode) → Fin c.blocks → Kernel EntryData BlockPayload)
    [∀ c b, IsMarkovKernel (N c b)] (hN : ∀ c, GoodCode κ c → ProductRule x L c (N c))
    (hs : ChartSupply κ x.primary) :
    S16.ProductsGiven x.primary.law (surfaceInput x)
      (fun ω i => restrictProfiles (protectedBall i) (surfaceProfiles g x T ω))
      disjointProtectedBalls := by
  have hX := (P589.SurfaceInputMeasurable_of κ Ω x hx.1).2
  have hV : Measurable (surfaceProfiles g x T) := (hx.2.2.1 g).2.1
  have hk : ∀ K, Measurable (restrictProfiles K) := fun K => by unfold restrictProfiles; fun_prop
  have hJ : Measurable fun (v : SurfaceProfiles) (i : ℕ) => restrictProfiles (protectedBall i) v :=
    measurable_pi_iff.2 fun i => hk _
  have hball : ∀ i, IsCompact (protectedBall i) := fun i => isCompact_closedBall _ _
  choose R hR using fun i => hΦ.2.2 g hg (protectedBall i) (hball i)
  refine products_of_pi _ hX ?_
  have hcomp := ae_of_ae_map hX (condDistrib_comp hX hV.aemeasurable hJ)
  have hall : ∀ᵐ ω ∂x.primary.law, ∀ q : Σ n : ℕ, Fin n → ℕ, Function.Injective q.2 →
      disjointProtectedBalls (Finset.univ.image q.2) →
      ∃ ν : Fin q.1 → Measure SurfaceProfiles, (∀ i, IsProbabilityMeasure (ν i)) ∧
        (condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law (surfaceInput x ω)).map
          (fun v i => restrictProfiles (protectedBall (q.2 i)) v) = Measure.pi ν := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : Function.Injective q.2 ∧ disjointProtectedBalls (Finset.univ.image q.2)
    swap; · exact .of_forall fun ω h1 h2 => (hq ⟨h1,h2⟩).elim
    have hd : Pairwise fun i l => Disjoint (protectedBall (q.2 i)) (protectedBall (q.2 l)) :=
      fun i l hil => hq.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ l)) (hq.1.ne hil)
    have h1 : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, ∀ (c : FiniteChartCode)
        (β : Fin q.1 → Fin c.blocks), GoodCode κ c → Function.Injective β →
        z ∈ ⋃ bound, stableChartEvent x.primary c bound →
        (∀ i, BlockProtects g x c (β i) (protectedBall (q.2 i)) z) →
        ∃ ν : Fin q.1 → Measure SurfaceProfiles, (∀ i, IsProbabilityMeasure (ν i)) ∧
          (condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law (surfaceInput x z.1)).map
            (fun v i => restrictProfiles (protectedBall (q.2 i)) v) = Measure.pi ν := by
      refine ae_all_iff.2 fun c => ae_all_iff.2 fun β => ?_
      by_cases hc : GoodCode κ c ∧ Function.Injective β
      swap; · exact .of_forall fun z h1 h2 => (hc ⟨h1,h2⟩).elim
      have h2 := chart_rule hC hx hg hc.1.1 (N c) (hN c hc.1) hc.2
        (K := fun i => protectedBall (q.2 i)) (fun i => hball _) (R := fun i _ _ => R (q.2 i)) fun i => hR _
      filter_upwards [ae_imp_of_ae_restrict h2] with z hz _ _ h3 h4
      refine ⟨_, fun i => ?_, hz h3 h4⟩
      exact (Measure.isProbabilityMeasure_map_iff
        (((hR (q.2 i)).1 c (β i)).comp measurable_prodMk_left).aemeasurable).2 inferInstance
    filter_upwards [covering_charts hx.1 hs g (fun i => hball (q.2 i)) hd, Measure.ae_ae_of_ae_prod h1]
      with ω ⟨c, β, hc, hβ, hpos⟩ h2 _ _
    obtain ⟨m, hm, hm'⟩ : ∃ m, ((ω,m) ∈ ⋃ bound, stableChartEvent x.primary c bound ∧
        ∀ i, BlockProtects g x c (β i) (protectedBall (q.2 i)) (ω,m)) ∧ _ :=
      ((frequently_ae_iff.2 hpos).and_eventually h2).exists
    exact hm' c β hc hβ hm.1 hm.2
  filter_upwards [hall, hcomp] with ω hω hc n t ht hd
  obtain ⟨ν, hν, he⟩ := hω ⟨n,t⟩ ht hd
  have hc' : condDistrib (fun ω i => restrictProfiles (protectedBall i) (surfaceProfiles g x T ω))
      (surfaceInput x) x.primary.law (surfaceInput x ω) =
      (condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law (surfaceInput x ω)).map
        fun v i => restrictProfiles (protectedBall i) v := by
    rw [Kernel.map_apply _ hJ] at hc; exact hc
  rw [hc', Measure.map_map (by fun_prop) hJ]
  have hm : ∀ i, ((condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law
      (surfaceInput x ω)).map fun v i => restrictProfiles (protectedBall i) v).map (fun z => z (t i)) = ν i := by
    intro i
    rw [Measure.map_map (measurable_pi_apply _) hJ, ← (measurePreserving_eval ν i).map_eq, ← he,
      Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.2 fun i => hk _)]
    rfl
  simp only [hm]
  exact he

/-- Lemma 7.20, products, for both kinds of surfaces, from a supply of charts. -/
theorem product_of_supply (hC : ChartsFromInput) (hE : E7_2_embedded_actual)
    (hr : L7_20_readout_actual) (hB : SurfaceBlockExtractionExists)
    (hs : ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
      IsSurface κ x → ChartSupply κ x.primary) : L7_20_product_actual := by
  intro κ Ω _ x _ T hx hT hl g hg
  obtain ⟨Φ, hΦ⟩ := hr
  obtain ⟨r, Ω', _, y, L, hrm, _, hlaw, hy⟩ :=
    hB κ Ω x T (stageReaders Φ T) hx hT hl fun j c b => hΦ.1 _ c b
  have hy' : IsSurfaceBlocks (κ.restrict r) y (T.restrict r) (stageReaders Φ (T.restrict r)) L := hy
  obtain ⟨hyp, hyX⟩ := P589.SurfaceInputMeasurable_of (κ.restrict r) Ω' y hy.1
  have hX := (P589.SurfaceInputMeasurable_of κ Ω x hx).2
  obtain ⟨N, hN, _, hNr⟩ := hE L.reference
  have hmain := product_on_blocks hC hΦ hy' hg N
    (fun c hc => hNr (κ.restrict r) Ω' y (T.restrict r) _ L hy rfl c hc.1 hc.2) (hs _ Ω' y hy.1)
  have hJ : Measurable fun (p : SurfaceInput × (ReadChart → SurfaceProfiles)) =>
      (p.1,fun i : ℕ => restrictProfiles (protectedBall i) (p.2 g)) := by
    unfold restrictProfiles; fun_prop
  have hZ : ∀ {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {T : CostUnits}, HasSurfaceLimits x T →
      Measurable fun ω (i : ℕ) => restrictProfiles (protectedBall i) (surfaceProfiles g x T ω) := by
    intro Ω _ x T h
    have := (h g).2.1
    unfold restrictProfiles; fun_prop
  refine products_congr y.primary.law x.primary.law hyX hX (hZ hy.2.2.1).aemeasurable
    (hZ hl).aemeasurable ?_ hmain
  have h1 := congrArg (fun μ => μ.map fun (p : SurfaceInput × (ReadChart → SurfaceProfiles)) =>
      (p.1,fun i : ℕ => restrictProfiles (protectedBall i) (p.2 g))) hlaw
  have a1 : AEMeasurable (fun ω => (surfaceInput y ω,fun g => surfaceProfiles g y (T.restrict r) ω))
      y.primary.law := hyX.prodMk (measurable_pi_iff.2 fun g => (hy.2.2.1 g).2.1).aemeasurable
  have a2 : AEMeasurable (fun ω => (surfaceInput x ω,fun g => surfaceProfiles g x T ω))
      x.primary.law := hX.prodMk (measurable_pi_iff.2 fun g => (hl g).2.1).aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable hJ.aemeasurable a1,
    AEMeasurable.map_map_of_aemeasurable hJ.aemeasurable a2] at h1
  exact h1

/-- Lemma 7.20, products, pp.127-128. -/
theorem L7_20_product_actual_plan (g1 : CriticalFK.I01.FiniteChartCompilation) (g2 : Gap2) (g3 : Gap3)
    (h1 : CriticalFK.I01.ChartsFromInput) (h2 : CriticalFK.I01.E7_2_embedded_actual)
    (h3 : CriticalFK.I01.L7_20_readout_actual) (h4 : CriticalFK.I01.SurfaceBlockExtractionExists)
    (h5 : CriticalFK.I01.U7_11a) (h6 : CriticalFK.I01.U7_11a_first) :
    CriticalFK.I01.L7_20_product_actual := by
  refine product_of_supply h1 h2 h3 h4 fun κ Ω _ x hx => ?_
  cases κ with
  | free => exact supply_free g1 h5 h6 x hx
  | unit n => exact supply_unit g2 g3 n x hx

#print axioms L7_20_product_actual_plan
end CriticalFK.P865.Products
