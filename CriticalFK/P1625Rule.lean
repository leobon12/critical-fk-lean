import CriticalFK.P1625Defs
import CriticalFK.P887Final

/-! P1625: the conditional law given X of a Borel function of the profiles which one block reads, and the change of
the perimeter unit for the kernels of the payloads. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1625
open I01

/-- If block b reads G(profiles) from signature and payload wherever it covers K, the law of G(profiles) given X is the
law of this reading under the kernel of b. -/
theorem reading_rule (hC : ChartsFromInput) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} [IsFiniteMeasure x.primary.law] {T : CostUnits} {F : LocalReaders}
    {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T F L) {g : ReadChart} (hg : g ≠ .finite)
    {c : FiniteChartCode} (hc : c.Separable) (M : Fin c.blocks → Kernel EntryData BlockPayload)
    [∀ b, IsMarkovKernel (M b)] (hM : P596.ProductRule x L c M) {K : Set ℂ} (hK : IsCompact K)
    {R : LocalSignature × BlockPayload → SurfaceProfiles} (hR : Measurable R)
    {G : SurfaceProfiles → SurfaceProfiles} (hG : Measurable G) (b : Fin c.blocks)
    (hread : ∀ᵐ z ∂allChartMeasure x.primary c, BlockProtects g x c b K z →
      R (localSignature g x L c b z,(L.actual c b z).2) = G (surfaceProfiles g x T z.1)) :
    ∀ᵐ z ∂allChartMeasure x.primary c, BlockProtects g x c b K z →
      condDistrib (fun ω => G (surfaceProfiles g x T ω)) (surfaceInput x) x.primary.law (surfaceInput x z.1) =
        (M b (entryData c b (L.cut c z))).map fun u => R (localSignature g x L c b z,u) := by
  have hX := (P589.SurfaceInputMeasurable_of κ Ω x hx.1).2
  have hV : Measurable (surfaceProfiles g x T) := (hx.2.2.1 g).2.1
  obtain ⟨⟨S, hS, hSe⟩, ⟨C, hCm, hCe⟩, hW⟩ := hC κ Ω x T _ L hx c hc
  obtain ⟨⟨W, hWm, hWe⟩, hS'⟩ := hW g hg b
  obtain ⟨S', hS'm, hS'e⟩ := hS' K hK
  have hcomp : ∀ᵐ z ∂allChartMeasure x.primary c,
      condDistrib (fun ω => G (surfaceProfiles g x T ω)) (surfaceInput x) x.primary.law (surfaceInput x z.1) =
      (condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law (surfaceInput x z.1)).map G := by
    have h := ae_of_ae_map hX (condDistrib_comp hX hV.aemeasurable hG)
    have h' := Measure.quasiMeasurePreserving_fst (μ := x.primary.law) (ν := mosaicMarkLaw) |>.ae h
    refine ae_restrict_of_ae ?_
    filter_upwards [h'] with z hz
    rw [Kernel.map_apply _ hG] at hz
    exact hz
  suffices h : ∀ᵐ z ∂allChartMeasure x.primary c, BlockProtects g x c b K z →
      (condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law (surfaceInput x z.1)).map G =
        (M b (entryData c b (L.cut c z))).map fun u => R (localSignature g x L c b z,u) by
    filter_upwards [h, hcomp] with z h1 h2 hz
    rw [h2, h1 hz]
  rw [ae_allCharts]
  intro bound
  have hfin : IsFiniteMeasure (limitChartMeasure x.primary c bound) :=
    (hx.2.2.2.2.2.1.2.2 c bound).2.1
  have hYm : Measurable fun z => (L.actual c b z).2 := (hx.2.2.2.2.2.1.1 c b).snd
  let e : SurfaceInput × MosaicMarks → EntryData := entryData c b ∘ C
  have hem : Measurable e := (hM.1 b).comp hCm
  let k : Kernel (SurfaceInput × MosaicMarks) BlockPayload := (M b).comap e hem
  let h : (SurfaceInput × MosaicMarks) × BlockPayload → SurfaceProfiles :=
    fun q => R ((localNumber ⟨c,b⟩,e q.1,W q.1),q.2)
  have hh : Measurable h := hR.comp
    ((measurable_const.prodMk ((hem.comp measurable_fst).prodMk (hWm.comp measurable_fst))).prodMk measurable_snd)
  have ha : limitChartMeasure x.primary c bound ≪ allChartMeasure x.primary c :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _ (subset_iUnion _ bound))
  have hw : AEMeasurable (markedInput x) (limitChartMeasure x.primary c bound) :=
    ((hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable).mono_measure Measure.restrict_le_self
  have hE : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, z ∈ stableChartEvent x.primary c bound ↔
      (surfaceInput x z.1,z.2) ∈ S ∩ {a | ∀ i ∈ a.2.2, i ≤ bound} := by
    filter_upwards [hSe] with z hz
    rw [P596.stable_iff, hz]
    rfl
  have hlaw : (limitChartMeasure x.primary c bound).map (fun z => (markedInput x z,(L.actual c b z).2)) =
        ((limitChartMeasure x.primary c bound).map (markedInput x)) ⊗ₘ k := by
    refine Measure.ext_prod_iff.2 fun {B} {V} hB hV' => ?_
    rw [Measure.map_apply_of_aemeasurable (hw.prodMk hYm.aemeasurable) (hB.prod hV'),
      Measure.compProd_apply_prod hB hV', Measure.restrict_map_of_aemeasurable hw hB,
      lintegral_map' (k.measurable_coe hV').aemeasurable (hw.mono_measure Measure.restrict_le_self)]
    have hr := hM.2 bound (B ×ˢ univ) (hB.prod .univ) (fun b' => if b' = b then V else univ)
      (fun b' => by split_ifs; exacts [hV', .univ])
    simp only [mem_prod, mem_univ, and_true] at hr
    have e1 : (fun z => (markedInput x z,(L.actual c b z).2)) ⁻¹' B ×ˢ V =
        {z | markedInput x z ∈ B ∧ ∀ b', (L.actual c b' z).2 ∈ if b' = b then V else univ} := by
      ext z
      simp only [mem_preimage, mem_prod, mem_ofPred_eq]
      refine and_congr_right fun _ => ⟨fun hz b' => ?_, fun hz => by simpa using hz b⟩
      by_cases hb : b' = b
      · subst hb; simpa using hz
      · simp [hb]
    rw [e1, hr]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ha.ae_le hCe)] with z hz
    rw [Finset.prod_eq_single b (by intro b' _ hb; simp [hb]) (by simp), hz]
    simp [k, e]
  have hfin' : IsFiniteMeasure ((x.primary.law.prod mosaicMarkLaw).restrict
      (stableChartEvent x.primary c bound)) := hfin
  have hmain := P596.kernel_of_payload x.primary.law mosaicMarkLaw hX hV.aemeasurable
    (E := stableChartEvent x.primary c bound) (hS.inter (P596.measurable_bounded bound)) hE k
    (Y := fun z => (L.actual c b z).2) hYm.aemeasurable hlaw hh hG (S' := S') hS'm ?_
  · filter_upwards [hmain, ha.ae_le hS'e, ha.ae_le hWe, ha.ae_le hCe] with z hz h1 h2 h3 hp
    refine (hz (h1.1 hp)).trans ?_
    simp only [localSignature, h2, h3]
    rfl
  · filter_upwards [ha.ae_le hread, ha.ae_le hS'e, ha.ae_le hWe, ha.ae_le hCe] with z h0 h1 h2 h3 hp
    refine Eq.trans ?_ (h0 (h1.2 hp))
    simp only [localSignature, h2, h3]
    rfl

/-- Kernels of the payloads of two surfaces on scales of ratio r: that of y is that of x in the new unit. From the pieces
of P887 (its proof of Lemma 7.21) and (7.2). -/
theorem payload_units (h1 : P887.Companions) (h2 : P887.MovedCodes) (h3 : P887.MoveDensity) (h4 : P887.MoveBorel)
    (h5 : P887.MovesExhaust) (h6 : P887.MoveLimit) (hE : E7_2_embedded_actual)
    {κ κ' : SurfaceKind} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
    {y : RawSurfaceData Ω'} {T T' : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} {N : BlockLimits Ω'} {r : ℝ}
    (hr : 0 < r) (hF : P887.LocalFamily F) (hx : IsSurfaceBlocks κ x T F L) (hy : IsSurfaceBlocks κ' y T' F N)
    (hratio : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 r)) :
    ∃ M M' : (c : FiniteChartCode) → Fin c.blocks → Kernel EntryData BlockPayload,
      (∀ c b, IsMarkovKernel (M c b)) ∧ (∀ c b, IsMarkovKernel (M' c b)) ∧
      ∀ c : FiniteChartCode, c.Separable → c.HasReservoir →
        P596.ProductRule x L c (M c) ∧ P596.ProductRule y N c (M' c) ∧
        ∀ b, ∀ᵐ z ∂allChartMeasure y.primary c, M' c b (entryData c b (N.cut c z)) =
          (M c b (convertEntry r⁻¹ (entryData c b (N.cut c z)))).map (convertPayload r) := by
  have hfree : ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (x₁ : RawSurfaceData Ω₁) (y₁ : RawSurfaceData Ω₂) (F₁ : LocalReaders) (L₁ : BlockLimits Ω₁)
      (N₁ : BlockLimits Ω₂), P887.FreePair x₁ y₁ F₁ L₁ N₁ r ∧ L₁.reference = L.reference ∧
        N₁.reference = N.reference ∧
        ∀ c : FiniteChartCode, c.Separable → (∀ n, κ' = .unit n → c.HasReservoir) →
          ∀ (b : Fin c.blocks) (bound : ℕ),
            (limitChartMeasure y.primary c bound).map (fun z => entryData c b (N.cut c z)) ≪
              (limitChartMeasure y₁.primary c bound).map (fun z => entryData c b (N₁.cut c z)) := by
    by_cases hκ : κ = .free ∧ κ' = .free
    · obtain ⟨rfl, rfl⟩ := hκ
      exact ⟨Ω, Ω', _, _, x, y, _, L, N, ⟨hr, hratio, hF, ⟨T, hx⟩, T', hy⟩, rfl, rfl,
        fun _ _ _ _ _ => Measure.AbsolutelyContinuous.rfl⟩
    · exact h1 κ κ' Ω Ω' x y T T' _ L N r hF hx hy hr hratio (by tauto)
  obtain ⟨Ω₁, Ω₂, _, _, x₁, y₁, F₁, L₁, N₁, hp, hL, hN, hac⟩ := hfree
  obtain ⟨T₁, hx₁⟩ := hp.2.2.2.1
  obtain ⟨T₂, hy₁⟩ := hp.2.2.2.2
  obtain ⟨M, hM, hMs, hMr⟩ := hE L.reference
  obtain ⟨M', hM', -, hMr'⟩ := hE N.reference
  refine ⟨M, M', hM, hM', fun c hc hR => ⟨hMr κ Ω x T _ L hx rfl c hc fun _ _ => hR,
    hMr' κ' Ω' y T' _ N hy rfl c hc fun _ _ => hR, fun b => ?_⟩⟩
  have hent : Measurable fun z => entryData c b (N.cut c z) :=
    ((hMr' κ' Ω' y T' _ N hy rfl c hc fun _ _ => hR).1 b).comp (hy.2.2.2.2.2.1.2.1 c)
  refine (ae_allCharts _ c _).2 fun bound => ?_
  have hk := P887.kernel_rescaled hr hp.2.2.1 hx₁ hy₁ (P887.rescaled_of h2 h3 h4 h5 h6 hp) M M'
    (fun c b c' b' hs he => hMs c b c' b' hs (by rw [← hL]; exact he))
    (fun c hc => hMr .free Ω₁ x₁ T₁ F₁ L₁ hx₁ hL c hc (by simp))
    (fun c hc => hMr' .free Ω₂ y₁ T₂ F₁ N₁ hy₁ hN c hc (by simp)) hc b bound
  exact ae_of_ae_map hent.aemeasurable ((hac c hc (fun _ _ => hR) b bound).ae_le hk)

end CriticalFK.P1625
