import CriticalFK.P887Same
import CriticalFK.P887Final
import CriticalFK.P597Plan

/-! P887. `P597.Gap6` as typed, without a hypothesis on the ratio of the scales. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P887
open I01

/-- The conclusion of `OverlapCompatible` from a cover of the bad set by two null sets. -/
theorem overlap_of_cover {X : Type} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {G : X → Prop} {U V : Set X} (hcov : ∀ a, ¬ G a → a ∈ U ∨ a ∈ V) (hU : μ U = 0) (hV : ν V = 0) :
    ∀ᵐ a ∂μ + ν, μ.rnDeriv (μ + ν) a = 0 ∨ ν.rnDeriv (μ + ν) a = 0 ∨ G a := by
  have key : ∀ (α : Measure X) [IsFiniteMeasure α] (W : Set X), α W = 0 →
      ∀ᵐ a ∂μ + ν, a ∈ W → α.rnDeriv (μ + ν) a = 0 := by
    intro α _ W hW
    have hm := measurableSet_toMeasurable α W
    have h0 : ∫⁻ a in toMeasurable α W, α.rnDeriv (μ + ν) a ∂(μ + ν) = 0 :=
      le_antisymm ((Measure.setLIntegral_rnDeriv_le _).trans (by rw [measure_toMeasurable, hW])) bot_le
    rw [setLIntegral_eq_zero_iff hm (Measure.measurable_rnDeriv _ _)] at h0
    filter_upwards [h0] with a ha hw
    exact ha (subset_toMeasurable α W hw)
  filter_upwards [key μ U hU, key ν V hV] with a h1 h2
  by_cases h : G a
  · exact .inr (.inr h)
  · rcases hcov a h with hu | hv
    · exact .inl (h1 hu)
    · exact .inr (.inl (h2 hv))

/-- A cover for each pair of codes gives one cover. -/
theorem cover_of_pairs {X I J : Type} {B : Set X} {U V : I → J → Set X} (h : ∀ i j, B ⊆ U i j ∪ V i j) :
    B ⊆ (B ∩ ⋂ i, ⋃ j, U i j) ∪ ⋃ i, ⋂ j, V i j := by
  intro a ha
  by_cases hu : ∀ i, ∃ j, a ∈ U i j
  · exact .inl ⟨ha, mem_iInter.2 fun i => mem_iUnion.2 (hu i)⟩
  · push Not at hu
    obtain ⟨i, hi⟩ := hu
    exact .inr (mem_iUnion.2 ⟨i, mem_iInter.2 fun j => (h i j ha).resolve_left (hi j)⟩)

/-- A free surface with the same reference laws whose entries dominate, for both kinds. -/
theorem partner (hP : FreePartner) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω}
    {T : CostUnits} {F : LocalReaders} {N : BlockLimits Ω} (hF : LocalFamily F) (hy : IsSurfaceBlocks κ y T F N) :
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (y₁ : RawSurfaceData Ω₁) (T₁ : CostUnits) (F₁ : LocalReaders)
      (N₁ : BlockLimits Ω₁), LocalFamily F₁ ∧ IsSurfaceBlocks .free y₁ T₁ F₁ N₁ ∧ N₁.reference = N.reference ∧
      ∀ c : FiniteChartCode, c.Separable → (∀ n, κ = .unit n → c.HasReservoir) → ∀ (b : Fin c.blocks) (bound : ℕ),
        (limitChartMeasure y.primary c bound).map (fun z => entryData c b (N.cut c z)) ≪
          (limitChartMeasure y₁.primary c bound).map (fun z => entryData c b (N₁.cut c z)) := by
  cases κ with
  | free => exact ⟨Ω, _, y, T, F, N, hF, hy, rfl, fun _ _ _ _ _ => .rfl⟩
  | unit n =>
    obtain ⟨Ω₁, m, y₁, T₁, F₁, N₁, h1, h2, h3, h4⟩ := hP n Ω y T F N hF hy
    exact ⟨Ω₁, m, y₁, T₁, F₁, N₁, h1, h2, h3, fun c hc hr => h4 c hc (hr n rfl)⟩

/-- `P597.Gap6` from the common projector and the free partner. -/
theorem Gap6_typed_of (hP : FreePartner) (hT : Twins fun U V => U = V) (hC : ChartsFromInput) (hR : L7_15_readers)
    (hfac : U7_4_factorization_actual) (hB : BlockReadoutBorel) (h16 : L7_16_actual)
    (hcomplete : CompletionLimitExists) : P597.Gap6 := by
  intro hE κ κ' Ω Ω' _ _ x y _ _ Φ T L N r hr hΦ hx hy hrefs g hg K hK μ ν hμ hν cμ cν Q Q' hQ hQ' rQ rQ'
  have hF := stage_local hΦ.2.1 T
  obtain ⟨Ω₁, _, x₁, T₁, F₁, L₁, fL, hx₁, eL, acx⟩ := partner hP hF hx
  obtain ⟨Ω₂, _, y₁, T₂, F₂, N₁, fN, hy₁, eN, acy⟩ := partner hP hF hy
  obtain ⟨M, hM, -, hMr⟩ := hE L.reference
  obtain ⟨M', hM', -, hMr'⟩ := hE N.reference
  obtain ⟨R, hR'⟩ := hΦ.2.2 g hg K hK
  have hRm : Measurable R := hR'.1 ⟨⟨0,[]⟩,[],[],[],[[]]⟩ ⟨0,by simp [FiniteChartCode.blocks]⟩
  let e := P597.signatureEquiv r hr
  let ν₀ := ν.map e.symm
  have : IsFiniteMeasure ν₀ := inferInstance
  let B : Set LocalSignature := {σ | Q σ ≠ Q' (e σ)}
  have hBm : MeasurableSet B :=
    ((measurable_id.prodMk e.measurable) (P701.kernel_eq_measurable Q Q')).compl
  let I : Type := {q : LocalChartType // q.1.Separable ∧ ∀ n, κ = .unit n → q.1.HasReservoir}
  let J : Type := {q : LocalChartType // q.1.Separable ∧ ∀ n, κ' = .unit n → q.1.HasReservoir}
  have hpair : ∀ (i : I) (j : J), ∃ U V : Set LocalSignature, MeasurableSet U ∧ MeasurableSet V ∧ B ⊆ U ∪ V ∧
      (∀ᵐ z ∂allChartMeasure x.primary i.1.1, BlockProtects g x i.1.1 i.1.2 K z →
        localSignature g x L i.1.1 i.1.2 z ∉ U) ∧
      ∀ᵐ z ∂allChartMeasure y.primary j.1.1, BlockProtects g y j.1.1 j.1.2 K z →
        e.symm (localSignature g y N j.1.1 j.1.2 z) ∉ V := by
    rintro ⟨⟨c,b⟩,hc,hcr⟩ ⟨⟨c',b'⟩,hc',hcr'⟩
    by_cases hs : SameLocal ⟨c,b⟩ ⟨c',b'⟩
    swap
    · -- different numbers of local types
      have hm : MeasurableSet {σ : LocalSignature | σ.1 = localNumber ⟨c,b⟩} :=
        measurable_fst (measurableSet_singleton _)
      refine ⟨_, _, hm.compl, hm, fun σ _ => (em _).symm, .of_forall fun z _ h => h rfl, .of_forall fun z _ h => hs ?_⟩
      have h1 : localNumber ⟨c',b'⟩ = localNumber ⟨c,b⟩ := h
      obtain ⟨q, hq, hs1⟩ := P596.localNumber_spec ⟨c,b⟩
      obtain ⟨q', hq', hs2⟩ := P596.localNumber_spec ⟨c',b'⟩
      have : q = q' := Encodable.encode_injective (by rw [hq, hq', h1])
      subst this
      exact same_trans hs1 (same_symm hs2)
    have rx := hMr κ Ω x T _ L hx rfl c hc hcr
    have ry := hMr' κ' Ω' y T _ N hy rfl c' hc' hcr'
    have rx₁ := hMr .free Ω₁ x₁ T₁ F₁ L₁ hx₁ eL c hc (by simp)
    have ry₁ := hMr' .free Ω₂ y₁ T₂ F₂ N₁ hy₁ eN c' hc' (by simp)
    have href : S13.L7_21_reference (L₁.reference c b) (N₁.reference c' b') (P597.parameterEquiv r hr)
        (P597.payloadEquiv r hr) := by
      rw [eL, eN, ← reference_same hF hy hs]
      exact hrefs c hc b
    obtain ⟨P, hPm, p1, p2⟩ := common_posterior hT hR hfac hB h16 hcomplete hr hx₁ hy₁ hc hc' hs href (M c) (M' c')
      rx₁ ry₁
    let H : Kernel LocalSignature SurfaceProfiles := (Kernel.id ×ₖ P.comap (fun σ : LocalSignature => σ.2.1)
      (measurable_fst.comp measurable_snd)).map R
    have : IsMarkovKernel H := Kernel.IsMarkovKernel.map _ hRm
    have hH : ∀ σ, H σ = (P σ.2.1).map fun u => R (σ,u) := by
      intro σ
      rw [Kernel.map_apply _ hRm, Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply,
        Measure.dirac_prod, Measure.map_map hRm measurable_prodMk_left]
      rfl
    have mU : MeasurableSet {σ | Q σ ≠ H σ} :=
      ((measurable_id.prodMk measurable_id) (P701.kernel_eq_measurable Q H)).compl
    have mV : MeasurableSet {σ | Q' (e σ) ≠ H σ} :=
      ((e.measurable.prodMk measurable_id) (P701.kernel_eq_measurable Q' H)).compl
    refine ⟨_, _, mU, mV, fun σ hσ => ?_, ?_, ?_⟩
    · by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
      exact hσ (h.1.trans h.2.symm)
    · have hent : Measurable fun z => entryData c b (L.cut c z) := (rx.1 b).comp (hx.2.2.2.2.2.1.2.1 c)
      have hk : ∀ᵐ z ∂allChartMeasure x.primary c, M c b (entryData c b (L.cut c z)) = P (entryData c b (L.cut c z)) :=
        (ae_allCharts _ c _).2 fun bound => ae_of_ae_map hent.aemeasurable ((acx c hc hcr b bound).ae_le (p1 bound))
      filter_upwards [profile_rule hC hx hg hK hc (M c) rx hRm hR' b, rQ c hc hcr b, hk] with z h1 h2 h3 hz h4
      refine h4 ?_
      rw [← h2 hz, h1 hz, hH, h3]
      rfl
    · have hent : Measurable fun z => entryData c' b' (N.cut c' z) := (ry.1 b').comp (hy.2.2.2.2.2.1.2.1 c')
      have hk : ∀ᵐ z ∂allChartMeasure y.primary c', M' c' b' (entryData c' b' (N.cut c' z)) =
          (P (convertEntry r⁻¹ (entryData c' b' (N.cut c' z)))).map (convertPayload r) :=
        (ae_allCharts _ c' _).2 fun bound =>
          ae_of_ae_map hent.aemeasurable ((acy c' hc' hcr' b' bound).ae_le (p2 bound))
      filter_upwards [profile_rule hC hy hg hK hc' (M' c') ry hRm hR' b', rQ' c' hc' hcr' b', hk] with z h1 h2 h3 hz h4
      refine h4 ?_
      rw [e.apply_symm_apply, ← h2 hz, h1 hz, hH, h3]
      let σ := localSignature g y N c' b' z
      have hu : Measurable fun u => R (σ,u) := hRm.comp measurable_prodMk_left
      refine (Measure.map_map hu (P597.measurable_convertPayload r hr)).trans ?_
      change Measure.map _ (P (convertEntry r⁻¹ (entryData c' b' (N.cut c' z)))) =
        Measure.map _ (P (convertEntry r⁻¹ (entryData c' b' (N.cut c' z))))
      congr 1
      funext u
      have h5 := hR'.2.1 r hr c' b' (convertSignature r⁻¹ σ) u
      have h6 : convertSignature r (convertSignature r⁻¹ σ) = σ := e.apply_symm_apply σ
      rw [h6] at h5
      exact h5
  choose U V mU mV hcov nU nV using hpair
  have hcovB := cover_of_pairs hcov
  refine overlap_of_cover (U := B ∩ ⋂ i, ⋃ j, U i j) (V := ⋃ i, ⋂ j, V i j) (fun σ h => hcovB h) ?_ ?_
  · have hm : MeasurableSet (B ∩ ⋂ i, ⋃ j, U i j) :=
      hBm.inter (MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j => mU i j)
    refine (cμ.1 _ hm).2 fun c hc hcr b => ?_
    filter_upwards [ae_all_iff.2 fun j => nU ⟨⟨c,b⟩,hc,hcr⟩ j] with z hz hpz h
    obtain ⟨j, hj⟩ := mem_iUnion.1 (mem_iInter.1 h.2 ⟨⟨c,b⟩,hc,hcr⟩)
    exact hz j hpz hj
  · refine measure_iUnion_null fun i => ?_
    have hm : MeasurableSet (⋂ j, V i j) := MeasurableSet.iInter fun j => mV i j
    rw [Measure.map_apply e.symm.measurable hm]
    refine (cν.1 _ (e.symm.measurable hm)).2 fun c hc hcr b => ?_
    filter_upwards [nV i ⟨⟨c,b⟩,hc,hcr⟩] with z hz hpz h
    exact hz hpz (mem_iInter.1 h ⟨⟨c,b⟩,hc,hcr⟩)

end CriticalFK.P887
