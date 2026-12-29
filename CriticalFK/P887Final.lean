import CriticalFK.P887Gaps
import CriticalFK.P701Measure

/-! P887. Lemma 7.21 for the profile kernels, and `P597.Gap6` with the ratio of the scales. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P887
open I01

theorem rescaled_of (h2 : MovedCodes) (h3 : MoveDensity) (h4 : MoveBorel) (h5 : MovesExhaust)
    (h6 : MoveLimit) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {F : LocalReaders} {L : BlockLimits Ω}
    {N : BlockLimits Ω'} {r : ℝ} (hp : FreePair x y F L N r) : Rescaled x y L N r :=
  h6 Ω Ω' x y F L N r hp fun _ hc b bound => approximated_of h2 h3 h4 h5 hp hc b bound

theorem stage_local {Φ : UnitReading} (hΦ : LocalUnitReading Φ) (T : CostUnits) :
    LocalFamily (stageReaders Φ T) := fun _ c b c' b' h => hΦ _ c b c' b' h

/-- The law of the profiles given X, at a sample where block b covers K. -/
theorem profile_rule (hC : ChartsFromInput) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} [IsFiniteMeasure x.primary.law] {T : CostUnits} {Φ : UnitReading}
    {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T (stageReaders Φ T) L) {g : ReadChart}
    (hg : g ≠ .finite) {K : Set ℂ} (hK : IsCompact K) {c : FiniteChartCode} (hc : c.Separable)
    (M : Fin c.blocks → Kernel EntryData BlockPayload) [∀ b, IsMarkovKernel (M b)]
    (hM : P596.ProductRule x L c M) {R : LocalSignature × BlockPayload → SurfaceProfiles}
    (hRm : Measurable R) (hR : ReadsProfiles Φ g K fun _ _ => R) (b : Fin c.blocks) :
    ∀ᵐ z ∂allChartMeasure x.primary c, BlockProtects g x c b K z →
      condDistrib (fun ω => restrictProfiles K (surfaceProfiles g x T ω)) (surfaceInput x)
        x.primary.law (surfaceInput x z.1) =
      (M b (entryData c b (L.cut c z))).map fun u => R (localSignature g x L c b z,u) := by
  have hX := (P589.SurfaceInputMeasurable_of κ Ω x hx.1).2
  have hV : Measurable (surfaceProfiles g x T) := (hx.2.2.1 g).2.1
  have hk : Measurable (restrictProfiles K) := by unfold restrictProfiles; fun_prop
  have h1 := P596.chart_rule hC hx hg hc M hM (ι := Unit) (β := fun _ => b)
    (fun _ _ _ => rfl) (K := fun _ => K) (fun _ => hK) (R := fun _ _ _ => R) (fun _ => hR)
  have h2 : ∀ᵐ z ∂allChartMeasure x.primary c,
      condDistrib (fun ω => restrictProfiles K (surfaceProfiles g x T ω)) (surfaceInput x)
        x.primary.law (surfaceInput x z.1) =
      (condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law (surfaceInput x z.1)).map
        (restrictProfiles K) := by
    have h := ae_of_ae_map hX (condDistrib_comp hX hV.aemeasurable hk)
    have h' := Measure.quasiMeasurePreserving_fst (μ := x.primary.law) (ν := mosaicMarkLaw) |>.ae h
    refine ae_restrict_of_ae ?_
    filter_upwards [h'] with z hz
    rw [Kernel.map_apply _ hk] at hz
    exact hz
  filter_upwards [h1, h2] with z h1 h2 hz
  have h3 := congrArg (fun μ => μ.map fun f : Unit → SurfaceProfiles => f ()) (h1 fun _ => hz)
  have hj : Measurable fun (v : SurfaceProfiles) (_ : Unit) => restrictProfiles K v :=
    measurable_pi_iff.2 fun _ => hk
  have hu : Measurable fun u => R (localSignature g x L c b z,u) := hRm.comp measurable_prodMk_left
  have hp : IsProbabilityMeasure ((M b (entryData c b (L.cut c z))).map
      fun u => R (localSignature g x L c b z,u)) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).2 inferInstance
  simp only [Measure.map_map (measurable_pi_apply ()) hj] at h3
  rw [h2]
  refine Eq.trans h3 ?_
  exact (measurePreserving_eval (fun _ : Unit => (M b (entryData c b (L.cut c z))).map
      fun u => R (localSignature g x L c b z,u)) ()).map_eq

/-- One kernel for the first scale whose converted copy serves the second one. -/
theorem common_kernel (h1 : Companions)
    (hres : ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
      {y : RawSurfaceData Ω'} {F : LocalReaders} {L : BlockLimits Ω} {N : BlockLimits Ω'} {r : ℝ},
      FreePair x y F L N r → Rescaled x y L N r)
    (hC : ChartsFromInput) (hE : E7_2_embedded_actual)
    (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') [IsFiniteMeasure x.primary.law]
    [IsFiniteMeasure y.primary.law] (Φ : UnitReading) (T : CostUnits) (L : BlockLimits Ω)
    (N : BlockLimits Ω') (r : ℝ) (hr : 0 < r) (hΦ : IsProfileReading Φ)
    (hx : IsSurfaceBlocks κ x T (stageReaders Φ T) L)
    (hy : IsSurfaceBlocks κ' y T (stageReaders Φ T) N)
    (hratio : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 r))
    (g : ReadChart) (hg : g ≠ .finite) (K : Set ℂ) (hK : IsCompact K) :
    ∃ Z : Kernel LocalSignature SurfaceProfiles, IsMarkovKernel Z ∧ P597.ProfileRep κ x T L g K Z ∧
      P597.ProfileRep κ' y T N g K
        (Z.comap (P597.signatureEquiv r hr).symm (P597.signatureEquiv r hr).symm.measurable) := by
  have hF := stage_local hΦ.2.1 T
  -- free surfaces with these reference laws
  have hfree : ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (x₁ : RawSurfaceData Ω₁) (y₁ : RawSurfaceData Ω₂) (F₁ : LocalReaders) (L₁ : BlockLimits Ω₁)
      (N₁ : BlockLimits Ω₂), FreePair x₁ y₁ F₁ L₁ N₁ r ∧ L₁.reference = L.reference ∧
        N₁.reference = N.reference ∧
        ∀ c : FiniteChartCode, c.Separable → (∀ n, κ' = .unit n → c.HasReservoir) →
          ∀ (b : Fin c.blocks) (bound : ℕ),
            (limitChartMeasure y.primary c bound).map (fun z => entryData c b (N.cut c z)) ≪
              (limitChartMeasure y₁.primary c bound).map (fun z => entryData c b (N₁.cut c z)) := by
    by_cases hκ : κ = .free ∧ κ' = .free
    · obtain ⟨rfl, rfl⟩ := hκ
      exact ⟨Ω, Ω', _, _, x, y, _, L, N, ⟨hr, hratio, hF, ⟨T, hx⟩, T, hy⟩, rfl, rfl,
        fun _ _ _ _ _ => Measure.AbsolutelyContinuous.rfl⟩
    · exact h1 κ κ' Ω Ω' x y T T _ L N r hF hx hy hr hratio (by tauto)
  obtain ⟨Ω₁, Ω₂, _, _, x₁, y₁, F₁, L₁, N₁, hp, hL, hN, hac⟩ := hfree
  obtain ⟨T₁, hx₁⟩ := hp.2.2.2.1
  obtain ⟨T₂, hy₁⟩ := hp.2.2.2.2
  obtain ⟨M, hM, hMs, hMr⟩ := hE L.reference
  obtain ⟨M', hM', -, hMr'⟩ := hE N.reference
  obtain ⟨R, hR⟩ := hΦ.2.2 g hg K hK
  have hRm : Measurable R := hR.1 ⟨⟨0,[]⟩,[],[],[],[[]]⟩ ⟨0,by simp [FiniteChartCode.blocks]⟩
  have := P596.typeKernel_markov M hM hRm
  let Z : Kernel LocalSignature SurfaceProfiles :=
    P596.glueKernel (fun σ : LocalSignature => σ.1) measurable_fst (P596.typeKernel M R)
  have hZ : ∀ (c : FiniteChartCode) (b : Fin c.blocks) (σ : LocalSignature),
      σ.1 = localNumber ⟨c,b⟩ → Z σ = (M c b σ.2.1).map fun u => R (σ,u) := by
    intro c b σ hσ
    obtain ⟨q, hq, hs⟩ := P596.localNumber_spec ⟨c,b⟩
    have h4 : M c b = M q.1 q.2 := hMs c b q.1 q.2 hs (reference_same hF hx hs)
    change P596.typeKernel M R σ.1 σ = _
    rw [hσ, ← hq, P596.typeKernel_encode M hM hRm, ← h4]
  refine ⟨Z, inferInstance, ?_, ?_⟩
  · intro c hc hcr b
    filter_upwards [profile_rule hC hx hg hK hc (M c) (hMr κ Ω x T _ L hx rfl c hc hcr) hRm hR b]
      with z hz hpz
    rw [hz hpz, hZ c b _ rfl]
    rfl
  · intro c hc hcr b
    have hrule := hMr' κ' Ω' y T _ N hy rfl c hc hcr
    have hent : Measurable fun z => entryData c b (N.cut c z) :=
      (hrule.1 b).comp (hy.2.2.2.2.2.1.2.1 c)
    have hker : ∀ᵐ z ∂allChartMeasure y.primary c, M' c b (entryData c b (N.cut c z)) =
        (M c b (convertEntry r⁻¹ (entryData c b (N.cut c z)))).map (convertPayload r) := by
      refine (ae_allCharts _ c _).2 fun bound => ?_
      have hk := kernel_rescaled hr hp.2.2.1 hx₁ hy₁ (hres hp) M M'
        (fun c b c' b' hs he => hMs c b c' b' hs (by rw [← hL]; exact he))
        (fun c hc => hMr .free Ω₁ x₁ T₁ F₁ L₁ hx₁ hL c hc (by simp))
        (fun c hc => hMr' .free Ω₂ y₁ T₂ F₁ N₁ hy₁ hN c hc (by simp)) hc b bound
      exact ae_of_ae_map hent.aemeasurable ((hac c hc hcr b bound).ae_le hk)
    filter_upwards [profile_rule hC hy hg hK hc (M' c) hrule hRm hR b, hker] with z hz hkz hpz
    rw [hz hpz, hkz, Kernel.comap_apply]
    let σ := localSignature g y N c b z
    change _ = Z (convertSignature r⁻¹ σ)
    have hu : Measurable fun u => R (σ,u) := hRm.comp measurable_prodMk_left
    rw [hZ c b (convertSignature r⁻¹ σ) rfl]
    refine (Measure.map_map hu (P597.measurable_convertPayload r hr)).trans ?_
    change Measure.map _ (M c b (convertEntry r⁻¹ (entryData c b (N.cut c z)))) =
      Measure.map _ (M c b (convertEntry r⁻¹ (entryData c b (N.cut c z))))
    congr 1
    funext u
    have h5 := hR.2.1 r hr c b (convertSignature r⁻¹ σ) u
    have h6 : convertSignature r (convertSignature r⁻¹ σ) = σ :=
      (P597.signatureEquiv r hr).apply_symm_apply σ
    rw [h6] at h5
    exact h5

/-- L7.21 for the profile kernels. Neither the reference comparison of 7.21 nor a patching
of versions is used. -/
theorem L7_21_kernels_of (h1 : Companions) (h2 : MovedCodes) (h3 : MoveDensity) (h4 : MoveBorel)
    (h5 : MovesExhaust) (h6 : MoveLimit) (hC : ChartsFromInput) (hE : E7_2_embedded_actual) :
    L7_21_kernels_actual := by
  intro κ κ' Ω Ω' _ _ x y _ _ Φ T L N r hΦ hx hy hr hratio g hg K hK
  obtain ⟨Z, hZ, a, b⟩ := common_kernel h1 (fun hp => rescaled_of h2 h3 h4 h5 h6 hp) hC hE κ κ'
    Ω Ω' x y Φ T L N r hr hΦ hx hy hratio g hg K hK
  refine ⟨Z, _, hZ, inferInstance, fun σ => ?_, a, b⟩
  rw [Kernel.comap_apply]
  exact congrArg Z ((P597.signatureEquiv r hr).symm_apply_apply σ)

/-- `P597.Gap6` with one more hypothesis, the ratio of the scales. Its only user,
`I01.L7_21_kernels_actual`, has it. -/
def Gap6_repaired : Prop :=
  E7_2_embedded_actual →
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') [IsFiniteMeasure x.primary.law]
    [IsFiniteMeasure y.primary.law] (Φ : UnitReading) (T : CostUnits) (L : BlockLimits Ω)
    (N : BlockLimits Ω') (r : ℝ) (hr : 0 < r), IsProfileReading Φ →
    IsSurfaceBlocks κ x T (stageReaders Φ T) L →
    IsSurfaceBlocks κ' y T (stageReaders Φ T) N →
    Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 r) →
    (∀ c : FiniteChartCode, c.Separable → ∀ b,
      S13.L7_21_reference (L.reference c b) (N.reference c b)
        (P597.parameterEquiv r hr) (P597.payloadEquiv r hr)) →
    ∀ g, g ≠ ReadChart.finite → ∀ K : Set ℂ, IsCompact K →
    ∀ μ ν : Measure LocalSignature, IsFiniteMeasure μ → IsFiniteMeasure ν →
    P597.SignatureControl κ x T L g K μ → P597.SignatureControl κ' y T N g K ν →
    ∀ Q Q' : Kernel LocalSignature SurfaceProfiles, IsMarkovKernel Q → IsMarkovKernel Q' →
    P597.ProfileRep κ x T L g K Q → P597.ProfileRep κ' y T N g K Q' →
    P597.OverlapCompatible μ ν (P597.signatureEquiv r hr) Q Q'

/-- Two versions of the profile kernel agree almost everywhere for the signature measure. -/
theorem version_unique {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    [IsFiniteMeasure x.primary.law] {T : CostUnits} {L : BlockLimits Ω} {g : ReadChart}
    {K : Set ℂ} {μ : Measure LocalSignature} (hμ : P597.SignatureControl κ x T L g K μ)
    {Q Z : Kernel LocalSignature SurfaceProfiles} [IsMarkovKernel Q] [IsMarkovKernel Z]
    (hQ : P597.ProfileRep κ x T L g K Q) (hZ : P597.ProfileRep κ x T L g K Z) :
    ∀ᵐ σ ∂μ, Q σ = Z σ := by
  have hm : MeasurableSet {σ | Q σ = Z σ} := by
    exact (measurable_id.prodMk measurable_id) (P701.kernel_eq_measurable Q Z)
  refine (hμ.1 _ hm.compl).2 fun c hc hcr b => ?_
  filter_upwards [hQ c hc hcr b, hZ c hc hcr b] with z a a' hz hn
  exact hn ((a hz).symm.trans (a' hz))

theorem Gap6_repaired_of (h1 : Companions) (h2 : MovedCodes) (h3 : MoveDensity) (h4 : MoveBorel)
    (h5 : MovesExhaust) (h6 : MoveLimit) (hC : ChartsFromInput) : Gap6_repaired := by
  intro hE κ κ' Ω Ω' _ _ x y _ _ Φ T L N r hr hΦ hx hy hratio _ g hg K hK μ ν hμ hν cμ cν
    Q Q' hQ hQ' rQ rQ'
  obtain ⟨Z, hZ, a, b⟩ := common_kernel h1 (fun hp => rescaled_of h2 h3 h4 h5 h6 hp) hC hE κ κ'
    Ω Ω' x y Φ T L N r hr hΦ hx hy hratio g hg K hK
  have e1 : ∀ᵐ σ ∂μ, Q σ = Z σ := version_unique cμ rQ a
  have e2 : ∀ᵐ σ ∂ν, Q' σ = Z ((P597.signatureEquiv r hr).symm σ) := by
    filter_upwards [version_unique cν rQ' b] with σ hσ
    rw [hσ, Kernel.comap_apply]
  unfold P597.OverlapCompatible
  intro ν₀
  have : IsFiniteMeasure ν₀ := inferInstance
  have hs : ∀ (α β : Measure LocalSignature) [IsFiniteMeasure α] [IsFiniteMeasure β]
      (p : LocalSignature → Prop), α ≪ α + β → (∀ᵐ σ ∂α, p σ) →
      ∀ᵐ σ ∂α + β, α.rnDeriv (α + β) σ = 0 ∨ p σ := by
    intro α β _ _ p hac hp
    have hfin : IsFiniteMeasure (α + β) := inferInstance
    have hd : α.HaveLebesgueDecomposition (α + β) :=
      Measure.haveLebesgueDecomposition_of_finiteMeasure
    have hw := Measure.withDensity_rnDeriv_eq α (α + β) hac
    have hp : ∀ᵐ σ ∂(α + β).withDensity (α.rnDeriv (α + β)), p σ := by rw [hw]; exact hp
    rw [ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at hp
    filter_upwards [hp] with σ hσ
    exact or_iff_not_imp_left.2 hσ
  have e2' : ∀ᵐ σ ∂ν₀, Q' (P597.signatureEquiv r hr σ) = Z σ := by
    refine ((P597.signatureEquiv r hr).symm.measurableEmbedding.ae_map_iff).2 ?_
    filter_upwards [e2] with σ hσ
    rw [MeasurableEquiv.apply_symm_apply]
    exact hσ
  have a1 := hs μ ν₀ _ (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)) e1
  have a2 := hs ν₀ μ _ (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)) e2'
  rw [add_comm ν₀ μ] at a2
  filter_upwards [a1, a2] with σ h1 h2
  rcases h1 with h1 | h1
  · exact .inl h1
  · rcases h2 with h2 | h2
    · exact .inr (.inl h2)
    · exact .inr (.inr (h1.trans h2.symm))

end CriticalFK.P887
