import CriticalFK.P1998Kernels
import CriticalFK.P597Kernels

/-! K20: `P1622.TwinKernels` from named steps. `P1998.TwinKernels_of` and `P1625.Gap6_repaired_of` ask for `P887.Gap1` to `P887.Gap6`, the first
round of P887, which nobody proves. The second round is finished (`P597.L7_21_kernels_actual_of`): for two blocks of one local type `P887.common_posterior` gives ONE kernel P with
M = P on almost all entries of x and M' = P in converted units on almost all entries of y. That is enough: a coupled sample avoids the null sets of both sides. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.K20
open I01 P701

/-- The named steps which stand in `P597.L7_21_kernels_actual_of`, without Lemma 7.20 and 7.15 on density. -/
theorem twins_eq (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hd : L7_15_dense_actual) : P887.Twins fun U V => U = V :=
  P887.twins_equal (P1785.Gap8_of h1 h3) (P1825.Gap9_of h1 h3 hd) (P1825.Gap10_of h1 h3 hd)

/-- The kernels of (7.2) of two surfaces are, for any two charts of one local type, one kernel in converted units on the entries which occur. -/
theorem units_twins (hT : P887.Twins fun U V => U = V) (hP : P887.FreePartner) (hR : L7_15_readers) (hfac : U7_4_factorization_actual) (hB : BlockReadoutBorel)
    (h16 : L7_16_actual) (hN : CompletionLimitExists) (h21 : L7_21_actual) (hE : E7_2_embedded_actual)
    {κ κ' : SurfaceKind} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
    {y : RawSurfaceData Ω'} {T T' : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} {N : BlockLimits Ω'} {r : ℝ}
    (hr : 0 < r) (hF : P887.LocalFamily F) (hx : IsSurfaceBlocks κ x T F L) (hy : IsSurfaceBlocks κ' y T' F N)
    (hratio : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 r)) :
    ∃ (M M' : (c : FiniteChartCode) → Fin c.blocks → Kernel EntryData BlockPayload) (P : LocalChartType → LocalChartType → Kernel EntryData BlockPayload),
      (∀ c b, IsMarkovKernel (M c b)) ∧ (∀ c b, IsMarkovKernel (M' c b)) ∧
      (∀ c : FiniteChartCode, c.Separable → c.HasReservoir → P596.ProductRule x L c (M c) ∧ P596.ProductRule y N c (M' c)) ∧
      ∀ e e' : LocalChartType, e.1.Separable → e.1.HasReservoir → e'.1.Separable → e'.1.HasReservoir → SameLocal e e' →
        (∀ᵐ z ∂allChartMeasure x.primary e.1, M e.1 e.2 (entryData e.1 e.2 (L.cut e.1 z)) = P e e' (entryData e.1 e.2 (L.cut e.1 z))) ∧
        ∀ᵐ z ∂allChartMeasure y.primary e'.1, M' e'.1 e'.2 (entryData e'.1 e'.2 (N.cut e'.1 z)) =
          (P e e' (convertEntry r⁻¹ (entryData e'.1 e'.2 (N.cut e'.1 z)))).map (convertPayload r) := by
  obtain ⟨Ω₁, _, x₁, T₁, F₁, L₁, fL, hx₁, eL, acx⟩ := P887.partner hP hF hx
  obtain ⟨Ω₂, _, y₁, T₂, F₂, N₁, fN, hy₁, eN, acy⟩ := P887.partner hP hF hy
  obtain ⟨M, hM, -, hMr⟩ := hE L.reference
  obtain ⟨M', hM', -, hMr'⟩ := hE N.reference
  have hrefs : ∀ c : FiniteChartCode, c.Separable → ∀ b, S13.L7_21_reference (L.reference c b) (N.reference c b) (P597.parameterEquiv r hr) (P597.payloadEquiv r hr) := by
    intro c hc b
    obtain ⟨s,u,hs,hu,h⟩ := h21 x.primary.scale y.primary.scale r hr
      (P597.surface_scale_tendsto κ x hx.1) (P597.surface_scale_tendsto κ' y hy.1) hratio
      F hx.2.2.2.1 c hc b (L.reference c b) (N.reference c b) (hx.2.2.2.2.1 c b).2 (hy.2.2.2.2.1 c b).2
    have es : s = P597.parameterEquiv r hr := MeasurableEquiv.ext (funext hs)
    have eu : u = P597.payloadEquiv r hr := MeasurableEquiv.ext (funext hu)
    simpa only [es,eu] using h.2.1
  have key : ∀ e e' : LocalChartType, ∃ P : Kernel EntryData BlockPayload,
      e.1.Separable → e.1.HasReservoir → e'.1.Separable → e'.1.HasReservoir → SameLocal e e' →
        (∀ᵐ z ∂allChartMeasure x.primary e.1, M e.1 e.2 (entryData e.1 e.2 (L.cut e.1 z)) = P (entryData e.1 e.2 (L.cut e.1 z))) ∧
        ∀ᵐ z ∂allChartMeasure y.primary e'.1, M' e'.1 e'.2 (entryData e'.1 e'.2 (N.cut e'.1 z)) =
          (P (convertEntry r⁻¹ (entryData e'.1 e'.2 (N.cut e'.1 z)))).map (convertPayload r) := by
    rintro ⟨c,b⟩ ⟨c',b'⟩
    by_cases h : (c.Separable ∧ c.HasReservoir) ∧ (c'.Separable ∧ c'.HasReservoir) ∧ SameLocal ⟨c,b⟩ ⟨c',b'⟩
    swap
    · exact ⟨0, fun a1 a2 a3 a4 a5 => (h ⟨⟨a1,a2⟩,⟨a3,a4⟩,a5⟩).elim⟩
    obtain ⟨⟨hc,hcr⟩,⟨hc',hcr'⟩,hs⟩ := h
    have rx := hMr κ Ω x T _ L hx rfl c hc fun _ _ => hcr
    have ry := hMr' κ' Ω' y T' _ N hy rfl c' hc' fun _ _ => hcr'
    have rx₁ := hMr .free Ω₁ x₁ T₁ F₁ L₁ hx₁ eL c hc (by simp)
    have ry₁ := hMr' .free Ω₂ y₁ T₂ F₂ N₁ hy₁ eN c' hc' (by simp)
    have href : S13.L7_21_reference (L₁.reference c b) (N₁.reference c' b') (P597.parameterEquiv r hr)
        (P597.payloadEquiv r hr) := by
      rw [eL, eN, ← P887.reference_same hF hy hs]
      exact hrefs c hc b
    obtain ⟨P, -, p1, p2⟩ := P887.common_posterior hT hR hfac hB h16 hN hr hx₁ hy₁ hc hc' hs href (M c) (M' c') rx₁ ry₁
    refine ⟨P, fun _ _ _ _ _ => ⟨?_,?_⟩⟩
    · have hent : Measurable fun z => entryData c b (L.cut c z) := (rx.1 b).comp (hx.2.2.2.2.2.1.2.1 c)
      exact (ae_allCharts _ c _).2 fun bound => ae_of_ae_map hent.aemeasurable ((acx c hc (fun _ _ => hcr) b bound).ae_le (p1 bound))
    · have hent : Measurable fun z => entryData c' b' (N.cut c' z) := (ry.1 b').comp (hy.2.2.2.2.2.1.2.1 c')
      exact (ae_allCharts _ c' _).2 fun bound => ae_of_ae_map hent.aemeasurable ((acy c' hc' (fun _ _ => hcr') b' bound).ae_le (p2 bound))
  choose P hPk using key
  exact ⟨M, M', P, hM, hM', fun c hc hc' => ⟨hMr κ Ω x T _ L hx rfl c hc fun _ _ => hc', hMr' κ' Ω' y T' _ N hy rfl c hc fun _ _ => hc'⟩, hPk⟩

/-- **`P1622.TwinKernels` from named steps.** -/
theorem TwinKernels_closed (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hd : CriticalFK.I01.L7_15_dense_actual)
    (hfam : CriticalFK.I01.SurfaceFamilyExists) (hblk : CriticalFK.I01.SurfaceBlockExtractionExists) (hC : CriticalFK.I01.ChartsFromInput)
    (hR : CriticalFK.I01.L7_15_readers) (hf : CriticalFK.I01.U7_4_factorization_actual) (hB : CriticalFK.I01.BlockReadoutBorel) (h16 : CriticalFK.I01.L7_16_actual)
    (hN : CriticalFK.I01.CompletionLimitExists) (h21 : CriticalFK.I01.L7_21_actual) (hE : CriticalFK.I01.E7_2_embedded_actual) : CriticalFK.P1622.TwinKernels := by
  intro κ κ' Ω Ω' _ _ x y _ _ Φ T L N t hΦ hmov hx hy ht hr z a K U ha hK _ Λ _ h1' h2'
  obtain ⟨M, M', P, hM, hM', hrule, hP⟩ := units_twins (twins_eq h1 h3 hd) (P1784.Gap7_closed h1 h3 hfam hblk) hR hf hB h16 hN h21 hE ht
    (P887.stage_local hΦ.2.1 T) hx hy hr
  obtain ⟨R, hR, hRm⟩ := hmov .marks (by decide) K hK
  have hRb : Measurable R := hR.1 ⟨⟨0,[]⟩,[],[],[],[[]]⟩ ⟨0,by simp [FiniteChartCode.blocks]⟩
  have hAK : IsCompact ((fun w : ℂ => z + a * w) '' K) := hK.image (by fun_prop)
  -- x with the moved reading
  have ax := all_charts hx (K := (fun w : ℂ => z + a * w) '' K)
    (A := fun c b s => condDistrib (fun ω => movedProfiles z a K (surfaceProfiles .marks x T ω)) (surfaceInput x)
      x.primary.law (surfaceInput x s.1) = (M c b (entryData c b (L.cut c s))).map
        (fun u => R (P1625.movedSignature z a (localSignature .marks x L c b s),u)) ∧
      ∀ e' : LocalChartType, e'.1.Separable → e'.1.HasReservoir → SameLocal ⟨c,b⟩ e' →
        M c b (entryData c b (L.cut c s)) = P ⟨c,b⟩ e' (entryData c b (L.cut c s)))
    fun c hc hres b => by
      have k : ∀ᵐ s ∂allChartMeasure x.primary c, ∀ e' : LocalChartType, e'.1.Separable → e'.1.HasReservoir → SameLocal ⟨c,b⟩ e' →
          M c b (entryData c b (L.cut c s)) = P ⟨c,b⟩ e' (entryData c b (L.cut c s)) := by
        refine ae_all_iff.2 fun e' => ?_
        by_cases h : e'.1.Separable ∧ e'.1.HasReservoir ∧ SameLocal ⟨c,b⟩ e'
        · exact (hP ⟨c,b⟩ e' hc hres h.1 h.2.1 h.2.2).1.mono fun s hs _ _ _ => hs
        · exact ae_of_all _ fun s a1 a2 a3 => (h ⟨a1,a2,a3⟩).elim
      filter_upwards [P1625.reading_rule hC hx (by decide) hc (M c) (hrule c hc hres).1 hAK
        (R := fun v => R (P1625.movedSignature z a v.1,v.2))
        (hRb.comp (((P1625.movedSignature_measurable z a).comp measurable_fst).prodMk measurable_snd))
        (movedProfiles_measurable z a K) b (hRm z a ha κ Ω x T L hx c hc b), k] with s h3 h4 h5
      exact ⟨h3 h5, h4⟩
  -- y with the plain one
  have ay := all_charts hy (K := K)
    (A := fun c b s => condDistrib (fun ω => restrictProfiles K (surfaceProfiles .marks y T ω)) (surfaceInput y)
      y.primary.law (surfaceInput y s.1) = (M' c b (entryData c b (N.cut c s))).map (fun u => R (localSignature .marks y N c b s,u)) ∧
      ∀ e : LocalChartType, e.1.Separable → e.1.HasReservoir → SameLocal e ⟨c,b⟩ →
        M' c b (entryData c b (N.cut c s)) = (P e ⟨c,b⟩ (convertEntry t⁻¹ (entryData c b (N.cut c s)))).map (convertPayload t))
    fun c hc hres b => by
      have k : ∀ᵐ s ∂allChartMeasure y.primary c, ∀ e : LocalChartType, e.1.Separable → e.1.HasReservoir → SameLocal e ⟨c,b⟩ →
          M' c b (entryData c b (N.cut c s)) = (P e ⟨c,b⟩ (convertEntry t⁻¹ (entryData c b (N.cut c s)))).map (convertPayload t) := by
        refine ae_all_iff.2 fun e => ?_
        by_cases h : e.1.Separable ∧ e.1.HasReservoir ∧ SameLocal e ⟨c,b⟩
        · exact (hP e ⟨c,b⟩ h.1 h.2.1 hc hres h.2.2).2.mono fun s hs _ _ _ => hs
        · exact ae_of_all _ fun s a1 a2 a3 => (h ⟨a1,a2,a3⟩).elim
      filter_upwards [P1625.reading_rule hC hy (g := .marks) (by decide) hc (M' c) (hrule c hc hres).2 hK hRb
        (P704.restrictProfiles_measurable K) b (hR.2.2 κ' Ω' y T N hy c hc b), k] with s h3 h4 h5
      exact ⟨h3 h5, h4⟩
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (h1'.ae_le ax),
    ae_of_ae_map measurable_snd.aemeasurable (h2'.ae_le ay)] with q qx qy
  rintro ⟨⟨c, b⟩, ⟨c', b'⟩, ⟨⟨hc, hres, -⟩, ⟨hc', hres', -⟩, hl, g1, g2, -, hp, -⟩, he⟩
  obtain ⟨qx1, qx2⟩ := qx c b hc hres g1
  obtain ⟨qy1, qy2⟩ := qy c' b' hc' hres' g2
  rw [qx1, qy1, qy2 ⟨c,b⟩ hc hres hl, qx2 ⟨c',b'⟩ hc' hres' hl]
  have he' : entryData c' b' (N.cut c' q.2) = convertEntry t (entryData c b (L.cut c q.1)) := he
  have hs : localSignature .marks y N c' b' q.2 =
      convertSignature t (P1625.movedSignature z a (localSignature .marks x L c b q.1)) :=
    Prod.ext (P1622.localNumber_eq hl).symm (Prod.ext he' (P1998.places_of_twins ha hp))
  have hsec : ∀ σ : LocalSignature, Measurable fun u : BlockPayload => R (σ,u) := fun σ =>
    hRb.comp measurable_prodMk_left
  rw [hs, he', P597.convertEntry_inv t ht, Measure.map_map (hsec _) (P597.measurable_convertPayload t ht)]
  congr 1
  funext u
  exact hR.2.1 t ht c b _ u

end CriticalFK.K20
#print axioms CriticalFK.K20.TwinKernels_closed
