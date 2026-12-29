import CriticalFK.P1622Use
import CriticalFK.P1622Balls
import CriticalFK.P1625Main

/-! P1998: `P1622.TwinKernels` from the six pieces of P887, `I01.ChartsFromInput` and `I01.E7_2_embedded_actual`: the proofs of `P1625.payload_units` and `P1625.moved_kernels`
with two charts. New is only that the kernels read a chart through its local type. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1998
open I01 P701

/-- `P1625.payload_units`, with kernels which are the same for charts of one local type. -/
theorem units_same (h1 : P887.Companions) (h2 : P887.MovedCodes) (h3 : P887.MoveDensity) (h4 : P887.MoveBorel)
    (h5 : P887.MovesExhaust) (h6 : P887.MoveLimit) (hE : E7_2_embedded_actual)
    {κ κ' : SurfaceKind} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
    {y : RawSurfaceData Ω'} {T T' : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} {N : BlockLimits Ω'} {r : ℝ}
    (hr : 0 < r) (hF : P887.LocalFamily F) (hx : IsSurfaceBlocks κ x T F L) (hy : IsSurfaceBlocks κ' y T' F N)
    (hratio : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 r)) :
    ∃ M M' : (c : FiniteChartCode) → Fin c.blocks → Kernel EntryData BlockPayload,
      (∀ c b, IsMarkovKernel (M c b)) ∧ (∀ c b, IsMarkovKernel (M' c b)) ∧
      (∀ c b c' b', SameLocal ⟨c,b⟩ ⟨c',b'⟩ → M c b = M c' b') ∧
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
  refine ⟨M, M', hM, hM', fun c b c' b' h => hMs c b c' b' h (P887.reference_same hF hx h), fun c hc hR => ⟨hMr κ Ω x T _ L hx rfl c hc fun _ _ => hR,
    hMr' κ' Ω' y T' _ N hy rfl c hc fun _ _ => hR, fun b => ?_⟩⟩
  have hent : Measurable fun z => entryData c b (N.cut c z) :=
    ((hMr' κ' Ω' y T' _ N hy rfl c hc fun _ _ => hR).1 b).comp (hy.2.2.2.2.2.1.2.1 c)
  refine (ae_allCharts _ c _).2 fun bound => ?_
  have hk := P887.kernel_rescaled hr hp.2.2.1 hx₁ hy₁ (P887.rescaled_of h2 h3 h4 h5 h6 hp) M M'
    (fun c b c' b' hs he => hMs c b c' b' hs (by rw [← hL]; exact he))
    (fun c hc => hMr .free Ω₁ x₁ T₁ F₁ L₁ hx₁ hL c hc (by simp))
    (fun c hc => hMr' .free Ω₂ y₁ T₂ F₁ N₁ hy₁ hN c hc (by simp)) hc b bound
  exact ae_of_ae_map hent.aemeasurable ((hac c hc (fun _ _ => hR) b bound).ae_le hk)


/-- `P1625.places_of_pieces` for twins. -/
theorem places_of_twins {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {z a : ℂ} (ha : a ≠ 0)
    {c c' : FiniteChartCode} {b : Fin c.blocks} {b' : Fin c'.blocks} {s : Ω × MosaicMarks} {s' : Ω' × MosaicMarks}
    (h : ∀ r, pieceSet y c' b' s' r = affineSphere z a ⁻¹' pieceSet x c b s r) :
    blockPlaces .marks y c' b' s' = P1625.movedPlaces z a (blockPlaces .marks x c b s) := by
  rw [blockPlaces_eq, blockPlaces_eq]
  funext r i
  unfold P1625.movedPlaces
  rw [h r]
  simp only [P1625.meets_moved z ha, decide_eq_true_eq]

theorem TwinKernels_of (h1 : CriticalFK.P887.Gap1) (h2 : CriticalFK.P887.Gap2) (h3 : CriticalFK.P887.Gap3) (h4 : CriticalFK.P887.Gap4) (h5 : CriticalFK.P887.Gap5)
    (h6 : CriticalFK.P887.Gap6) (hC : CriticalFK.I01.ChartsFromInput) (hE : CriticalFK.I01.E7_2_embedded_actual) : CriticalFK.P1622.TwinKernels := by
  intro κ κ' Ω Ω' _ _ x y _ _ Φ T L N t hΦ hmov hx hy ht hr z a K U ha hK _ Λ _ h1' h2'
  obtain ⟨M, M', hM, hM', hMs, hrule⟩ := units_same h1 h2 h3 h4 h5 h6 hE ht (P887.stage_local hΦ.2.1 T) hx hy hr
  obtain ⟨R, hR, hRm⟩ := hmov .marks (by decide) K hK
  have hRb : Measurable R := hR.1 ⟨⟨0,[]⟩,[],[],[],[[]]⟩ ⟨0,by simp [FiniteChartCode.blocks]⟩
  have hAK : IsCompact ((fun w : ℂ => z + a * w) '' K) := hK.image (by fun_prop)
  -- x with the moved reading
  have ax := all_charts hx (K := (fun w : ℂ => z + a * w) '' K)
    (A := fun c b s => condDistrib (fun ω => movedProfiles z a K (surfaceProfiles .marks x T ω)) (surfaceInput x)
      x.primary.law (surfaceInput x s.1) = (M c b (entryData c b (L.cut c s))).map
        fun u => R (P1625.movedSignature z a (localSignature .marks x L c b s),u))
    fun c hc hres b => P1625.reading_rule hC hx (by decide) hc (M c) (hrule c hc hres).1 hAK
      (R := fun v => R (P1625.movedSignature z a v.1,v.2))
      (hRb.comp (((P1625.movedSignature_measurable z a).comp measurable_fst).prodMk measurable_snd))
      (movedProfiles_measurable z a K) b (hRm z a ha κ Ω x T L hx c hc b)
  -- y with the plain one
  have ay := all_charts hy (K := K)
    (A := fun c b s => condDistrib (fun ω => restrictProfiles K (surfaceProfiles .marks y T ω)) (surfaceInput y)
      y.primary.law (surfaceInput y s.1) = ((M c b (convertEntry t⁻¹ (entryData c b (N.cut c s)))).map
        (convertPayload t)).map fun u => R (localSignature .marks y N c b s,u))
    fun c hc hres b => by
      filter_upwards [P1625.reading_rule hC hy (g := .marks) (by decide) hc (M' c) (hrule c hc hres).2.1 hK hRb
        (P704.restrictProfiles_measurable K) b (hR.2.2 κ' Ω' y T N hy c hc b), (hrule c hc hres).2.2 b] with s h3 h4 h5
      rw [h3 h5, h4]
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (h1'.ae_le ax),
    ae_of_ae_map measurable_snd.aemeasurable (h2'.ae_le ay)] with q qx qy
  rintro ⟨⟨c, b⟩, ⟨c', b'⟩, ⟨⟨hc, hres, -⟩, ⟨hc', hres', -⟩, hl, g1, g2, -, hp, -⟩, he⟩
  rw [qx c b hc hres g1, qy c' b' hc' hres' g2, ← hMs c b c' b' hl]
  have he' : entryData c' b' (N.cut c' q.2) = convertEntry t (entryData c b (L.cut c q.1)) := he
  have hs : localSignature .marks y N c' b' q.2 =
      convertSignature t (P1625.movedSignature z a (localSignature .marks x L c b q.1)) :=
    Prod.ext (P1622.localNumber_eq hl).symm (Prod.ext he' (places_of_twins ha hp))
  have hsec : ∀ σ : LocalSignature, Measurable fun u : BlockPayload => R (σ,u) := fun σ =>
    hRb.comp measurable_prodMk_left
  rw [hs, he', P597.convertEntry_inv t ht, Measure.map_map (hsec _) (P597.measurable_convertPayload t ht)]
  congr 1
  funext u
  exact hR.2.1 t ht c b _ u

end CriticalFK.P1998
#print axioms CriticalFK.P1998.TwinKernels_of
