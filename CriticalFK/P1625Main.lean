import CriticalFK.P1625Rule
import CriticalFK.P887Plan
import CriticalFK.P701Conv
import CriticalFK.P701Kernel

/-! P1625: Lemmas 7.20 and 7.21 for tests moved by w ↦ z + a w (`P701.MovedKernels` with the repaired readings). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1625
open I01

/-- The repaired statement from the change of unit for the payload kernels (`payload_units`). Both conditional laws are the
law of ONE map R under ONE kernel: entries are converted by t, places are moved by the similarity. -/
theorem moved_kernels (hC : ChartsFromInput)
    (hU : ∀ {κ κ' : SurfaceKind} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
      {y : RawSurfaceData Ω'} {T T' : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} {N : BlockLimits Ω'} {r : ℝ},
      0 < r → P887.LocalFamily F → IsSurfaceBlocks κ x T F L → IsSurfaceBlocks κ' y T' F N →
      Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 r) →
      ∃ M M' : (c : FiniteChartCode) → Fin c.blocks → Kernel EntryData BlockPayload,
        (∀ c b, IsMarkovKernel (M c b)) ∧ (∀ c b, IsMarkovKernel (M' c b)) ∧
        ∀ c : FiniteChartCode, c.Separable → c.HasReservoir →
          P596.ProductRule x L c (M c) ∧ P596.ProductRule y N c (M' c) ∧
          ∀ b, ∀ᵐ z ∂allChartMeasure y.primary c, M' c b (entryData c b (N.cut c z)) =
            (M c b (convertEntry r⁻¹ (entryData c b (N.cut c z)))).map (convertPayload r)) :
    MovedKernels_repaired := by
  intro κ κ' Ω Ω' _ _ x y _ _ Φ T L N t hΦ hmov hx hy ht hr z a K U ha hK _ Λ _ h1 h2
  obtain ⟨M, M', hM, hM', hrule⟩ := hU ht (P887.stage_local hΦ.2.1 T) hx hy hr
  obtain ⟨R, hR, hRm⟩ := hmov .marks (by decide) K hK
  have hRb : Measurable R := hR.1 ⟨⟨0,[]⟩,[],[],[],[[]]⟩ ⟨0,by simp [FiniteChartCode.blocks]⟩
  have hAK : IsCompact ((fun w : ℂ => z + a * w) '' K) := hK.image (by fun_prop)
  -- x with the moved reading
  have ax := P701.all_charts hx (K := (fun w : ℂ => z + a * w) '' K)
    (A := fun c b s => condDistrib (fun ω => movedProfiles z a K (surfaceProfiles .marks x T ω)) (surfaceInput x)
      x.primary.law (surfaceInput x s.1) = (M c b (entryData c b (L.cut c s))).map
        fun u => R (movedSignature z a (localSignature .marks x L c b s),u))
    fun c hc hres b => reading_rule hC hx (by decide) hc (M c) (hrule c hc hres).1 hAK
      (R := fun v => R (movedSignature z a v.1,v.2))
      (hRb.comp (((movedSignature_measurable z a).comp measurable_fst).prodMk measurable_snd))
      (P701.movedProfiles_measurable z a K) b (hRm z a ha κ Ω x T L hx c hc b)
  -- y with the plain one
  have ay := P701.all_charts hy (K := K)
    (A := fun c b s => condDistrib (fun ω => restrictProfiles K (surfaceProfiles .marks y T ω)) (surfaceInput y)
      y.primary.law (surfaceInput y s.1) = ((M c b (convertEntry t⁻¹ (entryData c b (N.cut c s)))).map
        (convertPayload t)).map fun u => R (localSignature .marks y N c b s,u))
    fun c hc hres b => by
      filter_upwards [reading_rule hC hy (g := .marks) (by decide) hc (M' c) (hrule c hc hres).2.1 hK hRb
        (P704.restrictProfiles_measurable K) b (hR.2.2 κ' Ω' y T N hy c hc b), (hrule c hc hres).2.2 b] with s h3 h4 h5
      rw [h3 h5, h4]
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (h1.ae_le ax),
    ae_of_ae_map measurable_snd.aemeasurable (h2.ae_le ay)] with q qx qy
  rintro ⟨c, b, ⟨hc, hres, g1, g2, -, hp, -⟩, he⟩
  rw [qx c b hc hres g1, qy c b hc hres g2]
  have he' : entryData c b (N.cut c q.2) = convertEntry t (entryData c b (L.cut c q.1)) := he
  have hs : localSignature .marks y N c b q.2 =
      convertSignature t (movedSignature z a (localSignature .marks x L c b q.1)) :=
    Prod.ext rfl (Prod.ext he' (places_of_pieces ha hp))
  have hsec : ∀ σ : LocalSignature, Measurable fun u : BlockPayload => R (σ,u) := fun σ =>
    hRb.comp measurable_prodMk_left
  rw [hs, he', P597.convertEntry_inv t ht, Measure.map_map (hsec _) (P597.measurable_convertPayload t ht)]
  congr 1
  funext u
  exact hR.2.1 t ht c b _ u

/-- **`P701.Gap6` with the repaired readings**, from (7.2), `ChartsFromInput` and the six pieces of P887 for the change
of the perimeter unit. -/
theorem Gap6_repaired_of (h1 : P887.Gap1) (h2 : P887.Gap2) (h3 : P887.Gap3) (h4 : P887.Gap4) (h5 : P887.Gap5)
    (h6 : P887.Gap6) (hC : CriticalFK.I01.ChartsFromInput) (hE : CriticalFK.I01.E7_2_embedded_actual) :
    MovedKernels_repaired :=
  moved_kernels hC fun hr hF hx hy hq => payload_units h1 h2 h3 h4 h5 h6 hE hr hF hx hy hq

#print axioms Gap6_repaired_of

end CriticalFK.P1625
