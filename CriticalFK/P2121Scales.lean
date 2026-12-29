import CriticalFK.P2121Near
import CriticalFK.P1955
import CriticalFK.P1956
import CriticalFK.P1402Links
import CriticalFK.P563Axes
import CriticalFK.P551Final

/-! P2121: almost all limit scales of the actual charts are typical: this holds under every limit of the reference laws (P1955, P1956), and
by Lemma 7.16 the actual limit has a density with respect to the reference limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2121
open I01 P1923 P563

theorem typical_reference {c : FiniteChartCode} (hc : c.Separable) {P : ℕ → ℝ} (hP : ∀ j, 1 < P j) (ht : Tendsto P atTop atTop)
    {R₀ : Measure ChartScales} (hR : S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀) :
    ∀ᵐ s ∂(R₀), Typical c s := by
  have h1 := fun w hw => P1955.Gap1_of c hc 0 P hP ht w hw R₀ hR
  have h2 := (P1956.Gap2_of c hc 0 P hP ht).2 R₀ hR
  have h3 : ∀ᵐ s ∂(R₀), ∀ w ∈ bridgeForms c, lin c w s ≠ 0 :=
    (ae_ball_iff (bridgeForms_finite c).countable).2 fun w hw => by
      rw [ae_iff]; simpa using h1 w (bridgeForms_ne w hw)
  have h4 : ∀ᵐ s ∂(R₀), lin c (centralForm c) s ≠ 0 := by
    rw [ae_iff]; simpa using h1 _ (P1960.forms_ne hc _ (.inl rfl))
  have h5 : ∀ᵐ s ∂(R₀), ¬ s ∈ ({s | lin c (centralForm c) s ≠ 0} \ Calm c) := measure_eq_zero_iff_ae_notMem.1 h2
  filter_upwards [h3, h4, h5] with s a b d
  exact ⟨by by_contra h; exact d ⟨b, h⟩, a⟩

/-- **Almost all scales are typical.** -/
theorem typical_ae (h16 : I01.L7_16_actual) (hcomplete : I01.CompletionLimitExists) (hB : I01.BlockReadoutBorel)
    {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} (hex : IsBlockExtraction p F L)
    {c : FiniteChartCode} (hc : c.Separable) (bound : ℕ) :
    ∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), Typical c s := by
  have hlarge : ∀ᶠ j in atTop, 1 < p.scale j :=
    (tendsto_atTop.1 hex.1.1.1 2).mono fun j hj => lt_of_lt_of_le (by norm_num) hj
  obtain ⟨n, hn⟩ := eventually_atTop.1 hlarge
  let q := padPrimary p n
  let G : I01.LocalReaders := fun j => F (max n j)
  have hq : I01.IsBlockExtraction q G L := blockExtraction_pad p F L n hex
  have hq1 : ∀ j, 1 < q.scale j := fun j => hn _ (le_max_left n j)
  obtain ⟨N, hN⟩ := hcomplete Ω q G L hq c hc bound
  have hD := h16 Ω q G L hq c hc bound N hN hq1
  have hR := P1402.scales_limit hB q G L hq c N.reference hN.2.1
  have h1 := typical_reference hc hq1 hq.1.1.1 hR
  have hm : Measurable fun e : ChartRecord c => e.1.1 := measurable_fst.comp measurable_fst
  have hac : N.actual.map (fun e => e.1.1) ≪ N.reference.map fun e => e.1.1 := by
    rw [completion_density q G c bound N hD]
    exact (withDensity_absolutelyContinuous _ _).map hm
  have he : N.actual.map (fun e => e.1.1) = (limitChartMeasure p c bound).map (fun z => (L.cut c z).1) := by
    have h := congrArg (fun μ => μ.map Prod.fst) hN.2.2.2.1
    have hz : Measurable (fun z => ((L.cut c z).1, fun b => L.actual c b z)) :=
      (hq.2.2.2.2.1 c).fst.prodMk (Measurable.of_eval (hq.2.2.2.1 c))
    rw [Measure.map_map measurable_fst (hm.prodMk measurable_snd), Measure.map_map measurable_fst hz,
      limitChartMeasure_pad] at h
    exact h
  exact he ▸ hac.ae_le h1

end CriticalFK.P2121
