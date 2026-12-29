import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory Filter Topology
namespace CriticalFK.P49

theorem inMeasure_transform {ι Ω E F : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] [NormedAddCommGroup F]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω → E} {Z : Ω → E} (hX : TendstoInMeasure P X l Z)
    {Y : ι → Ω → F} {W : Ω → F}
    (hY : ∀ i, AEStronglyMeasurable (Y i) P)
    (hlim : ∀ᵐ ω ∂P, ∀ (ns : ℕ → ι), Tendsto ns atTop l →
      Tendsto (fun n => X (ns n) ω) atTop (𝓝 (Z ω)) →
      Tendsto (fun n => Y (ns n) ω) atTop (𝓝 (W ω))) :
    TendstoInMeasure P Y l W := by
  intro ε hε
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hae⟩ := (hX.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  apply tendstoInMeasure_of_tendsto_ae (fun n => hY (ns (ms n))) _ ε hε
  filter_upwards [hlim, hae] with ω hl hx
  exact hl (ns ∘ ms) (hns.comp hms.tendsto_atTop) hx

theorem inMeasure_prod {ι Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω → E} {Z : Ω → E} {Y : ι → Ω → F} {W : Ω → F}
    (hX : TendstoInMeasure P X l Z) (hY : TendstoInMeasure P Y l W)
    (hmX : ∀ i, AEStronglyMeasurable (X i) P)
    (hmY : ∀ i, AEStronglyMeasurable (Y i) P) :
    TendstoInMeasure P (fun i ω => (X i ω, Y i ω)) l (fun ω => (Z ω, W ω)) := by
  intro ε hε
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hx⟩ := (hX.comp hns).exists_seq_tendsto_ae
  obtain ⟨ks, hks, hy⟩ := (hY.comp (hns.comp hms.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨ms ∘ ks, ?_⟩
  apply tendstoInMeasure_of_tendsto_ae
    (fun n => (hmX (ns (ms (ks n)))).prodMk (hmY (ns (ms (ks n))))) _ ε hε
  filter_upwards [hx, hy] with ω hxω hyω
  exact (hxω.comp hks.tendsto_atTop).prodMk_nhds hyω

end CriticalFK.P49
