import CriticalFK.P53Probability
import IGBlueprint.Lib.N21_2MeasureLimit

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P53

theorem tendstoInMeasure_iff_sequences {Ω ι : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Ω → ℝ} {g : Ω → ℝ} :
    TendstoInMeasure P f l g ↔
      ∀ a : ℕ → ι, Tendsto a atTop l → TendstoInMeasure P (fun n => f (a n)) atTop g := by
  refine ⟨fun H a ha => H.comp ha, fun H ε hε => ?_⟩
  exact Filter.tendsto_iff_seq_tendsto.2 fun a ha => H a ha ε hε

theorem tendstoInMeasure_binop {Ω ι : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι} [l.IsCountablyGenerated]
    {f g : ι → Ω → ℝ} {F G : Ω → ℝ}
    (hf : ∀ i, AEMeasurable (f i) P) (hg : ∀ i, AEMeasurable (g i) P)
    (Hf : TendstoInMeasure P f l F) (Hg : TendstoInMeasure P g l G)
    {b : ℝ × ℝ → ℝ} (hb : Continuous b) :
    TendstoInMeasure P (fun i ω => b (f i ω, g i ω)) l (fun ω => b (F ω, G ω)) := by
  apply tendstoInMeasure_iff_sequences.2
  intro a ha
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (hb.measurable.comp_aemeasurable ((hf _).prodMk (hg _))).aestronglyMeasurable)).2
  intro s hs
  obtain ⟨t, ht, Ht⟩ := (Hf.comp (ha.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨u, hu, Hu⟩ := (Hg.comp (ha.comp (hs.comp ht).tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨t ∘ u, ht.comp hu, ?_⟩
  filter_upwards [Ht, Hu] with ω hω hω'
  exact hb.continuousAt.tendsto.comp ((hω.comp hu.tendsto_atTop).prodMk_nhds hω')

theorem tendstoInMeasure_ae_eventually_eq {Ω ι : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι} [l.IsCountablyGenerated]
    {f g : ι → Ω → ℝ} {F : Ω → ℝ}
    (hg : ∀ i, AEMeasurable (g i) P)
    (H : TendstoInMeasure P f l F)
    (he : ∀ᵐ ω ∂P, ∀ᶠ i in l, f i ω = g i ω) :
    TendstoInMeasure P g l F := by
  apply tendstoInMeasure_iff_sequences.2
  intro a ha
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hg _).aestronglyMeasurable)).2
  intro s hs
  obtain ⟨t, ht, Ht⟩ := (H.comp (ha.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨t, ht, ?_⟩
  filter_upwards [Ht, he] with ω hω heω
  exact hω.congr' ((ha.comp (hs.comp ht).tendsto_atTop).eventually heω)

theorem tendstoInMeasure_map_iff {Ω Y ι : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {X : Ω → Y} (hX : Measurable X)
    {l : Filter ι} [l.IsCountablyGenerated] {f : ι → Y → ℝ} {g : Y → ℝ}
    (hf : ∀ i, AEMeasurable (f i) (P.map X)) (hg : AEMeasurable g (P.map X)) :
    TendstoInMeasure (P.map X) f l g ↔
      TendstoInMeasure P (fun i ω => f i (X ω)) l (fun ω => g (X ω)) := by
  rw [tendstoInMeasure_iff_sequences, tendstoInMeasure_iff_sequences]
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro _
  exact Lib.N21_2.tendstoInMeasure_map_iff_ae hX (fun n => hf (a n)) hg

theorem tendstoInMeasure_of_ae {Ω ι : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Ω → ℝ} {F : Ω → ℝ} (hf : ∀ i, AEMeasurable (f i) P)
    (H : ∀ᵐ ω ∂P, Tendsto (fun i => f i ω) l (𝓝 (F ω))) :
    TendstoInMeasure P f l F := by
  apply tendstoInMeasure_iff_sequences.2
  intro a ha
  exact tendstoInMeasure_of_tendsto_ae (fun n => (hf _).aestronglyMeasurable)
    (H.mono fun ω hω => hω.comp ha)

theorem tendstoInMeasure_constant {Ω ι : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι} [l.IsCountablyGenerated]
    {f : Ω → ℝ} (hf : AEMeasurable f P) : TendstoInMeasure P (fun _ => f) l f :=
  tendstoInMeasure_of_ae (fun _ => hf) (ae_of_all _ fun _ => tendsto_const_nhds)

end CriticalFK.P53
