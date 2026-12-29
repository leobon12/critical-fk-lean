import CriticalFK.P593Seeds
import CriticalFK.P594Topology
import CriticalFK.P589Surface
import CriticalFK.P538NeutralContract

/-! P593: the embedding and the unused marks are drawn from (tree, used marks) alone, for the finite maps. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P593
open I01

/-- Tree, embedding and all marks, from the tree, the used marks, an embedding and fresh seeds. -/
def assemble (c : FiniteChartCode) (v : (S12.PrimaryInput × MosaicMarks) × (EmbeddedPart × Seeds)) : SurfaceInput × MosaicMarks :=
  ((v.1.1,v.2.1),(splice (usedKeys c) v.1.2.1 v.2.2,v.1.2.2))

theorem assemble_measurable (c : FiniteChartCode) : Measurable (assemble c) :=
  (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (((splice_measurable _).comp (measurable_fst.snd.fst.prodMk measurable_snd.snd)).prodMk measurable_fst.snd.snd)

/-- The law of the embedded input and of all marks, given the tree and the used marks. -/
def resample (c : FiniteChartCode) (q : Kernel S12.PrimaryInput EmbeddedPart) :
    Kernel (S12.PrimaryInput × MosaicMarks) (SurfaceInput × MosaicMarks) :=
  (Kernel.id ×ₖ ((q.comap Prod.fst measurable_fst) ×ₖ Kernel.const _ seedsLaw)).map (assemble c)

instance (c q) [IsMarkovKernel q] : IsMarkovKernel (resample c q) := by
  unfold resample; exact Kernel.IsMarkovKernel.map _ (assemble_measurable c)

theorem resample_lintegral (c : FiniteChartCode) (q : Kernel S12.PrimaryInput EmbeddedPart) [IsMarkovKernel q]
    (d : S12.PrimaryInput × MosaicMarks) {f : SurfaceInput × MosaicMarks → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂resample c q d = ∫⁻ e, ∫⁻ s, f (assemble c (d,(e,s))) ∂seedsLaw ∂q d.1 := by
  unfold resample
  rw [Kernel.map_apply _ (assemble_measurable c), lintegral_map hf (assemble_measurable c), Kernel.prod_apply, Kernel.prod_apply,
    Kernel.id_apply, Kernel.comap_apply, Kernel.const_apply]
  have h1 := hf.comp (assemble_measurable c)
  refine (lintegral_prod _ h1.aemeasurable).trans ?_
  rw [lintegral_dirac' _ (Measurable.lintegral_prod_right' h1)]
  exact lintegral_prod _ (h1.comp (measurable_const.prodMk measurable_id)).aemeasurable

section
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem past_aemeasurable (hf : ∀ j, Measurable (x.primary.finite j)) (hX : AEMeasurable (surfaceInput x) x.primary.law) :
    AEMeasurable (neutralPast x) x.primary.law :=
  hX.fst.prodMk (measurable_pi_iff.2 fun j => P538.forgetMarks_measurable.comp (hf j)).aemeasurable

/-- **Neutrality for the finite maps**: a reading of one finite map without its area marks and of the used marks does not see
more of the embedding and of the other marks than the tree and the used marks. -/
theorem neutral_mean [IsProbabilityMeasure x.primary.law] (hf : ∀ j, Measurable (x.primary.finite j))
    (hX : AEMeasurable (surfaceInput x) x.primary.law) {q : Kernel S12.PrimaryInput EmbeddedPart} [IsMarkovKernel q]
    (hq : x.primary.law.map (fun ω => (neutralPast x ω,embeddedPart x ω)) =
      (x.primary.law.map (neutralPast x)) ⊗ₘ q.comap Prod.fst measurable_fst)
    (c : FiniteChartCode) (j : ℕ) {G : UnmarkedSample × MosaicMarks → ℝ≥0∞} (hG : Measurable G)
    {B : Set (SurfaceInput × MosaicMarks)} (hB : MeasurableSet B) :
    ∫⁻ z, G (forgetMarks (x.primary.finite j z.1),usedMarks c z.2) * B.indicator 1 (markedInput x z) ∂x.primary.law.prod mosaicMarkLaw =
      ∫⁻ z, G (forgetMarks (x.primary.finite j z.1),usedMarks c z.2) *
        resample c q ((x.primary.limit z.1).tree,usedMarks c z.2) B ∂x.primary.law.prod mosaicMarkLaw := by
  have hp := past_aemeasurable hf hX
  have hE : AEMeasurable (embeddedPart x) x.primary.law := hX.snd
  have h1 : Measurable (B.indicator (1 : SurfaceInput × MosaicMarks → ℝ≥0∞)) := measurable_one.indicator hB
  have hj : Measurable fun p : S12.PrimaryInput × (ℕ → UnmarkedSample) => p.2 j := (measurable_pi_apply j).comp measurable_snd
  let Ψ : ((S12.PrimaryInput × (ℕ → UnmarkedSample)) × EmbeddedPart) × MosaicMarks → ℝ≥0∞ := fun v =>
    G (v.1.1.2 j,usedMarks c v.2) * B.indicator 1 ((v.1.1.1,v.1.2),v.2)
  have hu := usedMarks_measurable c
  have hΨ : Measurable Ψ := (hG.comp ((hj.comp measurable_fst.fst).prodMk (hu.comp measurable_snd))).mul
    (h1.comp ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd))
  let Θ : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × MosaicMarks → ℝ≥0∞ := fun v =>
    G (v.1.2 j,usedMarks c v.2) * resample c q (v.1.1,usedMarks c v.2) B
  have hΘ : Measurable Θ := (hG.comp ((hj.comp measurable_fst).prodMk (hu.comp measurable_snd))).mul
    (((resample c q).measurable_coe hB).comp (measurable_fst.fst.prodMk (hu.comp measurable_snd)))
  have a1 : AEMeasurable (fun z : Ω × MosaicMarks => ((neutralPast x z.1,embeddedPart x z.1),z.2)) (x.primary.law.prod mosaicMarkLaw) :=
    ((hp.prodMk hE).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
  have a2 : AEMeasurable (fun z : Ω × MosaicMarks => (neutralPast x z.1,z.2)) (x.primary.law.prod mosaicMarkLaw) :=
    (hp.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
  have e1 : ∫⁻ z, Ψ ((neutralPast x z.1,embeddedPart x z.1),z.2) ∂x.primary.law.prod mosaicMarkLaw =
      ∫⁻ p, ∫⁻ e, ∫⁻ m, Ψ ((p,e),m) ∂mosaicMarkLaw ∂q p.1 ∂x.primary.law.map (neutralPast x) := by
    refine (lintegral_prod _ (hΨ.comp_aemeasurable a1)).trans ?_
    have h2 : Measurable fun v => ∫⁻ m, Ψ (v,m) ∂mosaicMarkLaw := hΨ.lintegral_prod_right'
    refine (lintegral_map' (f := fun v => ∫⁻ m, Ψ (v,m) ∂mosaicMarkLaw) h2.aemeasurable (hp.prodMk hE)).symm.trans ?_
    rw [hq, Measure.lintegral_compProd h2]
    rfl
  have e2 : ∫⁻ z, Θ (neutralPast x z.1,z.2) ∂x.primary.law.prod mosaicMarkLaw =
      ∫⁻ p, ∫⁻ m, Θ (p,m) ∂mosaicMarkLaw ∂x.primary.law.map (neutralPast x) := by
    refine (lintegral_prod _ (hΘ.comp_aemeasurable a2)).trans ?_
    exact (lintegral_map' (f := fun p => ∫⁻ m, Θ (p,m) ∂mosaicMarkLaw) hΘ.lintegral_prod_right'.aemeasurable hp).symm
  refine e1.trans (Eq.trans (lintegral_congr fun p => ?_) e2.symm)
  -- one past
  have h3 : ∀ e, ∫⁻ m, Ψ ((p,e),m) ∂mosaicMarkLaw = ∫⁻ m, ∫⁻ s, G (p.2 j,usedMarks c m) *
      B.indicator 1 (assemble c ((p.1,usedMarks c m),(e,s))) ∂seedsLaw ∂mosaicMarkLaw := fun e =>
    fresh_marks c (φ := fun u => G (p.2 j,u.1) * B.indicator 1 ((p.1,e),u.2))
      ((hG.comp (measurable_const.prodMk measurable_fst)).mul (h1.comp (measurable_const.prodMk measurable_snd)))
  simp only [h3]
  have h4 : Measurable fun v : (EmbeddedPart × MosaicMarks) × Seeds => G (p.2 j,usedMarks c v.1.2) *
      B.indicator 1 (assemble c ((p.1,usedMarks c v.1.2),(v.1.1,v.2))) :=
    (hG.comp (measurable_const.prodMk (hu.comp measurable_fst.snd))).mul (h1.comp ((assemble_measurable c).comp
      ((measurable_const.prodMk (hu.comp measurable_fst.snd)).prodMk (measurable_fst.fst.prodMk measurable_snd))))
  rw [lintegral_lintegral_swap (f := fun e m => ∫⁻ s, G (p.2 j,usedMarks c m) *
      B.indicator 1 (assemble c ((p.1,usedMarks c m),(e,s))) ∂seedsLaw) h4.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun m => ?_
  change _ = G (p.2 j,usedMarks c m) * resample c q (p.1,usedMarks c m) B
  rw [← lintegral_indicator_one hB, resample_lintegral c q _ h1, ← lintegral_const_mul]
  · refine lintegral_congr fun e => ?_
    exact lintegral_const_mul _ (h1.comp ((assemble_measurable c).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  · exact ((h1.comp ((assemble_measurable c).comp (measurable_const.prodMk measurable_id))).lintegral_prod_right' :
      Measurable fun e => ∫⁻ s, B.indicator 1 (assemble c ((p.1,usedMarks c m),(e,s))) ∂seedsLaw)

end
end CriticalFK.P593
