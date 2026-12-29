import CriticalFK.P1526
import CriticalFK.P1311Estimate

/-! P1526: the target `P559.Gap4` from the repaired dictionary. The start bit is `false` almost
surely at every finite stage, so the additional clause costs nothing. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1526
open I01
open P1292 (finiteJoint_measurable freshEqualizer FiniteSupport localFreshTree_eq callerMode_fst)

theorem realized_equalizer (h1 : P1292.Gap1) (h2 : P1292.Gap2)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (c : FiniteChartCode) (hc : c.Separable) (j : ℕ) (z : Ω × MosaicMarks)
    (hx : (p.finite j z.1).2.2.2 = false)
    (hz : c.Realized (p.finite j z.1) (p.scale j) z.2) (b : Fin c.blocks) :
    finiteJointAt p F c j z ∈ freshEqualizer c b := by
  intro i hi a ha
  have hd := Gap3_repaired c hc (p.finite j z.1) (p.scale j) z.2 hx hz b i (F j c b)
  change payloadTree (actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b)).2 i 0 a =
    (((blockEntry c b (p.finite j z.1) (p.scale j) z.2 i).map
      (fun d => callerTree (p.finite j z.1).2.1 d (p.scale j)
        (pairAreaUnit (p.scale j)))).getD S12.emptyPrimary) a
  change (signedMode _ (((blockEntry c b (p.finite j z.1) (p.scale j) z.2 i).map
    (callerMode (p.finite j z.1).2.1)).getD freshMode)).1 = true at hi
  cases he : blockEntry c b (p.finite j z.1) (p.scale j) z.2 i with
  | none =>
    simp only [he] at hd
    rw [hd]
    rfl
  | some e =>
    simp only [he, Option.map_some, Option.getD_some, signedMode, callerMode_fst] at hi
    simp only [he] at hd
    obtain ⟨hfresh, hinj, hloc, htree⟩ := hd hi
    simp only [Option.map_some, Option.getD_some]
    rw [htree, localFreshTree_eq h1 h2 _ e.disk hinj hloc e.positive _ _ a ha]
    conv_rhs => rw [hfresh]

theorem finiteSupport_of (h1 : P1292.Gap1) (h2 : P1292.Gap2)
    (hr : I01.BlockReadoutBorel) (hc : I01.ChartCutBorel) : FiniteSupport := by
  intro hf _ Ω _ p F L hp c hsep b bound j
  have hm := finiteJoint_measurable hr hc hf p F L hp c j
  have hC := (P1292.equalizerRegular_of c b).2.compl
  change (finiteChartMeasure p c bound j).map (finiteJointAt p F c j) (freshEqualizer c b)ᶜ = 0
  rw [Measure.map_apply hm hC, finiteChartMeasure, Measure.restrict_apply (hm hC)]
  have hj := hp.1.1.2.1 j
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hbit : ∀ᵐ ω ∂p.law, (p.finite j ω).2.2.2 = false := by
    have h := P1311.start_bit (p.scale j)
    rw [← hj.2.2] at h
    exact ae_of_ae_map hj.2.1.aemeasurable h
  have hbit' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, (p.finite j z.1).2.2.2 = false :=
    Measure.quasiMeasurePreserving_fst.ae hbit
  refine measure_mono_null (fun z hz => ?_) hbit'
  exact fun hx => hz.1 (realized_equalizer h1 h2 p F c hsep j z hx hz.2.2 b)

/-- `P1292.Gap4_plan` without its third hypothesis. -/
theorem Gap4_plan (h1 : P1292.Gap1) (h2 : P1292.Gap2)
    (hr : I01.BlockReadoutBorel) (hc : I01.ChartCutBorel) : P559.Gap4 :=
  P1292.Gap4_outline P1292.equalizerRegular_of (finiteSupport_of h1 h2 hr hc)

#print axioms Gap4_plan
end CriticalFK.P1526
