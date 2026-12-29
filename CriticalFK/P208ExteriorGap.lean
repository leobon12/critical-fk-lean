import CriticalFK.P208CountedLift
import CriticalFK.P208NoiseDisintegrate

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10 P202

/-- A retained observation may be replaced by an almost-everywhere
measurable function of it without disturbing an independent noise. -/
theorem noise_product_ae_readout {X E Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace E]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} [SFinite μ] {γ : Measure E} [SFinite γ]
    {e : X → E} {r : X → Y} (he : Measurable e) (hr : Measurable r)
    (hp : μ.map (fun x => (e x, r x)) = γ.prod (μ.map r))
    {F : Y → Z} (hF : Measurable F) {f : X → Z}
    (hf : ∀ᵐ x ∂μ, f x = F (r x)) :
    μ.map (fun x => (e x, f x)) = γ.prod (μ.map f) := by
  calc
    _ = μ.map (fun x => (e x, F (r x))) :=
      Measure.map_congr (hf.mono fun x hx => congrArg (Prod.mk (e x)) hx)
    _ = γ.prod (μ.map (F ∘ r)) := noise_product_readout he hr hp hF
    _ = γ.prod (μ.map f) := congrArg (γ.prod)
      (Measure.map_congr (hf.mono fun _ hx => hx.symm))

/-- Observing an exterior loop and the actual relative lift preserves
the original Gaussian interior law. This is a joint product identity,
before observing a child carpet or conditioning on penetration. -/
theorem exterior_count_gap_product (hb : S10.U6_1b) (hl : S10.L6_2)
    (p q : Bool) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤) [IsFiniteMeasure (jl p E)]
    (H : Window) {F : Set Wall} (hF : MeasurableSet F)
    (hFH : ∀ V ∈ F, V.loop.trace ⊆ onSphere H) :
    ∀ᵐ W ∂(jl p E).fst, ∀ (s : Side) (hH : H ≤ sideWindow W s.opp),
      let μ := (lk p E W).compProd (realLiftCount q hF)
      AEMeasurable (fun x : PlaneField × Wall => realWallGap x.1 x.2) μ ∧
      μ.map (fun x => (restrictField (sideWindow W s) x.1,
        (x.2, realWallGap x.1 x.2))) =
        (gffLaw (sideWindow W s) (fun _ => W.datum s)).prod
          (μ.map (fun x => (x.2, realWallGap x.1 x.2))) := by
  obtain ⟨K, -, hp⟩ := exterior_count_product hb hl p q hE hfin H hF hFH
  filter_upwards [hp, ae_realLiftCount_good hb p q hfin hF,
    ae_all_iff.mpr (fun s => side_law hb p hE hfin s)] with W hW hv hs
  intro s hH
  let μ := (lk p E W).compProd (realLiftCount q hF)
  obtain ⟨G, hG, hg⟩ := realWallGap_factors hH μ hv.1
    (hv.2.mono fun x hx => ⟨hx.1, hFH x.2 hx.2.1, hx.2.2⟩)
  let r : PlaneField × Wall → Fld (sideWindow W s.opp) × Wall :=
    fun x => (restrictField (sideWindow W s.opp) x.1, x.2)
  let e : PlaneField × Wall → Fld (sideWindow W s) :=
    fun x => restrictField (sideWindow W s) x.1
  have hr : Measurable r :=
    ((Lib.N25_2.measurable_restrictField le_top).comp measurable_fst).prodMk measurable_snd
  have he : Measurable e := (Lib.N25_2.measurable_restrictField le_top).comp measurable_fst
  have hm : AEMeasurable (fun x : PlaneField × Wall => realWallGap x.1 x.2) μ :=
    (hG.comp hr).aemeasurable.congr hg
  refine ⟨hm, ?_⟩
  let γ := gffLaw (sideWindow W s) (fun _ => W.datum s)
  have : IsProbabilityMeasure γ := by
    dsimp only [γ]
    rw [← (hs s).2]
    infer_instance
  let ξ := (gffLaw (sideWindow W s.opp) (fun _ => W.datum s.opp)).compProd
    (exteriorCount hH K)
  have hprod : μ.map (fun x => (e x, r x)) = γ.prod ξ := hW s hH
  have hξ : μ.map r = ξ := by
    have h := congrArg (fun ν : Measure (Fld (sideWindow W s) ×
      (Fld (sideWindow W s.opp) × Wall)) => ν.map Prod.snd) hprod
    simpa only [Measure.map_map measurable_snd (he.prodMk hr), Function.comp_def,
      Measure.map_snd_prod, measure_univ, one_smul] using h
  have hprod' : μ.map (fun x => (e x, r x)) = γ.prod (μ.map r) := by
    rwa [hξ]
  exact noise_product_ae_readout he hr hprod' (measurable_snd.prodMk hG)
    (hg.mono fun x hx => Prod.ext rfl hx.symm)

end CriticalFK.P208
