import CriticalFK.P1871Defs
import CriticalFK.P1816Input
import CriticalFK.P1637Final
import CriticalFK.P556Quarter
import CriticalFK.P705Bit
import CriticalFK.P545Read

/-! P1871: an ordinary extraction shows the shared input law on the event that the central loop splits 0 from ∞, and this
law is known exactly (`P1816.MixedPair`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1871
open I01 P701 P1758

/-- One input law for all sizes, with the exact law of what it shows. -/
theorem shared_mixed (hT : S48.TreeExists) (hM : MosaicLimitsExist) (h9 : S08.P5_9) (hL : S48.LengthAgreement)
    (hC : S02.CLE4SphereLaw) (hR : FiniteFanRealization) (hF : S48.FanMesh) (hE : S48.FanExists) (f : S48.FanTheorem) (hX : H18.RealizedExists) :
    ∃ Λ, IsSharedInput Λ ∧ P1816.MixedPair Λ :=
  P1816.sharedMixed_of h9 hL hC hR hF hT hE f hM (P1698.Gap1_of hF) (P1700.Gap3_of hF) (P1701.Gap4_of hF)
    (P1702.Gap5_of hF) (P1703.Gap6_of h9) (P1704.Gap7_of hM) hX

/-- `P556.free_recoupling` with its scale. -/
theorem recoupling (t : S48.TreeExists) (f : S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    (hx : IsRawChartExtraction x) {T : CostUnits} (hT : T.Positive) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ), StrictMono r ∧ IsRawChartExtraction y ∧
      inputLaw y = inputLaw x ∧ y.primary.scale = x.primary.scale ∘ r ∧ HasSurfaceLimits y (T.restrict r) := by
  have hx' : IsSurface .free x := hx
  obtain ⟨e, he, h⟩ := P1382.all_transfer P1650.Gap2_of P1651.Gap3_of P1652.Gap4_of P1653.Gap5_of P1654.Gap6_of
    P1655.Gap7_of P1656.Gap8_of .free Ω x hx' (P1382.Gap1_of_shared (P1513.Gap1_of t f) (P1514.Gap2_of t f) .free Ω x hx')
  obtain ⟨Ω', m, y, r, hf, hc, hn, hl⟩ := P1631.exists_reads hx' hT he
  obtain ⟨h1, h2⟩ := P556.free_of_follows hx hf (h Ω' y r hf) hc hn
  exact ⟨Ω', m, y, r, hf.1, h1, h2, hf.2.2.1, hl⟩

/-- **What an ordinary extraction shows**: the shared law on split loops, up to a constant. -/
theorem shown_law (t : S48.TreeExists) (f : S48.FanTheorem) (hP : S01.P2_9) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9)
    (h8 : P8_5_surface) {Λ : Measure SurfaceInput} (hΛ : IsSharedInput Λ) {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) : ∃ a : ℝ≥0∞, ∀ B : Set MarkedTarget, MeasurableSet B →
      x.law.map (fun ω => markedTarget (x.limit ω) (x.height ω)) B =
        a * Λ {v | markedTarget v.2.1.1 v.2.1.2 ∈ B ∩ {w | P705.Splits w.2.1.1}} := by
  obtain ⟨⟨J, hJ⟩, -⟩ := id hΛ
  obtain ⟨Ω₁, _, _, y₀, r₀, hr₀, -, hcl, hsc₀, -⟩ := hJ (x.perimeter 0) 0
    (fun j => ⟨pow_pos two_pos _, ⟨2 ^ (((x.index j : ℤ) - 0).toNat), by simp [OrdinaryData.perimeter]⟩⟩)
    (P705.perimeter_tendsto x hx.1 0)
  have hy₀ : IsRawChartExtraction y₀ := hcl.closed id strictMono_id
  obtain ⟨Ω₂, _, y, r₁, hr₁, hy, hin, hsc, hl⟩ := recoupling t f hy₀ (P705.units_positive x hx.2.2.1 0 0 r₀)
  have hlaw : inputLaw y = Λ := hin.trans hcl.law
  have hy' : IsSurface .free y := hy
  have hc := (P705.companion_single (P705.ReadingLimits_of hC h9) (P705.DistinctAreas_of hC h9) (P705.EndsSplit_of hC h9)
    (P705.SidesLimit_of hC h9) (P705.BlueLimit_of hC h9) (P705.StateFromArea_of hP hC) h8 hx hy' (hlaw ▸ hΛ) (ξ := 0) (i := 0)
    (r := r₀ ∘ r₁) (hr₀.comp hr₁) (by rw [hsc, hsc₀]; rfl) hl).2
  let g : S09.SphereMarked × ℝ → MarkedTarget := fun q => markedTarget q.1 q.2
  have hg : Measurable g := P705.markedTarget_measurable
  have mx : Measurable fun ω => (markedTarget (x.limit ω) (x.height ω),ordinaryProfiles x 0 0 ω) :=
    (hg.comp (hx.2.2.2.1.prodMk hx.2.2.2.2.1)).prodMk (P545.ordinaryProfiles_measurable hx 0 0)
  obtain ⟨-, hy2, hy3, -⟩ := P705.free_law hy'
  have ms : Measurable (surfacePassage .marks y (ordinaryUnits x 0 0 (r₀ ∘ r₁))) :=
    P705.surfacePassage_measurable hl
  have my : Measurable fun ω => (markedTarget (y.sphere ω) (y.height ω),
      surfacePassage .marks y (ordinaryUnits x 0 0 (r₀ ∘ r₁)) ω) := (hg.comp (hy2.prodMk hy3)).prodMk ms
  set a := (y.primary.law {ω | P705.Splits (gaugeLoop .marks (y.sphere ω))})⁻¹ with ha
  refine ⟨a, fun B hB => ?_⟩
  have hB' : MeasurableSet (Prod.fst ⁻¹' B : Set (MarkedTarget × PassageProfiles)) := measurable_fst hB
  have hS : MeasurableSet {w : MarkedTarget | P705.Splits w.2.1.1} := measurable_snd.fst.fst P705.splits_measurable
  have hS' : MeasurableSet {v : MarkedTarget × PassageProfiles | P705.Splits v.1.2.1.1} := measurable_fst hS
  have e1 : x.law.map (fun ω => markedTarget (x.limit ω) (x.height ω)) B =
      x.law.map (fun ω => (markedTarget (x.limit ω) (x.height ω),ordinaryProfiles x 0 0 ω)) (Prod.fst ⁻¹' B) := by
    rw [Measure.map_apply mx.fst hB, Measure.map_apply mx hB']; rfl
  have e2 : (fun v : MarkedTarget × PassageProfiles => {L | P705.Splits L}.indicator (fun _ => a) v.1.2.1.1) =
      {v : MarkedTarget × PassageProfiles | P705.Splits v.1.2.1.1}.indicator fun _ => a := rfl
  rw [e1, hc, e2, withDensity_indicator hS', withDensity_const, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB',
    Measure.map_apply my (hB'.inter hS'), ← hlaw]
  congr 1
  have hin : AEMeasurable (surfaceInput y) y.primary.law := (P589.SurfaceInputMeasurable_of .free Ω₂ y hy').2
  have hm : Measurable fun v : SurfaceInput => markedTarget v.2.1.1 v.2.1.2 :=
    hg.comp (by fun_prop : Measurable fun v : SurfaceInput => (v.2.1.1,v.2.1.2))
  exact (Measure.map_apply_of_aemeasurable hin (hm (hB.inter hS))).symm

end CriticalFK.P1871
