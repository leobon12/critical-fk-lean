import CriticalFK.P776Shape
import CriticalFK.P776Length
import CriticalFK.P620Plan

/-! P776: `P620.Gap5`: the height of the maximum is integrated out in the Campbell integral of the loops around 0. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P776
open S49 S08 S01
open P619 (gEll)

theorem moment_eq (hC : E4_chain) (p : ℝ) :
    P620.heightMoment p = ENNReal.ofReal (1 / Real.pi ^ 2) * ∫⁻ t : ℝ, S49.seamMoment p t := by
  have := hC.1
  obtain ⟨G, mG, hG, hG1⟩ := exists_good hC
  have hGc : Charts G := fun a ha t => (hG a ha).conf t
  let g : ShapeSample × ℝ × ChainShape → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((gEll G (chargedCylinder 2 (criticalCylinderField x.1), x.2)).toReal ^ p)
  have mg : Measurable g := ((((measurable_gEll mG hGc).comp
    (((P47.measurable_chargedCylinder 2).comp (P54.measurable_criticalField.comp measurable_fst)).prodMk
      measurable_snd)).ennreal_toReal).pow_const p).ennreal_ofReal
  have hg : ∀ ω t a, a ∈ G → g (ω, t, a) = ENNReal.ofReal (S49.seamLen t (ω, a) ^ p) := fun ω t a ha => by
    show ENNReal.ofReal ((gEll G (_, t, a)).toReal ^ p) = _
    rw [P619.gEll_eq ha]; rfl
  let c := ENNReal.ofReal (1 / Real.pi ^ 2)
  let K : ShapeSample → ℝ≥0∞ := fun ω => ∫⁻ y, g (ω, y) ∂(volume : Measure ℝ).prod (chainShapeLaw whole)
  have mK : Measurable K := mg.lintegral_prod_right'
  have hGy : ∀ᵐ y ∂(volume : Measure ℝ).prod (chainShapeLaw whole), y.2 ∈ G :=
    Measure.quasiMeasurePreserving_snd.ae hG1
  have hbase := (Measure.quasiMeasurePreserving_snd
    (μ := (2 : ℝ≥0∞) • (volume : Measure ℝ)) (ν := shapeLaw)).ae P602.baseMass_eq
  have hpos := (Measure.quasiMeasurePreserving_snd
    (μ := (2 : ℝ≥0∞) • (volume : Measure ℝ)) (ν := shapeLaw)).ae P602.total_positiveFinite
  have h1 : P620.heightMoment p = ∫⁻ z in {z | (mass 2 (twoEndedAt z)).toReal ∈ Icc 1 (Real.exp 1)}, c * K z.2 ∂heightLaw := by
    unfold P620.heightMoment
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hbase, hpos] with z hm hp
    rw [hC.2.2.1, lintegral_smul_measure, smul_eq_mul]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hGy] with y hy
    refine Eq.trans ?_ (hg z.2 y.1 y.2 hy).symm
    rw [← ratio_eq (hGc _ hy y.1) hm hp z.1]
  rw [h1, height_integral (mK.const_mul c), lintegral_const_mul _ mK]
  congr 1
  have e1 : ∀ ω, K ω = ∫⁻ t : ℝ, ∫⁻ a, g (ω, t, a) ∂chainShapeLaw whole := fun ω =>
    lintegral_prod _ (mg.comp measurable_prodMk_left).aemeasurable
  have m2 : Measurable fun x : ShapeSample × ℝ => ∫⁻ a, g (x.1, x.2, a) ∂chainShapeLaw whole :=
    (mg.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'
  rw [lintegral_congr e1, lintegral_lintegral_swap m2.aemeasurable]
  refine lintegral_congr fun t => ?_
  have m3 : Measurable fun x : ShapeSample × ChainShape => g (x.1, t, x.2) :=
    mg.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  rw [S49.seamMoment, palmShapeInput]
  refine (lintegral_prod _ m3.aemeasurable).symm.trans (lintegral_congr_ae ?_)
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := shapeLaw) (ν := chainShapeLaw whole)).ae hG1] with x hx
  exact hg x.1 t x.2 hx

theorem Gap5_of : CriticalFK.P620.Gap5 := fun hC _ p _ => moment_eq hC p

end CriticalFK.P776
