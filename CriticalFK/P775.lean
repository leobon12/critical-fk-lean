import CriticalFK.P620Plan
import CriticalFK.P775Moment
import CriticalFK.P775Perim

/-! P775: Gap4 of P620, the cut law seen through field, log-radius and shape. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P775
open S49 S08 P619
attribute [local irreducible] gEll weigh

/-- The test function: the perimeter is read by the Borel function `gEll`. -/
def test (G : Set ChainShape) (p : ℝ) (x : CField × ℝ × ChainShape) : ℝ≥0∞ := weigh p x.1 (gEll G x)

variable {G : Set ChainShape} {p : ℝ}

theorem measurable_test (mG : MeasurableSet G) (hG : ∀ a ∈ G, Good a) : Measurable (test G p) := by
  have h1 : Measurable fun x : CField × ℝ × ChainShape => (x.1, gEll G x) :=
    measurable_fst.prodMk (measurable_gEll mG hG)
  exact (measurable_weigh p).comp h1

theorem test_eq {h : CField} {t : ℝ} {a : ChainShape} (ha : a ∈ G) :
    test G p (h, t, a) = weigh p h (ell t a h) := congrArg (weigh p h) (gEll_eq ha)

theorem campbell_sfinite (hC : S49.E4_chain) : SFinite (chainCampbell whole) := by
  have := hC.1
  rw [hC.2.2.1]
  infer_instance

theorem ae_shape (hC : S49.E4_chain) (haG : ∀ᵐ a ∂chainShapeLaw whole, a ∈ G) :
    ∀ᵐ b ∂chainCampbell whole, b.2 ∈ G := by
  have := hC.1
  rw [hC.2.2.1]
  exact Measure.ae_smul_measure (Measure.quasiMeasurePreserving_snd.ae haG) _

theorem measurable_readBase : Measurable fun r : Rec deletedPlane => readCut r.1 :=
  measurable_readCut.comp measurable_fst

theorem ae_cut (hC : S49.E4_chain) (haG : ∀ᵐ a ∂chainShapeLaw whole, a ∈ G)
    {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) : ∀ᵐ r ∂J, (readCut r.1).2.2 ∈ G := by
  have := campbell_sfinite hC
  have h3 : ∀ᵐ x ∂cutLaw, x.2.2 ∈ G := by
    unfold cutLaw
    rw [← hC.2.2.1]
    exact Measure.quasiMeasurePreserving_snd.ae (ae_shape hC haG)
  rw [← link hJ hC] at h3
  exact ae_of_ae_map measurable_readBase.aemeasurable h3

/-- The cut law integrates functions of field, log-radius and shape as the raw height and Campbell measures do. -/
theorem link_raw (hC : S49.E4_chain) {J : Measure (Rec deletedPlane)} (hJ : SphereCut J)
    {f : CField × ℝ × ChainShape → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f (readCut r.1) ∂J = ∫⁻ z, ∫⁻ b, f (twoEndedAt z, b) ∂chainCampbell whole ∂heightLaw := by
  have := campbell_sfinite hC
  have hm : Measurable fun h : CField => ∫⁻ b, f (h, b) ∂chainCampbell whole := hf.lintegral_prod_right'
  rw [← lintegral_map (μ := J) hf measurable_readBase, link hJ hC]
  unfold cutLaw
  rw [← hC.2.2.1, lintegral_prod _ hf.aemeasurable]
  unfold twoEnded
  rw [lintegral_map hm P602.measurable_twoEndedAt]

theorem cut_test (hT : S49.E3_transfer) (hC : S49.E4_chain) (h2 : S49.E1_twoEnded)
    (haG : ∀ᵐ a ∂chainShapeLaw whole, a ∈ G) {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) :
    ∫⁻ r, weigh p r.1.1.1 (perim 2 r.core.1) ∂J = ∫⁻ r, test G p (readCut r.1) ∂J := by
  refine lintegral_congr_ae ?_
  filter_upwards [hJ.valid, ae_turns hT h2 hJ, ae_cut hC haG hJ] with r hr ht hg
  exact (congrArg (weigh p r.1.1.1) (core_perim hr ht)).trans (test_eq hg).symm

theorem height_test (hC : S49.E4_chain) (haG : ∀ᵐ a ∂chainShapeLaw whole, a ∈ G) (z : ℝ × S01.ShapeSample) :
    ∫⁻ b, test G p (twoEndedAt z, b) ∂chainCampbell whole =
      ∫⁻ b, weigh p (twoEndedAt z) (ell b.1 b.2 (twoEndedAt z)) ∂chainCampbell whole := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_shape hC haG] with b hb
  exact test_eq hb

/-- **Gap4**, with the free inside (`E3_transfer`) and the chain (`E4_chain`) as inputs. -/
theorem Gap4_of (hT : CriticalFK.S49.E3_transfer) (hC : CriticalFK.S49.E4_chain) : CriticalFK.P620.Gap4 := by
  intro h2 _ J hJ p _
  obtain ⟨G, mG, hG, haG⟩ := exists_good hT hC
  rw [cutMoment_eq, heightMoment_eq, cut_test hT hC h2 haG hJ, link_raw hC hJ (measurable_test mG hG)]
  exact lintegral_congr fun z => height_test hC haG z

#print axioms Gap4_of
end CriticalFK.P775
