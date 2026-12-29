import CriticalFK.P155Rough
import MoT.S05M6
import MoT.S03S2D
import LQGMetric.Complex.HarmonicComp

/-! P155, part 7: a local free field read through a random conformal map which is independent of it is a local free field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03S2 Laplacian
open scoped NNReal ENNReal Real ContDiff
namespace CriticalFK.P155

/-- **The inner part of a distribution**: it reads only Laplacians, and differs from the distribution by a continuous function. -/
theorem cut0 {W : Window} {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hS : Metric.closedBall z₀ ρ ⊆ points W) :
    ∃ τ : Test (ballW z₀ (ρ / 2)) → Test W,
      (∀ φ, ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Metric.ball z₀ ρ ∧ ∀ z, τ φ z = -Δ f z) ∧
      ∀ T : Fld W, ∃ c : ℂ → ℝ, Continuous c ∧ ∀ φ : Test (ballW z₀ (ρ / 2)),
        T (asTest W φ) = T (τ φ) + ∫ z, c z * φ z := by
  set δ := ρ / 8 with hδ'
  have hδ : 0 < δ := by positivity
  have hBS : ballW z₀ (ρ / 2) ≤ W := (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hS
  have hη := eta_smooth hδ
  have hη0 := fun t => eta_zero hδ (t := t)
  have main : ∀ φ : Test (ballW z₀ (ρ / 2)), ∃ (E τ : Test W) (f : ℂ → ℝ), (∀ z, E z = cnv (eta hδ) φ z) ∧
      (∀ z, τ z = φ z - cnv (eta hδ) φ z) ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Metric.ball z₀ ρ ∧
      (∀ z, τ z = -Δ f z) ∧ (∀ z, φ z ≠ 0 → z ∈ Metric.closedBall z₀ (ρ / 2)) := by
    intro φ
    have φs : ContDiff ℝ ∞ (φ : ℂ → ℝ) := φ.contDiff
    have φc := φ.hasCompactSupport
    have φ0 : ∀ z, φ z ≠ 0 → z ∈ Metric.closedBall z₀ (ρ / 2) := fun z hz =>
      Metric.ball_subset_closedBall (by_contra fun h => hz (S03F1.test_off φ h))
    have es := cnv_smooth hη.continuous.locallyIntegrable φs φc
    obtain ⟨-, -, E, hE⟩ := mk_test (U := W) es (fun z hz => cnv_supp hη0 φ0 hz)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hS)
    have li := (tlog_int hδ).locallyIntegrable
    have fs := cnv_smooth li φs φc
    obtain ⟨fc, fsu, -⟩ := mk_test (U := W) fs (fun z hz => cnv_supp (fun t ht => tlog_zero hδ ht.le) φ0 hz)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hS)
    refine ⟨E, asTest W φ - E, _, hE, fun z => ?_, fs, fc, fsu.trans (Metric.closedBall_subset_ball (by linarith)), fun z => ?_, φ0⟩
    · show asTest W φ z - E z = _
      rw [S03F1.asTest_apply hBS, hE]
    · show asTest W φ z - E z = _
      rw [S03F1.asTest_apply hBS, hE, cnv_lap li φs φc]
      have := lap_point hδ φs φc z
      show _ = -(∫ t, tlog hδ t * Laplacian.laplacian (φ : ℂ → ℝ) (z - t))
      rw [this]; unfold cnv; ring
  choose E τ f hE hτ fs fc fsu fl φ0 using main
  refine ⟨τ, fun φ => ⟨f φ, fs φ, fc φ, fsu φ, fl φ⟩, fun T => ?_⟩
  obtain ⟨e, ec, he⟩ := kernel_pair T hη hδ (r := ρ / 2) (by positivity) hη0 (z₀ := z₀)
    ((Metric.closedBall_subset_closedBall (by linarith)).trans hS)
  refine ⟨e, ec, fun φ => ?_⟩
  have k3 : asTest W φ = τ φ + E φ := S06O2.test_ext fun z => by
    show _ = τ φ z + E φ z
    rw [S03F1.asTest_apply hBS, hτ, hE]; ring
  rw [k3, map_add, he φ φ.continuous (φ0 φ) (E φ) (hE φ)]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The Markov property with a harmonic correction, read through a conformal map. -/
theorem harm_core {B D : Window} (hD : Bornology.IsBounded (points D)) {ψ : ℂ → ℂ} (hψ : Conf ψ B D) {Z : Ω → Fld D}
    (hZ : GFF P Z fun _ => 0) :
    ∃ Z' : Ω → Fld B, GFF P Z' (fun _ => 0) ∧
      ∀ᵐ o ∂P, ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points B) ∧ S03F1.comp B ψ (Z o) = Z' o + regular B g := by
  let V : Window := ⟨ψ '' points B, SmallGammaGeodesics.CC.isOpen_image_conf B.isOpen hψ.diff hψ.inj⟩
  have hV : V ≤ D := image_subset_iff.2 hψ.maps
  have hψ' : Conf ψ B V := ⟨hψ.diff, hψ.inj, mapsTo_image _ _⟩
  obtain ⟨hP, hz⟩ := gff_iff_zb.1 hZ
  obtain ⟨G, -, hG⟩ := InteractingSLE.GFF.exists_markovMap hV (LQGMetric.zbAdmissible_of_isBounded hD)
  have H := hG hz
  refine ⟨fun o => S03F1.comp B ψ (InteractingSLE.GFF.restrictDist V (G (Z o))), comp_zb hψ' rfl (gff_iff_zb.2 ⟨hP, H.isZeroBoundaryGFF⟩), ?_⟩
  filter_upwards [H.ae_harmonic] with o h
  obtain ⟨g, g1, g2⟩ := h
  have gc : ContinuousOn g (points V) := fun z hz => (g1 z hz).1.continuousAt.continuousWithinAt
  refine ⟨g ∘ ψ, LQGMetric.harmonicOnNhd_comp_holo V.isOpen B.isOpen g1 hψ.diff (mapsTo_image _ _), ?_⟩
  have e : restrictField V (Z o) = InteractingSLE.GFF.restrictDist V (G (Z o)) + regular V g := by
    rw [← S03F2.eq_regular g2, ← Lib.N25_2.restrictField_eq hV, ← Lib.N25_2.restrictField_eq hV, ← rest_add hV, add_sub_cancel]
  rw [← comp_rest hψ' hV, e, comp_add hψ' _ gc]; rfl

/-- The inner part as a map of fields. -/
theorem kap {W : Window} {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hS : Metric.closedBall z₀ ρ ⊆ points W) :
    ∃ K : Fld W → Fld (ballW z₀ (ρ / 2)), Measurable K ∧
      (∀ T, ∃ c : ℂ → ℝ, Continuous c ∧ restrictField _ T = K T + regular _ c) ∧
      ∀ (T : Fld W) (g : ℂ → ℝ), InnerProductSpace.HarmonicOnNhd g (points W) → K (T + regular W g) = K T := by
  obtain ⟨τ, h1, h2⟩ := cut0 hρ hS
  have hB : ballW z₀ (ρ / 2) ≤ W := (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hS
  choose c c1 c2 using h2
  have hK : ∀ T φ, (restrictField (ballW z₀ (ρ / 2)) T - regular _ (c T) : Fld _) φ = T (τ φ) := fun T φ => by
    show restrictField _ T φ - regular _ (c T) φ = _
    rw [S03F1.restrict_eval hB, c2, reg_apply (loc_cont (c1 T).continuousOn)]; ring
  refine ⟨fun T => restrictField _ T - regular _ (c T), ?_, fun T => ⟨c T, c1 T, (sub_add_cancel _ _).symm⟩, fun T g hg => ?_⟩
  · refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    simp only [hK]
    exact Lib.N2_3R.measurable_fld_iff.1 measurable_id (τ φ)
  · refine fext fun φ => ?_
    have gc : ContinuousOn g (points W) := fun z hz => (hg z hz).1.continuousAt.continuousWithinAt
    rw [hK, hK, add_app, reg_apply (loc_cont gc)]
    obtain ⟨f, f1, f2, f3, f4⟩ := h1 φ
    have := LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic W.isOpen hg (f1.of_le (by norm_cast)) f2
      (f3.trans (Metric.ball_subset_closedBall.trans hS))
    simp only [f4, mul_neg, integral_neg, this, neg_zero, add_zero]

/-- The pair (free field, continuous function), on a fixed space. -/
theorem dom_canon {B : Window} {μ : Measure (Fld B)} (H : DomGFF B μ) :
    ∃ M : Measure (Fld B × C(points B, ℝ)), GFF M Prod.fst (fun _ => 0) ∧
      μ ≪ M.map fun p => p.1 + regular B (fromC p.2) := by
  have : LocallyCompactSpace (points B) := B.isOpen.locallyCompactSpace
  obtain ⟨Ω, _, P, Z, u, hZ, hu, hT, hac⟩ := H
  obtain ⟨hP, hz⟩ := gff_iff_zb.1 hZ
  obtain ⟨Φ, mΦ, hΦ⟩ := diff_reg B
  set T := hT.mk _ with hTd
  have mT : Measurable T := hT.measurable_mk
  have mJ : Measurable fun o => (Z o, Φ (T o - Z o)) := hz.measurable.prodMk (mΦ.comp (meas_sub mT hz.measurable))
  have ma : Measurable fun p : Fld B × C(points B, ℝ) => p.1 + regular B (fromC p.2) :=
    meas_add measurable_fst ((meas_reg_fromC (A := points B) B.isOpen.measurableSet subset_rfl).comp measurable_snd)
  refine ⟨P.map fun o => (Z o, Φ (T o - Z o)), gff_iff_zb.2 ⟨(Measure.isProbabilityMeasure_map_iff mJ.aemeasurable).2 hP,
    S03F2.zb_of_map_eq hz measurable_fst ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst mJ]; rfl
  · rw [Measure.map_map ma mJ]
    refine hac.trans (Measure.absolutelyContinuous_of_eq (Measure.map_congr ?_))
    filter_upwards [hT.ae_eq_mk] with o ho
    have e : T o = Z o + regular B (u o) := ho.symm
    exact ho.trans (hΦ _ _ _ (hu o) e)

/-- **Countable mixtures.** -/
theorem dom_count {B : Window} {ν : ℕ → Measure (Fld B)} (H : ∀ k, DomGFF B (ν k)) {μ : Measure (Fld B)} (hμ : μ ≪ Measure.sum ν) :
    DomGFF B μ := by
  have : LocallyCompactSpace (points B) := B.isOpen.locallyCompactSpace
  choose M hM hac using fun k => dom_canon (H k)
  have hz := fun k => (gff_iff_zb.1 (hM k))
  have hP := fun k => (hz k).1
  have ma : Measurable fun p : Fld B × C(points B, ℝ) => p.1 + regular B (fromC p.2) :=
    meas_add measurable_fst ((meas_reg_fromC (A := points B) B.isOpen.measurableSet subset_rfl).comp measurable_snd)
  let w : ℕ → ℝ≥0∞ := fun k => 2⁻¹ ^ (k + 1)
  have hw : ∑' k, w k = 1 := ENNReal.tsum_geometric_add_one _ |>.trans (by
    rw [ENNReal.one_sub_inv_two, inv_inv]; exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top)
  have hw0 : ∀ k, w k ≠ 0 := fun k => pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  let N : Measure (Fld B × C(points B, ℝ)) := Measure.sum fun k => w k • M k
  have e1 : ∀ k, (M k).map Prod.fst = (M 0).map Prod.fst := fun k => (hz k).2.map_eq (hz 0).2
  have pN : IsProbabilityMeasure N := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, hw]⟩
  have e2 : N.map Prod.fst = (M 0).map Prod.fst := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply measurable_fst hA, Measure.sum_apply _ (measurable_fst hA)]
    simp only [Measure.smul_apply, smul_eq_mul]
    simp only [← Measure.map_apply measurable_fst hA, e1, ENNReal.tsum_mul_right, hw, one_mul]
  refine domGFF_iff.2 ⟨_, _, N, Prod.fst, fun p => fromC p.2, gff_iff_zb.2 ⟨pN, S03F2.zb_of_map_eq (hz 0).2 measurable_fst e2⟩,
    fun p => fromC_cont _, ma.aemeasurable, hμ.trans ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have h0' : N.map (fun p : Fld B × C(points B, ℝ) => p.1 + regular B (fromC p.2)) A = 0 := h0
  rw [Measure.map_apply ma hA, Measure.sum_apply _ (ma hA), ENNReal.tsum_eq_zero] at h0'
  rw [Measure.sum_apply _ hA, ENNReal.tsum_eq_zero]
  refine fun k => hac k ?_
  rw [Measure.map_apply ma hA]
  exact (mul_eq_zero.1 (h0' k)).resolve_left (hw0 k)

/-- **The mixture.** -/
theorem mix {Q : Type} [MeasurableSpace Q] {m : Measure Q} [IsProbabilityMeasure m] {C B : Window} (hC : Bornology.IsBounded (points C))
    (hB : Bornology.IsBounded (points B)) (γ : ℝ) {Φ : Q → ℂ → ℂ} (hΦ : ∀ q, Conf (Φ q) C B) (hm : ∀ z ∈ points C, Measurable fun q => Φ q z)
    {μ : Measure (Fld B)} [SFinite μ] (Hμ : DomGFF B μ) {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hS : Metric.closedBall z₀ ρ ⊆ points C) :
    DomGFF (ballW z₀ (ρ / 2)) ((m.prod μ).map fun p => restrictField (ballW z₀ (ρ / 2)) (chg γ C (Φ p.1) p.2)) := by
  have : LocallyCompactSpace (points B) := B.isOpen.locallyCompactSpace
  obtain ⟨K, mK, hK1, hK2⟩ := kap hρ hS
  have hb : ballW z₀ (ρ / 2) ≤ C := (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hS
  have mr := Lib.N2_3R.measurable_restrictField hb
  have mc : ∀ γ' : ℝ, Measurable fun p : Q × Fld B => chg γ' C (Φ p.1) p.2 := fun γ' =>
    (S05M6.measurable_chg_family γ' hΦ hm).comp measurable_swap
  obtain ⟨M, hM, hac⟩ := dom_canon Hμ
  obtain ⟨hP, hz⟩ := gff_iff_zb.1 hM
  set S : Fld B × C(points B, ℝ) → Fld B := fun p => p.1 + regular B (fromC p.2)
  have mS : Measurable S := meas_add measurable_fst ((meas_reg_fromC (A := points B) B.isOpen.measurableSet subset_rfl).comp measurable_snd)
  -- the model on `C`
  obtain ⟨hP0, hz0⟩ := gff_iff_zb.1 (Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded hC) (zero_loc C))
  set G := gffLaw C fun _ => 0
  have d0 : DomGFF (ballW z₀ (ρ / 2)) (G.map (restrictField (ballW z₀ (ρ / 2)))) := by
    obtain ⟨Z', g, g1, g2, g3⟩ := markov_core hC hb (gff_iff_zb.2 ⟨hP0, hz0⟩)
    refine ⟨_, _, G, Z', g, g1, g2, mr.aemeasurable.congr g3, ?_⟩
    exact Measure.absolutelyContinuous_of_eq (Measure.map_congr g3)
  have d1 : DomGFF (ballW z₀ (ρ / 2)) (G.map K) := by
    refine dom_of_diff mK mr d0 (ae_of_all _ fun T => ?_)
    obtain ⟨c, c1, c2⟩ := hK1 T
    refine ⟨fun z => -c z, c1.neg.continuousOn, ?_⟩
    rw [c2, add_assoc, reg_neg c1.continuousOn, add_zero]
  -- the inner part of the mixture has the law of the model
  let N := m.prod M
  have mX : Measurable fun p : Q × (Fld B × C(points B, ℝ)) => K (chg 0 C (Φ p.1) p.2.1) :=
    mK.comp ((mc 0).comp (measurable_fst.prodMk measurable_snd.fst))
  have e1 : N.map (fun p : Q × (Fld B × C(points B, ℝ)) => K (chg 0 C (Φ p.1) p.2.1)) = G.map K := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply mX hA, Measure.prod_apply (mX hA)]
    have : ∀ q, M (Prod.mk q ⁻¹' ((fun p : Q × (Fld B × C(points B, ℝ)) => K (chg 0 C (Φ p.1) p.2.1)) ⁻¹' A)) = G.map K A := fun q => by
      obtain ⟨Z', g1, g2⟩ := harm_core hB (hΦ q) hM
      have hz' := (gff_iff_zb.1 g1).2
      have e3 : (fun p : Fld B × C(points B, ℝ) => K (chg 0 C (Φ q) p.1)) =ᵐ[M] fun p => K (Z' p) := by
        filter_upwards [g2] with p ⟨g, h1, h2⟩
        show K (chg 0 C (Φ q) p.1) = K (Z' p)
        rw [chg_zero, h2, hK2 _ _ h1]
      have e4 : M.map Z' = G := by
        have := hz'.map_eq hz0
        rwa [Measure.map_id] at this
      have mq : Measurable fun p : Fld B × C(points B, ℝ) => K (chg 0 C (Φ q) p.1) :=
        mK.comp ((measurable_chg 0 (hΦ q)).comp measurable_fst)
      show M ((fun p : Fld B × C(points B, ℝ) => K (chg 0 C (Φ q) p.1)) ⁻¹' A) = _
      rw [← Measure.map_apply mq hA, Measure.map_congr e3, ← e4, Measure.map_map mK hz'.measurable]; rfl
    simp only [this, lintegral_const, measure_univ, mul_one]
  -- the domination
  have a1 : m.prod μ ≪ N.map (Prod.map id S) := by
    have h3 : m.prod (M.map S) = N.map (Prod.map id S) := by
      have := Measure.map_prod_map m M measurable_id mS
      rw [Measure.map_id] at this; exact this
    rw [← h3]
    exact (Measure.AbsolutelyContinuous.refl _).prod hac
  have mF : Measurable fun p : Q × Fld B => restrictField (ballW z₀ (ρ / 2)) (chg γ C (Φ p.1) p.2) := mr.comp (mc γ)
  refine domGFF_iff.2 (Dom.mono (domGFF_iff.1 ?_) (a1.map mF))
  rw [Measure.map_map mF (measurable_id.prodMap mS)]
  refine dom_of_diff (mF.comp (measurable_id.prodMap mS)) mX (e1 ▸ d1) (ae_of_all _ fun p => ?_)
  have hc := hΦ p.1
  have cv := fromC_cont p.2.2
  have cc := hc.corr_cont γ
  have cu : ContinuousOn (fun z => fromC p.2.2 (Φ p.1 z)) (points C) := cv.comp hc.diff.continuousOn hc.maps
  obtain ⟨c, c1, c2⟩ := hK1 (chg 0 C (Φ p.1) p.2.1)
  refine ⟨fun z => c z + (corr γ (Φ p.1) z + fromC p.2.2 (Φ p.1 z)), c1.continuousOn.add ((cc.mono hb).add (cu.mono hb)), ?_⟩
  show restrictField _ (chg γ C (Φ p.1) (p.2.1 + regular B (fromC p.2.2))) = _
  rw [chg_add γ hc _ cv, chg_eq γ hc, ← chg_zero, rest_add hb, rest_add hb, c2, rest_reg hb (loc_cont cc), rest_reg hb (loc_cont cu),
    reg_add3 (loc_cont c1.continuousOn) (loc_cont (cc.mono hb)) (loc_cont (cu.mono hb)), add_assoc, add_assoc]

end CriticalFK.P155
