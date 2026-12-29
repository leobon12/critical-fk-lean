import CriticalFK.P104Run
import CriticalFK.P104Limit
import CriticalFK.P104Dense
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! P104: **L4.7**, the factorization at a stopping time of the lengths. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P104
open MoT.Anc6 (toStrip ofStrip)
open S05
open LQGMetric (pairJ pairJInv CoordJ)

/-! ### Two measures with the same products -/

theorem ext_mul {Z T : Type*} [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z] [HasOuterApproxClosed Z]
    [MeasurableSpace T] [TopologicalSpace T] [BorelSpace T] [HasOuterApproxClosed T] {μ ν : Measure (Z × T)} [IsFiniteMeasure μ]
    (h : ∀ (f : Z →ᵇ ℝ≥0) (g : T →ᵇ ℝ≥0), ∫⁻ p, f p.1 * g p.2 ∂μ = ∫⁻ p, f p.1 * g p.2 ∂ν) : μ = ν := by
  let e : (Z × T) ≃ᵐ ((Unit → Z) × (Unit → T)) := .symm <| .prodCongr (.funUnique ..) (.funUnique ..)
  rw [← e.map_measurableEquiv_injective.eq_iff]
  refine Measure.ext_of_lintegral_prod_mul_prod_boundedContinuousFunction fun f g => ?_
  rw [lintegral_map_equiv, lintegral_map_equiv]
  simpa [e] using! h (f ()) (g ())

/-- It is enough to have the tests with values at most one. -/
theorem ext_mul_one {Z T : Type*} [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z] [HasOuterApproxClosed Z]
    [MeasurableSpace T] [TopologicalSpace T] [BorelSpace T] [HasOuterApproxClosed T] {μ ν : Measure (Z × T)} [IsFiniteMeasure μ]
    (h : ∀ (f : Z →ᵇ ℝ≥0) (g : T →ᵇ ℝ≥0), (∀ z, f z ≤ 1) → ∫⁻ p, f p.1 * g p.2 ∂μ = ∫⁻ p, f p.1 * g p.2 ∂ν) : μ = ν := by
  refine ext_mul fun f g => ?_
  set C : ℝ≥0 := nndist f 0 + 1
  have hC : C ≠ 0 := by positivity
  have hle : ∀ z, C⁻¹ * f z ≤ 1 := fun z => by
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact (BoundedContinuousFunction.NNReal.upper_bound f z).trans (le_add_of_nonneg_right zero_le_one)
  let f' : Z →ᵇ ℝ≥0 := .mkOfBound ⟨fun z => C⁻¹ * f z, continuous_const.mul f.continuous⟩ 1 fun x y => by
    have h1 : ((C⁻¹ * f x : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hle x
    have h2 : ((C⁻¹ * f y : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hle y
    show dist (C⁻¹ * f x) (C⁻¹ * f y) ≤ 1
    rw [NNReal.dist_eq, abs_le]
    exact ⟨by linarith [NNReal.coe_nonneg (C⁻¹ * f x)], by linarith [NNReal.coe_nonneg (C⁻¹ * f y)]⟩
  have key := h f' g hle
  have e : ∀ p : Z × T, ((f' p.1 : ℝ≥0) : ℝ≥0∞) * g p.2 = ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * (f p.1 * g p.2) := fun p => by
    show ((C⁻¹ * f p.1 : ℝ≥0) : ℝ≥0∞) * g p.2 = _
    rw [ENNReal.coe_mul, mul_assoc]
  simp only [e] at key
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top] at key
  exact (ENNReal.mul_right_inj (ENNReal.coe_ne_zero.2 (inv_ne_zero hC)) ENNReal.coe_ne_top).1 key

variable {γ : ℝ} {A : Set HField}

theorem J_le (h : S04.Subcritical γ) (z : Split) : J γ z univ ≤ 1 := by
  show (S04.sampledRootLaw γ _).map _ univ ≤ 1
  rw [Measure.map_apply (P91.measurable_mark _) MeasurableSet.univ]; exact P101.K_le (Or.inl h) _

/-- The disk law as a kernel. -/
def jKer (h : S04.Subcritical γ) : Kernel Split MarkedD := ⟨J γ, P101.measurable_J (Or.inl h)⟩
instance (h : S04.Subcritical γ) : IsFiniteKernel (jKer h) := ⟨⟨1, ENNReal.one_lt_top, J_le h⟩⟩

theorem Parent.good (h : S04.Subcritical γ) (hAF : ∀ k ∈ A, Fine γ k) {d : MarkedD} (H : Parent γ A d) : GoodD d := by
  have K := hAF _ H.mem
  have e : area d = AM γ (ofStrip γ d.1.1.1) := by
    show ((d.1.1.2.1 : FiniteMeasure ℂ) : Measure ℂ) = _
    rw [H.state]; exact state_area h K
  exact ⟨H.tgt, by rw [e]; exact AM_ball _ _, by rw [e]; exact AM_ne K⟩

/-- The canonical field, a measurable function on all disks. -/
def cn (γ : ℝ) (d : MarkedD) : HField := canon γ (unitField γ d.1.1) (area d) (mk1 d.2)

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Integrals under the image of a weighted measure. -/
theorem lint_weight {Y : Type*} [MeasurableSpace Y] {w : Ω → ℝ≥0∞} (hw : AEMeasurable w ν) {R : Ω → Y} (hR : AEMeasurable R ν) {H : Y → ℝ≥0∞}
    (hH : Measurable H) : ∫⁻ y, H y ∂(ν.withDensity w).map R = ∫⁻ p, w p * H (R p) ∂ν := by
  rw [lintegral_map' hH.aemeasurable (hR.mono_ac (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀ hw (g := fun p => H (R p)) (hH.comp_aemeasurable hR)

/-- **The last step**: from the continuous tests of the canonical field to all invariant tests. -/
theorem all_tests [IsFiniteMeasure ν] (h : S04.Subcritical γ) (hAm : MeasurableSet A) (hAF : ∀ k ∈ A, Fine γ k)
    (hAi : ∀ g : S04.DiskAut, ∀ k ∈ A, P88.moved γ g k ∈ A) (hA : ∀ s : ℝ, ∀ᵐ ω ∂S04.shapeLaw γ, ofStrip γ (S04.diskField γ s ω) ∈ A)
    {R : Ω → CoordJ → ℝ} (hR : AEMeasurable R ν) {Z : Ω → Split} (hZ : AEMeasurable Z ν) (hZp : ∀ᵐ p ∂ν, Z p ∈ positiveSplits)
    {w1 w2 : Ω → ℝ≥0∞} (hw1 : AEMeasurable w1 ν) (hw2 : AEMeasurable w2 ν) (h1 : ∀ p, w1 p ≤ 1)
    (key : ∀ (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (ψ : Split →ᵇ ℝ≥0), (∀ v, Φ v ≤ 1) →
      ∫⁻ p, Φ (R p) * w1 p * ψ (Z p) ∂ν = ∫⁻ p, jInt γ (ctest γ Φ) (Z p) * w2 p * ψ (Z p) ∂ν)
    {F : MarkedD → ℝ≥0∞} (hF : Measurable F) (hFi : MarkInvariant γ F) :
    (∀ᵐ p ∂ν, w1 p ≠ 0 → pairJInv hWin (R p) ∈ A) ∧
      ∫⁻ p, F (model γ (pairJInv hWin (R p), Z p)) * w1 p ∂ν = ∫⁻ p, jInt γ F (Z p) * w2 p ∂ν := by
  have hc : Measurable (cn γ) := measurable_canon1 γ
  have hpj := (LQGMetric.measurableEmbedding_pairJ hWin).measurable
  have hg : Measurable fun q : Split × MarkedD => (pairJ hWin (cn γ q.2), q.1) := (hpj.comp (hc.comp measurable_snd)).prodMk measurable_fst
  set ρ1 : Measure ((CoordJ → ℝ) × Split) := (ν.withDensity w1).map fun p => (R p, Z p) with hρ1
  set ρ2 : Measure ((CoordJ → ℝ) × Split) := (((ν.withDensity w2).map Z) ⊗ₘ (jKer h)).map fun q => (pairJ hWin (cn γ q.2), q.1) with hρ2
  have l1 : ∀ {H : (CoordJ → ℝ) × Split → ℝ≥0∞}, Measurable H → ∫⁻ y, H y ∂ρ1 = ∫⁻ p, w1 p * H (R p, Z p) ∂ν := fun hH =>
    lint_weight hw1 (hR.prodMk hZ) hH
  have hsf : SFinite ((ν.withDensity w2).map Z) := inferInstance
  have l2 : ∀ {H : (CoordJ → ℝ) × Split → ℝ≥0∞}, Measurable H → ∫⁻ y, H y ∂ρ2 = ∫⁻ p, w2 p * ∫⁻ d, H (pairJ hWin (cn γ d), Z p) ∂J γ (Z p) ∂ν := fun {H} hH => by
    have hG : Measurable fun q : Split × MarkedD => H (pairJ hWin (cn γ q.2), q.1) := hH.comp hg
    rw [hρ2, lintegral_map hH hg]
    refine (Measure.lintegral_compProd hG).trans ?_
    exact lint_weight hw2 hZ (Measurable.lintegral_kernel_prod_right' (κ := jKer h) hG)
  have hfin : IsFiniteMeasure ρ1 := by
    have : IsFiniteMeasure (ν.withDensity w1) := isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top ν univ)
      ((lintegral_mono h1).trans (by rw [lintegral_one])))
    infer_instance
  have hgood : ∀ᵐ p ∂ν, ∀ᵐ d ∂J γ (Z p), GoodD d ∧ mk1 d.2 = d.2 := hZp.mono fun p hp => (parent_ae h hAm hA hp).mono fun d H => ⟨H.good h hAF, mk1_eq H.tgt⟩
  have hρ : ρ1 = ρ2 := by
    refine ext_mul_one fun Φ ψ hΦ => ?_
    have mH : Measurable fun y : (CoordJ → ℝ) × Split => ((Φ y.1 : ℝ≥0) : ℝ≥0∞) * ψ y.2 :=
      (Φ.continuous.measurable.comp measurable_fst).coe_nnreal_ennreal.mul (ψ.continuous.measurable.comp measurable_snd).coe_nnreal_ennreal
    rw [l1 mH, l2 mH]
    calc ∫⁻ p, w1 p * (Φ (R p) * ψ (Z p)) ∂ν = ∫⁻ p, Φ (R p) * w1 p * ψ (Z p) ∂ν := lintegral_congr fun p => by ring
      _ = ∫⁻ p, jInt γ (ctest γ Φ) (Z p) * w2 p * ψ (Z p) ∂ν := key Φ ψ hΦ
      _ = _ := lintegral_congr_ae (hgood.mono fun p hp => by
        simp only
        rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top]
        have : jInt γ (ctest γ Φ) (Z p) = ∫⁻ d, Φ (pairJ hWin (cn γ d)) ∂J γ (Z p) := lintegral_congr_ae (hp.mono fun d hd => by
          show ctest γ Φ d = ((Φ (pairJ hWin (canon γ (unitField γ d.1.1) (area d) (mk1 d.2))) : ℝ≥0) : ℝ≥0∞)
          rw [hd.2]; exact ite_eq_left hd.1)
        rw [this]; ring)
  constructor
  · have mS : MeasurableSet {y : (CoordJ → ℝ) × Split | pairJInv hWin y.1 ∈ Aᶜ} :=
      ((LQGMetric.measurable_pairJInv hWin).comp measurable_fst) hAm.compl
    have mH : Measurable ({y : (CoordJ → ℝ) × Split | pairJInv hWin y.1 ∈ Aᶜ}.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator mS
    have h2 := l2 mH
    rw [← hρ, l1 mH] at h2
    have h3 : ∫⁻ p, w2 p * ∫⁻ d, {y : (CoordJ → ℝ) × Split | pairJInv hWin y.1 ∈ Aᶜ}.indicator (fun _ => (1 : ℝ≥0∞)) (pairJ hWin (cn γ d), Z p) ∂J γ (Z p) ∂ν = 0 := by
      refine (lintegral_congr_ae (g := fun _ => 0) (hZp.mono fun p hp => ?_)).trans lintegral_zero
      have : ∫⁻ d, {y : (CoordJ → ℝ) × Split | pairJInv hWin y.1 ∈ Aᶜ}.indicator (fun _ => (1 : ℝ≥0∞)) (pairJ hWin (cn γ d), Z p) ∂J γ (Z p) = 0 := by
        refine (lintegral_congr_ae (g := fun _ => 0) ((canon_ae h hAm hAi hA hp).mono fun d hd => ?_)).trans lintegral_zero
        refine indicator_of_notMem (fun k => ?_) _
        change pairJInv hWin (pairJ hWin (cn γ d)) ∈ Aᶜ at k
        rw [LQGMetric.pairJInv_pairJ] at k; exact k hd
      simp only [this, mul_zero]
    rw [h3] at h2
    have h4 := (lintegral_eq_zero_iff' (hw1.mul (mH.comp_aemeasurable (hR.prodMk hZ)))).1 h2
    filter_upwards [h4] with p hp hne
    by_contra hnA
    have h5 : w1 p * ({y : (CoordJ → ℝ) × Split | pairJInv hWin y.1 ∈ Aᶜ}.indicator (fun _ => (1 : ℝ≥0∞))) (R p, Z p) = 0 := hp
    rw [indicator_of_mem (show (R p, Z p) ∈ {y : (CoordJ → ℝ) × Split | pairJInv hWin y.1 ∈ Aᶜ} from hnA), mul_one] at h5
    exact hne h5
  · have mH : Measurable fun y : (CoordJ → ℝ) × Split => F (model γ (pairJInv hWin y.1, y.2)) :=
      hF.comp ((measurable_model h.2.ne).comp (((LQGMetric.measurable_pairJInv hWin).comp measurable_fst).prodMk measurable_snd))
    have h2 := l2 mH
    rw [← hρ, l1 mH] at h2
    calc ∫⁻ p, F (model γ (pairJInv hWin (R p), Z p)) * w1 p ∂ν = ∫⁻ p, w1 p * F (model γ (pairJInv hWin (R p), Z p)) ∂ν :=
          lintegral_congr fun p => mul_comm _ _
      _ = _ := h2
      _ = _ := lintegral_congr_ae (hZp.mono fun p hp => by
        simp only [LQGMetric.pairJInv_pairJ]
        rw [jInt_rep h hp hF hFi, mul_comm]; rfl)

/-! ### The theorem -/

theorem pos_survives {μ : Measure (MarkedD × Geometry)} (hX : AEMeasurable (fun p : MarkedD × Geometry => pinchRun γ p.1 p.2) μ)
    (hS : ∀ᵐ p ∂μ, Sample γ A p) (t : ℝ≥0) :
    ∀ᵐ e ∂μ.map (fun p : MarkedD × Geometry => pinchRun γ p.1 p.2), e.lengths.val t ∈ positiveSplits → Survives e t := by
  have hm : MeasurableSet {e : E | e.lengths.val t ∈ positiveSplits → Survives e t} := by
    have : {e : E | e.lengths.val t ∈ positiveSplits → Survives e t} = {e : E | e.lengths.val t ∈ positiveSplits}ᶜ ∪ {e : E | Survives e t} := by
      ext e; simp [imp_iff_not_or]
    rw [this]; exact (posSet t).compl.union (P114.measurableSet_survives t)
  refine (ae_map_iff hX hm).2 (hS.mono fun p H hp => ?_)
  by_contra hns
  rw [H.dead t hns] at hp; exact lt_irrefl (0 : ℝ) hp.1

/-- The factorization at every stopping time of the lengths, for one split. -/
theorem stopping_core (h : S04.Subcritical γ) (hAm : MeasurableSet A) (hAF : ∀ k ∈ A, Fine γ k)
    (hAi : ∀ g : S04.DiskAut, ∀ k ∈ A, P88.moved γ g k ∈ A) (hA : ∀ s : ℝ, ∀ᵐ ω ∂S04.shapeLaw γ, ofStrip γ (S04.diskField γ s ω) ∈ A)
    {μ : Measure (MarkedD × Geometry)} [IsFiniteMeasure μ] (hX : AEMeasurable (fun p : MarkedD × Geometry => pinchRun γ p.1 p.2) μ)
    (hS : ∀ᵐ p ∂μ, Sample γ A p)
    (hfac : ∀ N k, MarkedFactorization γ (μ.map fun p => pinchRun γ p.1 p.2) (fun _ => tk N k) (lengthPast (tk N k)))
    {τ : E → ℝ≥0} (hτ : IsCompletedLengthStop (μ.map fun p => pinchRun γ p.1 p.2) τ) :
    MarkedFactorizationOn γ μ (fun p => pinchRun γ p.1 p.2) τ (completedStopPast (μ.map fun p => pinchRun γ p.1 p.2) τ) := by
  intro n pick hp hinj F hF hFi hF1 G hG hGi hG1 A0 hA0 hsel
  set X : MarkedD × Geometry → E := fun p => pinchRun γ p.1 p.2 with hXdef
  have hsel' : ∀ᵐ p ∂μ, X p ∈ A0 → Selected (X p) (τ (X p)) (pick (X p)) := hsel
  have hτm := past_ae hτ (stop_measurable hτ)
  have hpm := past_ae hτ hp
  have hA0n := past_null hτ hA0
  have ST : Stopped (μ.map X) τ A0 pick := ⟨hτ, hA0, hp, hinj, selected_ae hX hτm hpm hA0n hsel'⟩
  have hB : NullMeasurableSet (X ⁻¹' A0) μ := (setLIntegral_map_ae hX hA0n (f := fun _ => 0) aemeasurable_const).1
  have hae : ∀ᵐ p ∂μ.restrict (X ⁻¹' A0), Sample γ A p ∧ Survives (X p) (τ (X p)) := by
    refine (ae_restrict_iff'₀ hB).2 ?_
    filter_upwards [hS, hsel'] with p a b hpA
    exact ⟨a, (b hpA).1⟩
  have hR : AEMeasurable (fun p => rd γ (X p) (τ (X p))) (μ.restrict (X ⁻¹' A0)) := by
    refine aemeasurable_of_tendsto_metrizable_ae' (f := fun N p => rd γ (X p) (dyadicAbove N (τ (X p)))) (fun N => ?_)
      (hae.mono fun p hp => hp.1.rd_tendsto h hAF hp.2)
    have := slice_glue hτ N (f := fun e => rd γ e (dyadicAbove N (τ e))) (g := fun k e => rd γ e (tk N k)) (fun k => (measurable_rd γ _).aemeasurable)
      fun k e he => by rw [show dyadicAbove N (τ e) = tk N k from he]
    exact (this.comp_aemeasurable hX).restrict
  have hZ : AEMeasurable (fun p => (X p).lengths.val (τ (X p))) μ := by
    obtain ⟨τ', k1, k2⟩ := hτm
    have : AEMeasurable (fun e : E => e.lengths.val (τ e)) (μ.map X) :=
      ⟨fun e => e.lengths.val (τ' e), measurable_eval P114.measurable_lengths k1, k2.mono fun e he => by simp only [he]⟩
    exact this.comp_aemeasurable hX
  obtain ⟨a1, a2⟩ := all_tests (ν := μ.restrict (X ⁻¹' A0)) h hAm hAF hAi hA hR hZ.restrict (hae.mono fun p hp => hp.1.pos _ hp.2)
    ((pay_ae hG hpm).comp_aemeasurable hX).restrict ((ker_ae h hG hpm).comp_aemeasurable hX).restrict (fun p => pay_le hG1 pick (X p)) (fun Φ ψ hΦ => by
      have T : Tests γ (ctest γ Φ) G := ⟨measurable_ctest γ Φ, testF_inv γ _, fun d => by
        unfold ctest testF; split_ifs
        · exact ENNReal.coe_le_one_iff.2 (hΦ _)
        · exact zero_le, hG, hGi, hG1⟩
      have := stop_test h hX ST T hfac (fun N k => pos_survives hX hS _) (hS.mono fun p H => H.pos) hsel' (hS.mono fun p H hs => by
          rw [H.test h hAF hs]
          have h1 := (ENNReal.continuous_coe.tendsto _).comp ((Φ.continuous.tendsto _).comp (H.rd_tendsto h hAF hs))
          refine h1.congr' ?_
          have h2 : Tendsto (fun N => ((dyadicAbove N (τ (X p)) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 ((τ (X p) : ℝ≥0) : ℝ≥0∞)) := ENNReal.tendsto_coe.2 (tendsto_dyadic _)
          filter_upwards [h2.eventually (gt_mem_nhds hs)] with N hN
          exact (H.test h hAF hN Φ).symm) (fun z _ => J_le h z) (jInt_cont h Φ) ψ
      refine Eq.trans ?_ this
      exact lintegral_congr_ae (hae.mono fun p hp => by simp only [Function.comp_apply]; rw [hp.1.test h hAF hp.2]))
    hF hFi
  have e1 : ∫⁻ p in X ⁻¹' A0, postValue (X p) (τ (X p)) F * ∏ i, jumpPayload (X p) (pick (X p) i) (G i) ∂μ =
      ∫⁻ p in X ⁻¹' A0, F (model γ (pairJInv hWin (rd γ (X p) (τ (X p))), (X p).lengths.val (τ (X p)))) * (pay G pick ∘ X) p ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [a1, hae] with p b1 b2
    by_cases h0 : (pay G pick ∘ X) p = 0
    · have h0' : ∏ i, jumpPayload (X p) (pick (X p) i) (G i) = 0 := h0
      simp only [h0, h0', mul_zero]
    · rw [b2.1.represent h hAF b2.2 (b1 h0) hFi]; rfl
  exact e1.trans a2

/-- **L4.7, the stopping time**: from the first clause of `P4_6`, the regularity and the readout of the exploration, and the
continuity of the branch. -/
theorem L4_7_stopping_of (h1 : CriticalFK.S05.P4_6) (h2 : CriticalFK.S05.ExplorationRegularity) (h3 : CriticalFK.S05.ExplorationReadout)
    (h4 : CriticalFK.S05.U4_4_exploration) : CriticalFK.S05.L4_7_stopping := by
  intro γ hγ
  have h := P101.sub_iff.1 hγ
  obtain ⟨A, hAm, hAF, hAi, hA⟩ := exists_fine h
  filter_upwards [sample_ae h2 h3 h4 hγ hAm hA, ae_all_iff.2 fun N => ae_all_iff.2 fun k => h1.1 γ hγ (tk N k)] with z a b τ hτ _
  obtain ⟨-, hX, hP, hS⟩ := a
  have : IsProbabilityMeasure ((J γ z).prod (branchLaw (kappa γ))) := (Measure.isProbabilityMeasure_map_iff hX).1 hP
  exact stopping_core h hAm hAF hAi hA hX hS b hτ

/-- **L4.7.** -/
theorem L4_7_of (h1 : CriticalFK.S05.P4_6) (h2 : CriticalFK.S05.ExplorationRegularity) (h3 : CriticalFK.S05.ExplorationReadout)
    (h4 : CriticalFK.S05.U4_4_exploration) (h5 : CriticalFK.S05.U4_4_splitkernel) : CriticalFK.S05.L4_7 :=
  ⟨L4_7_stopping_of h1 h2 h3 h4, prescribedStart_of h5⟩

end CriticalFK.P104
