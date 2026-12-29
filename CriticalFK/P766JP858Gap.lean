import CriticalFK.P766JP858Core
import CriticalFK.P766JPlan

/-! Copy of `P858Gap` for the path `jumpReadout` (P766).
P858: `P470.Gap7`, the transfer from the law at a time of the path to `S05.MarkedFactorizationOn` on `S44.cutLaw z`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J.P858
open CriticalFK.P470
open S05 S07 S11 S44 P470
open P104 (cn ctest rd model jInt)
open LQGMetric (CoordJ pairJ pairJInv)

/-- **The remaining disk at the time**, as the model disk of its canonical field and of the value of the path. -/
theorem kern {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → E} (hX : AEMeasurable X μ) (hN : ∀ᵐ p ∂μ, Nice (X p))
    {T : LengthPath → ℝ≥0∞} (mT : Measurable T) (hO : StableO T)
    (law : ∀ (n : ℕ) (t : Tst n), t.Open T → t.Ok T → ∀ Φ : (CoordJ → ℝ) →ᵇ ℝ≥0,
      ∫⁻ p, t.W (X p) * postValue (X p) (tm T (X p).lengths) (ctest 2 Φ) ∂μ =
        ∫⁻ p, t.M (X p).lengths * jInt 2 (ctest 2 Φ) ((X p).lengths.val (tm T (X p).lengths)) ∂μ)
    {n : ℕ} {S : Set (ℝ≥0 × (ℝ≥0 → Split))} (hS : MeasurableSet S) {f : ℝ≥0 × (ℝ≥0 → Split) → Fin n → ℝ≥0 × Bool} (hf : Measurable f)
    {G : Fin n → S05.D → ℝ≥0∞} (hG : ∀ i, Measurable (G i)) (hGi : ∀ i, RootInvariant 2 (G i)) (hG1 : ∀ i d, G i d ≤ 1)
    {F : MarkedD → ℝ≥0∞} (hF : Measurable F) (hFi : MarkInvariant 2 F) :
    (∀ᵐ p ∂μ.restrict ((fun p => (X p).lengths) ⁻¹' Bs T S f), ∏ i, jumpPayload (X p) (f (see T (X p).lengths) i) (G i) ≠ 0 →
      Fine (pairJInv hWin (P104.rd 2 (X p) (tm T (X p).lengths)))) ∧
    ∫⁻ p in (fun p => (X p).lengths) ⁻¹' Bs T S f, F (model 2 (pairJInv hWin (P104.rd 2 (X p) (tm T (X p).lengths)), (X p).lengths.val (tm T (X p).lengths))) *
        ∏ i, jumpPayload (X p) (f (see T (X p).lengths) i) (G i) ∂μ =
      ∫⁻ p in (fun p => (X p).lengths) ⁻¹' Bs T S f, jInt 2 F ((X p).lengths.val (tm T (X p).lengths)) *
        ∏ i, jumpMean (X p).lengths (f (see T (X p).lengths) i) (G i) ∂μ := by
  obtain ⟨D, hDm, hDF, hDi, hD⟩ := exists_fine
  have hL : AEMeasurable (fun p => (X p).lengths) μ := P114.measurable_lengths.comp_aemeasurable hX
  have mB : MeasurableSet (Bs T S f) := measurable_Bs mT hS hf
  set C : Set Ω := (fun p => (X p).lengths) ⁻¹' Bs T S f with hCdef
  have hC : NullMeasurableSet C μ := hL.nullMeasurableSet_preimage mB
  set Z : Ω → Split := fun p => (X p).lengths.val (tm T (X p).lengths) with hZdef
  set R : Ω → CoordJ → ℝ := fun p => P104.rd 2 (X p) (tm T (X p).lengths) with hRdef
  let w1 : Ω → ℝ≥0∞ := fun p => ∏ i, jumpPayload (X p) (f (see T (X p).lengths) i) (G i)
  let w2 : Ω → ℝ≥0∞ := fun p => ∏ i, jumpMean (X p).lengths (f (see T (X p).lengths) i) (G i)
  have mfs : Measurable fun v : LengthPath => f (see T v) := hf.comp (measurable_see mT)
  have hae : ∀ᵐ p ∂μ.restrict C, Nice (X p) ∧ (X p).lengths ∈ Bs T S f ∧ Survives (X p) (tm T (X p).lengths) := by
    refine (ae_restrict_iff'₀ hC).2 ?_
    filter_upwards [hN] with p a h
    exact ⟨a, h, a.alive h.2.2.1⟩
  have hZ : AEMeasurable Z μ := (measurable_at mT).comp_aemeasurable hL
  have hR : AEMeasurable R (μ.restrict C) := aem_rd hX.restrict (hae.mono fun p h => h.1) mT (hae.mono fun p h => h.2.2)
  have hw1 : AEMeasurable w1 μ := Finset.aemeasurable_fun_prod _ fun i _ =>
    (P104.measurable_payload (((measurable_pi_apply i).comp mfs).comp P114.measurable_lengths) (hG i)).comp_aemeasurable hX
  have hw2 : AEMeasurable w2 μ := Finset.aemeasurable_fun_prod _ fun i _ => (measurable_mean mfs i (hG i)).comp_aemeasurable hL
  obtain ⟨a1, a2⟩ := all_tests (ν := μ.restrict C) hDm hDF hDi hD hR hZ.restrict (hae.mono fun p h => h.2.1.2.2.1) hw1.restrict hw2.restrict
    (fun p => Finset.prod_le_one fun i _ => P104.payload_le _ _ (hG1 i)) (fun Φ ψ hΦ => by
      set c : ℝ≥0 := nndist ψ 0 + 1 with hcdef
      have hc : c ≠ 0 := by positivity
      have hc' : (c⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero hc
      have mψ : Measurable fun x : Split => ((c⁻¹ * ψ x : ℝ≥0) : ℝ≥0∞) := (measurable_const.mul ψ.continuous.measurable).coe_nnreal_ennreal
      have lψ : ∀ x : Split, ((c⁻¹ * ψ x : ℝ≥0) : ℝ≥0∞) ≤ 1 := fun x => by
        refine ENNReal.coe_le_one_iff.2 ?_
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact (BoundedContinuousFunction.NNReal.upper_bound ψ x).trans (le_add_of_nonneg_right zero_le_one)
      let t := tst mT hS hf hG hGi hG1 mψ lψ
      have h := law n t (tst_open mT hS hf hG hGi hG1 mψ lψ hO) (tst_ok mT hS hf hG hGi hG1 mψ lψ) Φ
      let θ₀ : LengthPath → ℝ≥0∞ := fun v => ((c⁻¹ * ψ (v.val (tm T v)) : ℝ≥0) : ℝ≥0∞)
      have hθ : ∀ p, p ∈ C → t.θ (X p).lengths = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * ψ (Z p) := fun p hp =>
        (indicator_of_mem (show (X p).lengths ∈ Bs T S f from hp) θ₀).trans (ENNReal.coe_mul _ _)
      have hθ' : ∀ p, p ∉ C → t.θ (X p).lengths = 0 := fun p hp => indicator_of_notMem (show (X p).lengths ∉ Bs T S f from hp) θ₀
      have e1 : ∫⁻ p, t.W (X p) * postValue (X p) (tm T (X p).lengths) (ctest 2 Φ) ∂μ =
          ∫⁻ p in C, ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * (Φ (R p) * w1 p * ψ (Z p)) ∂μ := by
        rw [← lintegral_indicator₀ hC]
        refine lintegral_congr_ae ?_
        filter_upwards [hN] with p a
        by_cases hp : p ∈ C
        · rw [indicator_of_mem hp, a.test (a.alive hp.2.2.1)]
          show t.θ (X p).lengths * w1 p * _ = _
          rw [hθ p hp]; ring
        · rw [indicator_of_notMem hp]
          show t.θ (X p).lengths * w1 p * _ = _
          rw [hθ' p hp, zero_mul, zero_mul]
      have e2 : ∫⁻ p, t.M (X p).lengths * jInt 2 (ctest 2 Φ) ((X p).lengths.val (tm T (X p).lengths)) ∂μ =
          ∫⁻ p in C, ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * (jInt 2 (ctest 2 Φ) (Z p) * w2 p * ψ (Z p)) ∂μ := by
        rw [← lintegral_indicator₀ hC]
        refine lintegral_congr fun p => ?_
        by_cases hp : p ∈ C
        · rw [indicator_of_mem hp]
          show t.θ (X p).lengths * w2 p * _ = _
          rw [hθ p hp]; ring
        · rw [indicator_of_notMem hp]
          show t.θ (X p).lengths * w2 p * _ = _
          rw [hθ' p hp, zero_mul, zero_mul]
      rw [e1, e2, lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top] at h
      exact (ENNReal.mul_right_inj (ENNReal.coe_ne_zero.2 hc') ENNReal.coe_ne_top).1 h) hF hFi
  exact ⟨a1.mono fun p h k => hDF _ (h k), a2⟩

/-- **The factorization at the time**, for any sample space. -/
theorem core {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → E} (hX : AEMeasurable X μ) (hN : ∀ᵐ p ∂μ, Nice (X p))
    {T : LengthPath → ℝ≥0∞} (mT : Measurable T) (hO : StableO T) {τ : E → ℝ≥0} (hT : ∀ᵐ p ∂μ, T (X p).lengths = τ (X p))
    (hraw : ∀ᵐ p ∂μ, Survives (X p) (tm T (X p).lengths) → remSplit (X p) (tm T (X p).lengths) = (X p).lengths.val (tm T (X p).lengths))
    (law : ∀ (n : ℕ) (t : Tst n), t.Open T → t.Ok T → ∀ Φ : (CoordJ → ℝ) →ᵇ ℝ≥0,
      ∫⁻ p, t.W (X p) * postValue (X p) (tm T (X p).lengths) (ctest 2 Φ) ∂μ =
        ∫⁻ p, t.M (X p).lengths * jInt 2 (ctest 2 Φ) ((X p).lengths.val (tm T (X p).lengths)) ∂μ) :
    MarkedFactorizationOn 2 μ X τ (lengthStopPast τ) := by
  intro n pick hp hinj F hF hFi hF1 G hG hGi hG1 A hA hsel
  obtain ⟨S, hS, rfl⟩ := hA
  obtain ⟨f, hf, hpf⟩ := hp.exists_eq_measurable_comp
  have hL : AEMeasurable (fun p => (X p).lengths) μ := P114.measurable_lengths.comp_aemeasurable hX
  have mB : MeasurableSet (Bs T S f) := measurable_Bs mT hS hf
  set C : Set Ω := (fun p => (X p).lengths) ⁻¹' Bs T S f with hCdef
  have hC : NullMeasurableSet C μ := hL.nullMeasurableSet_preimage mB
  have hsee : ∀ᵐ p ∂μ, tm T (X p).lengths = τ (X p) ∧ pick (X p) = f (see T (X p).lengths) := by
    filter_upwards [hT] with p h
    have e : tm T (X p).lengths = τ (X p) := by unfold tm; rw [h, ENNReal.toNNReal_coe]
    refine ⟨e, ?_⟩
    rw [hpf]; unfold see; rw [e]; rfl
  have hAC : X ⁻¹' ((fun e : E => (τ e, stoppedPath e.lengths (τ e))) ⁻¹' S) =ᵐ[μ] C := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hT, hsee, hN, hsel] with p h1 ⟨h2, h3⟩ h4 h5
    have e : see T (X p).lengths = (τ (X p), stoppedPath (X p).lengths (τ (X p))) := by unfold see; rw [h2]
    constructor
    · intro h
      obtain ⟨a, b⟩ := h5 h
      refine ⟨by rw [h1]; exact ENNReal.coe_lt_top, by rw [e]; exact h, by rw [h2]; exact h4.pos a, by rw [← h3]; exact hinj _, fun i => ?_⟩
      rw [← h3, h2]; exact b i
    · intro h
      have h6 := h.2.1
      rw [e] at h6; exact h6
  rw [setLIntegral_congr hAC, setLIntegral_congr hAC]
  have hae : ∀ᵐ p ∂μ.restrict C, Nice (X p) ∧ (X p).lengths ∈ Bs T S f ∧ Survives (X p) (tm T (X p).lengths) ∧
      tm T (X p).lengths = τ (X p) ∧ pick (X p) = f (see T (X p).lengths) ∧ remSplit (X p) (tm T (X p).lengths) = (X p).lengths.val (tm T (X p).lengths) := by
    refine (ae_restrict_iff'₀ hC).2 ?_
    filter_upwards [hN, hsee, hraw] with p a b c h
    exact ⟨a, h, a.alive h.2.2.1, b.1, b.2, c (a.alive h.2.2.1)⟩
  obtain ⟨a1, a2⟩ := kern hX hN mT hO law hS hf hG hGi hG1 hF hFi
  refine Eq.trans ?_ (a2.trans ?_)
  · refine lintegral_congr_ae ?_
    filter_upwards [a1, hae] with p b1 ⟨b2, b3, b4, b5, b6, b7⟩
    rw [b6, ← b5]
    by_cases h0 : ∏ i, jumpPayload (X p) (f (see T (X p).lengths) i) (G i) = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [b2.represent (B := {k | Fine k}) (fun k h => h) b4 (b1 h0) b7 hFi]
  · refine lintegral_congr_ae ?_
    filter_upwards [hae] with p ⟨b2, b3, b4, b5, b6, b7⟩
    rw [b6, ← b5]; rfl

theorem Gap7_of : CriticalFK.P766.J.Gap7 := by
  intro H z hz τ T mT hO hT hU hW
  have hNR := ae_nice H hz (R := fun e => T e.lengths = τ e ∧ (Survives e (tm T e.lengths) → remSplit e (tm T e.lengths) = e.lengths.val (tm T e.lengths))) (by
    filter_upwards [hT, hW] with w a b
    exact ⟨a, fun hs => b _ (by unfold tm; change T (ex w).lengths = _ at a; rw [a, ENNReal.toNNReal_coe]) hs⟩)
  have := J_prob hz.pos
  have := critLaw_prob
  have hfin : IsFiniteMeasure (S44.cutLaw z) := by
    show IsFiniteMeasure ((J 2 z).prod critLaw); infer_instance
  have hR : AEMeasurable (cutReadout 2) (S44.cutLaw z) := read_cut H.read hz.pos hz.meas
  have hX : AEMeasurable (fun p => (cutReadout 2 p).exploration) (S44.cutLaw z) := P231.measurable_explore.comp_aemeasurable hR
  have hN : ∀ᵐ p ∂S44.cutLaw z, Nice (cutReadout 2 p).exploration := hNR.mono fun p h => h.1
  obtain ⟨m, e⟩ := H.trans.2.2 z hz.pos 0
  refine core hX hN mT hO (hNR.mono fun p h => h.2.1) (hNR.mono fun p h => h.2.2) fun n t h1 h2 Φ => ?_
  have hJ : Measurable fun v : LengthPath => jInt 2 (ctest 2 Φ) (v.val (tm T v)) := (measurable_jInt Φ).comp (measurable_at mT)
  have h := (hU n t h1 h2 Φ).trans (t.swap H hz h2 hJ)
  have mM : Measurable t.M := t.mθ.mul (Finset.measurable_fun_prod _ fun i _ => measurable_mean t.mp i (t.mG i))
  have m1 : AEMeasurable (fun p => t.W (cutReadout 2 p).exploration * postValue (cutReadout 2 p).exploration (tm T (cutReadout 2 p).exploration.lengths) (ctest 2 Φ))
      (S44.cutLaw z) :=
    ((t.mθ.comp_aemeasurable (aem_len hR)).mul (Finset.aemeasurable_fun_prod _ fun i _ => aem_payload hR ((measurable_pi_apply i).comp t.mp) (t.mG i))).mul
      (aem_post hX hN mT Φ)
  have m2 : AEMeasurable (fun p => t.M (cutReadout 2 p).exploration.lengths *
      jInt 2 (ctest 2 Φ) ((cutReadout 2 p).exploration.lengths.val (tm T (cutReadout 2 p).exploration.lengths))) (S44.cutLaw z) :=
    (mM.mul hJ).comp_aemeasurable (aem_len hR)
  rw [← e] at m1 m2 ⊢
  rw [lintegral_map' m1 m, lintegral_map' m2 m]
  exact h

end CriticalFK.P766.J.P858
