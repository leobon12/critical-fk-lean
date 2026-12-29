import CriticalFK.P757Stop
import CriticalFK.P757Post
import CriticalFK.P104Run
import CriticalFK.P470Law

/-! P757: from the deterministic times and the continuous tests of the canonical field to every stopping time of the lengths and every invariant test,
at `γ = 2`, for one law of samples (after `P104Limit`, `P104Main`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT BoundedContinuousFunction
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P757
open S05
open P104 (pay ker jInt Selected Tests tk lt_dyadic tendsto_dyadic right_tendsto lhsN rhsN pay_ae pay_le post_le one_limit setLIntegral_map_ae isOpen_positive
  cn canon ctest model rd)
open P112 (Marks)
open P100 (Fine2 state)
open LQGMetric (CoordJ pairJ pairJInv)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → E} {n : ℕ}
  {τ : E → ℝ≥0} {A : Set E} {pick : E → Fin n → ℝ≥0 × Bool} {F : MarkedD → ℝ≥0∞} {G : Fin n → S05.D → ℝ≥0∞}

/-- **The factorization at the stopping time** for tests with a continuity property. -/
theorem stop_test (hX : AEMeasurable X μ) (H : Stopd (μ.map X) τ A pick) (T : Tests 2 F G)
    (hfac : ∀ N k, DetFac (μ.map X) (tk N k) F G)
    (hpos : ∀ N k, ∀ᵐ e ∂μ.map X, e.lengths.val (tk N k) ∈ positiveSplits → Survives e (tk N k))
    (hsp : ∀ᵐ p ∂μ, ∀ t, Survives (X p) t → (X p).lengths.val t ∈ positiveSplits) (hsel : ∀ᵐ p ∂μ, X p ∈ A → Selected (X p) (τ (X p)) (pick (X p)))
    (hcF : ∀ᵐ p ∂μ, Survives (X p) (τ (X p)) →
      Tendsto (fun N => postValue (X p) (dyadicAbove N (τ (X p))) F) atTop (𝓝 (postValue (X p) (τ (X p)) F)))
    (hcJ : ContinuousOn (jInt 2 F) positiveSplits) (ψ : Split →ᵇ ℝ≥0) :
    (∫⁻ p in X ⁻¹' A, postValue (X p) (τ (X p)) F * pay G pick (X p) * ψ ((X p).lengths.val (τ (X p))) ∂μ) =
      ∫⁻ p in X ⁻¹' A, jInt 2 F ((X p).lengths.val (τ (X p))) * ker 2 G pick (X p) * ψ ((X p).lengths.val (τ (X p))) ∂μ := by
  have hψ : Measurable fun z : Split => (ψ z : ℝ≥0∞) := ψ.continuous.measurable.coe_nnreal_ennreal
  have hA := H.mA.nullMeasurableSet (μ := μ.map X)
  have hv := H.mp
  have m1 := fun N => lhsN_ae (P := μ.map X) H.stop N T.mF (pay_ae T.mG hv.aemeasurable) hψ
  have m2 := fun N => rhsN_ae (P := μ.map X) H.stop N T.mF (measurable_ker T.mG hv).aemeasurable hψ
  have hB := (setLIntegral_map_ae hX hA (m1 0)).1
  have key : ∀ N, (∫⁻ p in X ⁻¹' A, lhsN F (pay G pick) (fun z => ψ z) τ N (X p) ∂μ) = ∫⁻ p in X ⁻¹' A, rhsN 2 F (ker 2 G pick) (fun z => ψ z) τ N (X p) ∂μ :=
    fun N => by
      rw [← (setLIntegral_map_ae hX hA (m1 N)).2, ← (setLIntegral_map_ae hX hA (m2 N)).2]
      exact dyadic_test H T N (hfac N) (hpos N) hψ
  have hbd := fun z => ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound ψ z)
  have top1 : ∀ {x : ℝ≥0∞}, x ≤ 1 → x ≠ ⊤ := fun h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  have l1 := one_limit (μ := μ) hB (nndist ψ 0) (fun N => (m1 N).comp_aemeasurable hX) (b := fun p => postValue (X p) (τ (X p)) F * pay G pick (X p) *
      ψ ((X p).lengths.val (τ (X p)))) (fun N p => by
        show lhsN _ _ _ _ _ _ ≤ _
        unfold lhsN; split_ifs
        · exact (mul_le_mul' (mul_le_mul' (post_le T.bF _ _) (pay_le T.bG _ _)) (hbd _)).trans (by simp)
        · exact zero_le) (by
      filter_upwards [hsp, hsel, hcF] with p h1 h2 h3 hp
      have hs := (h2 hp).1
      have hz := right_tendsto (X p).lengths (tendsto_dyadic (τ (X p))) fun N => (lt_dyadic N _).le
      have hψ' := ENNReal.tendsto_coe.2 ((ψ.continuous.tendsto _).comp hz)
      have h4 := ENNReal.Tendsto.mul (ENNReal.Tendsto.mul_const (b := pay G pick (X p)) (h3 hs) (Or.inr (top1 (pay_le T.bG _ _))))
        (Or.inr ENNReal.coe_ne_top) hψ' (Or.inr (ENNReal.mul_ne_top (top1 (post_le T.bF _ _)) (top1 (pay_le T.bG _ _))))
      refine h4.congr' ?_
      filter_upwards [hz.eventually (isOpen_positive.mem_nhds (h1 _ hs))] with N hN
      show _ = lhsN _ _ _ _ _ _
      unfold lhsN; exact (ite_eq_left (show (X p).lengths.val (dyadicAbove N (τ (X p))) ∈ positiveSplits from hN)).symm)
  have l2 := one_limit (μ := μ) hB (nndist ψ 0) (fun N => (m2 N).comp_aemeasurable hX) (b := fun p => jInt 2 F ((X p).lengths.val (τ (X p))) * ker 2 G pick (X p) *
      ψ ((X p).lengths.val (τ (X p)))) (fun N p => by
        show rhsN _ _ _ _ _ _ _ ≤ _
        unfold rhsN; split_ifs with hN
        · exact (mul_le_mul' (mul_le_mul' (jInt_le T.bF _) (ker_le T.bG _ _)) (hbd _)).trans (by simp)
        · exact zero_le) (by
      filter_upwards [hsp, hsel] with p h1 h2 hp
      have hs := (h2 hp).1
      have hz := right_tendsto (X p).lengths (tendsto_dyadic (τ (X p))) fun N => (lt_dyadic N _).le
      have hψ' := ENNReal.tendsto_coe.2 ((ψ.continuous.tendsto _).comp hz)
      have h3 := (hcJ.continuousAt (isOpen_positive.mem_nhds (h1 _ hs))).tendsto.comp hz
      have h4 := ENNReal.Tendsto.mul (ENNReal.Tendsto.mul_const (b := ker 2 G pick (X p)) h3 (Or.inr (top1 (ker_le T.bG _ _))))
        (Or.inr ENNReal.coe_ne_top) hψ' (Or.inr (ENNReal.mul_ne_top (top1 (jInt_le T.bF _)) (top1 (ker_le T.bG _ _))))
      refine h4.congr' ?_
      filter_upwards [hz.eventually (isOpen_positive.mem_nhds (h1 _ hs))] with N hN
      show _ = rhsN _ _ _ _ _ _ _
      unfold rhsN; exact (ite_eq_left (show (X p).lengths.val (dyadicAbove N (τ (X p))) ∈ positiveSplits from hN)).symm)
  exact tendsto_nhds_unique l1 ((tendsto_congr key).2 l2)

/-! ### The facts of one sample -/

/-- What is used of a sample. -/
structure Good (p : MarkedD × Geometry) : Prop where
  marks : Marks p.1
  fin : Fine2 p.2
  fine : P158.Fine p.1.1.1
  pos : ∀ t, Survives (pinchRun 2 p.1 p.2) t → (pinchRun 2 p.1 p.2).lengths.val t ∈ positiveSplits
  dead : ∀ t, ¬ Survives (pinchRun 2 p.1 p.2) t → (pinchRun 2 p.1 p.2).lengths.val t = 0

variable {p : MarkedD × Geometry}

theorem Good.rd_eq (_ : Good p) {t : ℝ≥0} (hs : Survives (pinchRun 2 p.1 p.2) t) :
    rd 2 (pinchRun 2 p.1 p.2) t = pairJ hWin (cn 2 (state 2 p.1 p.2 (completeAt 2 p.1 p.2 t))) := by
  unfold rd
  have e : (pinchRun 2 p.1 p.2).remaining t = some (stateAt 2 p.1 p.2 (completeAt 2 p.1 p.2 t)) := ite_eq_left hs
  rw [e]; rfl

theorem Good.test (H : Good p) {t : ℝ≥0} (hs : Survives (pinchRun 2 p.1 p.2) t) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) :
    postValue (pinchRun 2 p.1 p.2) t (ctest 2 Φ) = Φ (rd 2 (pinchRun 2 p.1 p.2) t) := by
  rw [H.rd_eq hs]; exact post_ctest H.marks H.fin H.fine hs Φ

theorem Good.rd_tendsto (H : Good p) {t : ℝ≥0} (hs : Survives (pinchRun 2 p.1 p.2) t) :
    Tendsto (fun N => rd 2 (pinchRun 2 p.1 p.2) (dyadicAbove N t)) atTop (𝓝 (rd 2 (pinchRun 2 p.1 p.2) t)) := by
  rw [H.rd_eq hs]
  refine (right_cn H.marks H.fin H.fine hs (tendsto_dyadic t) fun N => (lt_dyadic N t).le).congr' ?_
  have h1 : Tendsto (fun N => ((dyadicAbove N t : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 (t : ℝ≥0∞)) := ENNReal.tendsto_coe.2 (tendsto_dyadic t)
  filter_upwards [h1.eventually (gt_mem_nhds hs)] with N hN
  exact (H.rd_eq hN).symm

/-- The remaining disk, by its canonical field and its split. -/
theorem Good.represent (H : Good p) {B : Set HField} (hBF : ∀ k ∈ B, P470.Fine k) {t : ℝ≥0} (hs : Survives (pinchRun 2 p.1 p.2) t)
    (hl : (pinchRun 2 p.1 p.2).lengths.val t = splitAt 2 p.1 p.2 (completeAt 2 p.1 p.2 t))
    (hW : pairJInv hWin (rd 2 (pinchRun 2 p.1 p.2) t) ∈ B) {F : MarkedD → ℝ≥0∞} (hF : MarkInvariant 2 F) :
    postValue (pinchRun 2 p.1 p.2) t F =
      F (model 2 (pairJInv hWin (rd 2 (pinchRun 2 p.1 p.2) t), (pinchRun 2 p.1 p.2).lengths.val t)) := by
  set s := completeAt 2 p.1 p.2 t with hsdef
  obtain ⟨m1, -, -, m4, m5⟩ := P229.state_marks H.marks H.fin.gen s
  have hd : (state 2 p.1 p.2 s).1.1 = S04.diskState 2 (chg 2 quantumStrip (componentChart (targetComponent p.1 p.2 s) ∘ S04.compactify) (S05.unitField 2 p.1.1.1)) := rfl
  have ec : cn 2 (state 2 p.1 p.2 s) = P104.canonD 2 (state 2 p.1 p.2 s) := by unfold cn P104.canonD; rw [P104.mk1_eq m1]
  rw [H.rd_eq hs, LQGMetric.pairJInv_pairJ] at hW ⊢
  rw [ec] at hW ⊢
  obtain ⟨g, k1, -⟩ := P104.canon_moved hd m1
  have hfine := (P470.fine_moved g _).1 (hBF _ (k1 ▸ hW))
  rw [post_some hs]
  refine (P470.rep hd hfine m4 m1 m5 ?_ ?_).2 F hF
  · rw [hl]; rfl
  · rw [hl]
    show _ = (splitAt 2 p.1 p.2 s).1 + (splitAt 2 p.1 p.2 s).2
    unfold splitAt
    exact (add_sub_cancel _ _).symm

variable {ν : Measure (MarkedD × Geometry)} [IsFiniteMeasure ν]

/-- **Every stopping time of the lengths at which the stored path has the raw split, every invariant test.** -/
theorem stopping_core (hX : AEMeasurable (fun p : MarkedD × Geometry => pinchRun 2 p.1 p.2) ν) (hS : ∀ᵐ p ∂ν, Good p)
    (hfac : ∀ (t : ℝ≥0) (n : ℕ) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (G : Fin n → S05.D → ℝ≥0∞), Tests 2 (ctest 2 Φ) G →
      DetFac (ν.map fun p => pinchRun 2 p.1 p.2) t (ctest 2 Φ) G) {τ : E → ℝ≥0} (hτ : IsLengthStop τ)
    (hraw : ∀ᵐ p ∂ν, Survives (pinchRun 2 p.1 p.2) (τ (pinchRun 2 p.1 p.2)) → (pinchRun 2 p.1 p.2).lengths.val (τ (pinchRun 2 p.1 p.2)) =
      splitAt 2 p.1 p.2 (completeAt 2 p.1 p.2 (τ (pinchRun 2 p.1 p.2)))) :
    MarkedFactorizationOn 2 ν (fun p => pinchRun 2 p.1 p.2) τ (lengthStopPast τ) := by
  intro n pick hp hinj F hF hFi hF1 G hG hGi hG1 A0 hA0 hsel
  obtain ⟨B, hBm, hBF, hBi, hB⟩ := P470.exists_fine
  set X : MarkedD × Geometry → E := fun p => pinchRun 2 p.1 p.2 with hXdef
  have hsel' : ∀ᵐ p ∂ν, X p ∈ A0 → Selected (X p) (τ (X p)) (pick (X p)) := hsel
  have hle := stopPast_le hτ
  have hτm : Measurable τ := (P475.pst_stop hτ).meas
  have hpm : Measurable pick := hp.mono hle le_rfl
  have hA0m : MeasurableSet A0 := hle _ hA0
  have ST : Stopd (ν.map X) τ A0 pick :=
    ⟨hτ, hA0, hp, hinj, P104.selected_ae hX hτm.aemeasurable hpm.aemeasurable hA0m.nullMeasurableSet hsel'⟩
  have hBn : NullMeasurableSet (X ⁻¹' A0) ν := hX.nullMeasurableSet_preimage hA0m
  have hae : ∀ᵐ p ∂ν.restrict (X ⁻¹' A0), Good p ∧ Survives (X p) (τ (X p)) := by
    refine (ae_restrict_iff'₀ hBn).2 ?_
    filter_upwards [hS, hsel'] with p a b hpA
    exact ⟨a, (b hpA).1⟩
  have hR : AEMeasurable (fun p => rd 2 (X p) (τ (X p))) (ν.restrict (X ⁻¹' A0)) := by
    refine aemeasurable_of_tendsto_metrizable_ae' (f := fun N p => rd 2 (X p) (dyadicAbove N (τ (X p)))) (fun N => ?_)
      (hae.mono fun p hp => hp.1.rd_tendsto hp.2)
    have := slice_glue (P := ν.map X) hτ N (f := fun e => rd 2 e (dyadicAbove N (τ e))) (g := fun k e => rd 2 e (tk N k))
      (fun k => (P104.measurable_rd 2 _).aemeasurable) fun k e he => by rw [show dyadicAbove N (τ e) = tk N k from he]
    exact (this.comp_aemeasurable hX).restrict
  have hZ : AEMeasurable (fun p => (X p).lengths.val (τ (X p))) ν :=
    (P104.measurable_eval P114.measurable_lengths hτm).comp_aemeasurable hX
  have hpos : ∀ N k, ∀ᵐ e ∂ν.map X, e.lengths.val (tk N k) ∈ positiveSplits → Survives e (tk N k) := fun N k => by
    have hm : MeasurableSet {e : E | e.lengths.val (tk N k) ∈ positiveSplits → Survives e (tk N k)} := by
      have : {e : E | e.lengths.val (tk N k) ∈ positiveSplits → Survives e (tk N k)} =
          {e : E | e.lengths.val (tk N k) ∈ positiveSplits}ᶜ ∪ {e : E | Survives e (tk N k)} := by ext e; simp [imp_iff_not_or]
      rw [this]; exact (P104.posSet _).compl.union (P114.measurableSet_survives _)
    refine (ae_map_iff hX hm).2 (hS.mono fun p H hp => ?_)
    by_contra hns
    rw [H.dead _ hns] at hp; exact lt_irrefl (0 : ℝ) hp.1
  obtain ⟨a1, a2⟩ := P470.all_tests (ν := ν.restrict (X ⁻¹' A0)) hBm hBF hBi hB hR hZ.restrict (hae.mono fun p hp => hp.1.pos _ hp.2)
    ((pay_ae hG hpm.aemeasurable).comp_aemeasurable hX).restrict ((measurable_ker hG hpm).comp_aemeasurable hX).restrict (fun p => pay_le hG1 pick (X p)) (fun Φ ψ hΦ => by
      have T : Tests 2 (ctest 2 Φ) G := ⟨P104.measurable_ctest 2 Φ, P104.testF_inv 2 _, fun d => by
        unfold ctest P104.testF; split_ifs
        · exact ENNReal.coe_le_one_iff.2 (hΦ _)
        · exact zero_le, hG, hGi, hG1⟩
      have := stop_test hX ST T (fun N k => hfac _ n Φ G T) hpos (hS.mono fun p H => H.pos) hsel' (hS.mono fun p H hs => by
          rw [H.test hs]
          have h1 := (ENNReal.continuous_coe.tendsto _).comp ((Φ.continuous.tendsto _).comp (H.rd_tendsto hs))
          refine h1.congr' ?_
          have h2 : Tendsto (fun N => ((dyadicAbove N (τ (X p)) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 ((τ (X p) : ℝ≥0) : ℝ≥0∞)) := ENNReal.tendsto_coe.2 (tendsto_dyadic _)
          filter_upwards [h2.eventually (gt_mem_nhds hs)] with N hN
          exact (H.test hN Φ).symm) (P470.jInt_cont Φ) ψ
      refine Eq.trans ?_ this
      exact lintegral_congr_ae (hae.mono fun p hp => by simp only [Function.comp_apply]; rw [hp.1.test hp.2]))
    hF hFi
  have e1 : ∫⁻ p in X ⁻¹' A0, postValue (X p) (τ (X p)) F * ∏ i, jumpPayload (X p) (pick (X p) i) (G i) ∂ν =
      ∫⁻ p in X ⁻¹' A0, F (model 2 (pairJInv hWin (rd 2 (X p) (τ (X p))), (X p).lengths.val (τ (X p)))) * (pay G pick ∘ X) p ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [a1, hae, ae_restrict_of_ae hraw] with p b1 b2 b3
    by_cases h0 : (pay G pick ∘ X) p = 0
    · have h0' : ∏ i, jumpPayload (X p) (pick (X p) i) (G i) = 0 := h0
      simp only [h0, h0', mul_zero]
    · rw [b2.1.represent hBF b2.2 (b3 b2.2) (b1 h0) hFi]; rfl
  exact e1.trans a2

end CriticalFK.P757
