import CriticalFK.P104Slice
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! P104: from the dyadic times to the stopping time, for tests which are continuous along the exploration. -/
noncomputable section
open Set Filter Topology MeasureTheory BoundedContinuousFunction
open scoped NNReal ENNReal
namespace CriticalFK.P104
open S05

theorem setLIntegral_map_ae {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω} {X : Ω → Y} (hX : AEMeasurable X μ) {A : Set Y}
    (hA : NullMeasurableSet A (μ.map X)) {f : Y → ℝ≥0∞} (hf : AEMeasurable f (μ.map X)) :
    NullMeasurableSet (X ⁻¹' A) μ ∧ ∫⁻ e in A, f e ∂μ.map X = ∫⁻ p in X ⁻¹' A, f (X p) ∂μ := by
  obtain ⟨A', -, h1, h2⟩ := hA.exists_measurable_superset_ae_eq
  have h3 : X ⁻¹' A' =ᵐ[μ] X ⁻¹' A := Filter.eventuallyEqSet_iff.2 (ae_of_ae_map hX (Filter.eventuallyEqSet_iff.1 h2))
  have h4 : NullMeasurableSet (X ⁻¹' A) μ := (hX.nullMeasurableSet_preimage h1).congr h3
  refine ⟨h4, ?_⟩
  rw [← lintegral_indicator₀ hA, lintegral_map' (hf.indicator₀ hA) hX, ← lintegral_indicator₀ h4]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → E} {γ : ℝ} {n : ℕ}
  {τ : E → ℝ≥0} {A : Set E} {pick : E → Fin n → ℝ≥0 × Bool} {F : MarkedD → ℝ≥0∞} {G : Fin n → S05.D → ℝ≥0∞}

theorem isOpen_positive : IsOpen positiveSplits :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

theorem post_le (h : ∀ d, F d ≤ 1) (e : E) (t : ℝ≥0) : postValue e t F ≤ 1 := by
  unfold postValue; split
  · exact zero_le
  · exact h _

theorem jInt_le (hγ : S04.Subcritical γ) (h : ∀ d, F d ≤ 1) (hJ : ∀ z ∈ positiveSplits, J γ z univ ≤ 1) {z : Split} (hz : z ∈ positiveSplits) :
    jInt γ F z ≤ 1 := by
  refine (lintegral_mono h).trans ?_
  rw [lintegral_one]; exact hJ z hz

/-- One integrand: the limit, the bound and the measurability. -/
theorem one_limit {a : ℕ → Ω → ℝ≥0∞} {b : Ω → ℝ≥0∞} {B : Set Ω} (hB : NullMeasurableSet B μ) (C : ℝ≥0) (ha : ∀ N, AEMeasurable (a N) μ)
    (hC : ∀ N p, a N p ≤ C) (h : ∀ᵐ p ∂μ, p ∈ B → Tendsto (fun N => a N p) atTop (𝓝 (b p))) :
    Tendsto (fun N => ∫⁻ p in B, a N p ∂μ) atTop (𝓝 (∫⁻ p in B, b p ∂μ)) := by
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => (C : ℝ≥0∞)) (fun N => (ha N).restrict) (fun N => .of_forall (hC N)) ?_
    ((ae_restrict_iff'₀ hB).2 h)
  rw [lintegral_const]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)

/-- **The factorization at the stopping time** for tests with a continuity property. -/
theorem stop_test (hγ : S04.Subcritical γ) (hX : AEMeasurable X μ) (H : Stopped (μ.map X) τ A pick) (T : Tests γ F G)
    (hfac : ∀ N k, MarkedFactorization γ (μ.map X) (fun _ => tk N k) (lengthPast (tk N k)))
    (hpos : ∀ N k, ∀ᵐ e ∂μ.map X, e.lengths.val (tk N k) ∈ positiveSplits → Survives e (tk N k))
    (hsp : ∀ᵐ p ∂μ, ∀ t, Survives (X p) t → (X p).lengths.val t ∈ positiveSplits) (hsel : ∀ᵐ p ∂μ, X p ∈ A → Selected (X p) (τ (X p)) (pick (X p)))
    (hcF : ∀ᵐ p ∂μ, Survives (X p) (τ (X p)) →
      Tendsto (fun N => postValue (X p) (dyadicAbove N (τ (X p))) F) atTop (𝓝 (postValue (X p) (τ (X p)) F)))
    (hJ : ∀ z ∈ positiveSplits, J γ z univ ≤ 1) (hcJ : ContinuousOn (jInt γ F) positiveSplits) (ψ : Split →ᵇ ℝ≥0) :
    (∫⁻ p in X ⁻¹' A, postValue (X p) (τ (X p)) F * pay G pick (X p) * ψ ((X p).lengths.val (τ (X p))) ∂μ) =
      ∫⁻ p in X ⁻¹' A, jInt γ F ((X p).lengths.val (τ (X p))) * ker γ G pick (X p) * ψ ((X p).lengths.val (τ (X p))) ∂μ := by
  have hψ : Measurable fun z : Split => (ψ z : ℝ≥0∞) := ψ.continuous.measurable.coe_nnreal_ennreal
  have hA := past_null H.stop H.event
  have hv := past_ae H.stop H.mpick
  have m1 := fun N => lhsN_ae H.stop N T.mF (pay_ae T.mG hv) hψ
  have m2 := fun N => rhsN_ae (γ := γ) hγ H.stop N T.mF (ker_ae hγ T.mG hv) hψ
  have hB := (setLIntegral_map_ae hX hA (m1 0)).1
  have key : ∀ N, (∫⁻ p in X ⁻¹' A, lhsN F (pay G pick) (fun z => ψ z) τ N (X p) ∂μ) = ∫⁻ p in X ⁻¹' A, rhsN γ F (ker γ G pick) (fun z => ψ z) τ N (X p) ∂μ :=
    fun N => by
      rw [← (setLIntegral_map_ae hX hA (m1 N)).2, ← (setLIntegral_map_ae hX hA (m2 N)).2]
      exact dyadic_test hγ H T N (hfac N) (hpos N) hψ
  have hbd := fun z => ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound ψ z)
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
      have h4 := ENNReal.Tendsto.mul (ENNReal.Tendsto.mul_const (b := pay G pick (X p)) (h3 hs) (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (pay_le T.bG _ _))))
        (Or.inr ENNReal.coe_ne_top) hψ' (Or.inr (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (post_le T.bF _ _))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (pay_le T.bG _ _))))
      refine h4.congr' ?_
      filter_upwards [hz.eventually (isOpen_positive.mem_nhds (h1 _ hs))] with N hN
      show _ = lhsN _ _ _ _ _ _
      unfold lhsN; exact (ite_eq_left (show (X p).lengths.val (dyadicAbove N (τ (X p))) ∈ positiveSplits from hN)).symm)
  have l2 := one_limit (μ := μ) hB (nndist ψ 0) (fun N => (m2 N).comp_aemeasurable hX) (b := fun p => jInt γ F ((X p).lengths.val (τ (X p))) * ker γ G pick (X p) *
      ψ ((X p).lengths.val (τ (X p)))) (fun N p => by
        show rhsN _ _ _ _ _ _ _ ≤ _
        unfold rhsN; split_ifs with hN
        · exact (mul_le_mul' (mul_le_mul' (jInt_le hγ T.bF hJ hN) (ker_le hγ T.bG _ _)) (hbd _)).trans (by simp)
        · exact zero_le) (by
      filter_upwards [hsp, hsel] with p h1 h2 hp
      have hs := (h2 hp).1
      have hz := right_tendsto (X p).lengths (tendsto_dyadic (τ (X p))) fun N => (lt_dyadic N _).le
      have hψ' := ENNReal.tendsto_coe.2 ((ψ.continuous.tendsto _).comp hz)
      have h3 := (hcJ.continuousAt (isOpen_positive.mem_nhds (h1 _ hs))).tendsto.comp hz
      have h4 := ENNReal.Tendsto.mul (ENNReal.Tendsto.mul_const (b := ker γ G pick (X p)) h3 (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (ker_le hγ T.bG _ _))))
        (Or.inr ENNReal.coe_ne_top) hψ' (Or.inr (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (jInt_le hγ T.bF hJ (h1 _ hs)))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (ker_le hγ T.bG _ _))))
      refine h4.congr' ?_
      filter_upwards [hz.eventually (isOpen_positive.mem_nhds (h1 _ hs))] with N hN
      show _ = rhsN _ _ _ _ _ _ _
      unfold rhsN; exact (ite_eq_left (show (X p).lengths.val (dyadicAbove N (τ (X p))) ∈ positiveSplits from hN)).symm)
  exact tendsto_nhds_unique l1 ((tendsto_congr key).2 l2)

end CriticalFK.P104
