import CriticalFK.S04Statements4
import CriticalFK.P44TailSeries
import MoT.S04C1G
import MoT.S04L5A

/-! P98: moments of a measure weighted by the radial path, split into unit bands. The bound is
uniform in the drift and in the exponent, and the bands far away contribute little. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S04C1
open scoped ENNReal NNReal
namespace CriticalFK.P98

theorem supE_mono {c lam lam' : ℝ} (h : lam ≤ lam') (n : ℕ) (b : Fin 3 → MoT.HalfPath) :
    supE c lam' n b ≤ supE c lam n b := by
  refine iSup₂_mono fun t _ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_right h (condPos_nonneg 2 c b t)
  linarith

/-- The decay of the suprema over unit bands, uniform in the drift and in the exponent. -/
theorem supE_uniform {q lam₀ : ℝ} (hq : 0 < q) (hl : 0 < lam₀) (D : ℝ) :
    ∃ g : ℕ → ℝ≥0∞, (∑' n, g n) ≠ ⊤ ∧ ∀ c ∈ Icc 0 D, ∀ lam, lam₀ ≤ lam → ∀ (e : Bool) (n : ℕ),
      ∫⁻ b, supE c lam n (half e b) ^ q ∂twoSided ≤ g n := by
  obtain ⟨C, hC⟩ := S04L5A.decay_uniform (v := 2) two_pos (mul_pos hq hl) D
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hs : Summable fun n : ℕ => max C 0 * (1 + (n : ℝ)) ^ (-(3 / 2) : ℝ) := by
    refine Summable.mul_left _ ?_
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num : (-(3 / 2) : ℝ) < -1))
    refine h.congr fun n => ?_
    push_cast; rw [add_comm]
  refine ⟨fun n => ENNReal.ofReal (max C 0 * (1 + (n : ℝ)) ^ (-(3 / 2) : ℝ)), ?_, fun c hc lam hlam e n => ?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  · calc _ ≤ ∫⁻ b, supE c (q * lam₀) n (half e b) ∂twoSided := by
          refine lintegral_mono fun b => ?_
          rw [supE_rpow c lam n _ hq]
          have h : q * lam₀ ≤ q * lam := mul_le_mul_of_nonneg_left hlam hq.le
          exact supE_mono h n (half e b)
      _ = ∫⁻ b, supE c (q * lam₀) n b ∂(Measure.pi fun _ : Fin 3 => wiener) :=
          (half_law e).lintegral_comp (measurable_supE _ _ _)
      _ ≤ _ := (hC c hc n).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))

/-- The first `K` pairs of terms may be dropped when they vanish. -/
theorem drop_first (a m m' : ℕ → Bool → ℝ≥0∞) (K : ℕ) (h : ∀ n e, m' n e ≤ m n e) (h0 : ∀ n < K, ∀ e, m' n e = 0) :
    ∑' n : ℕ, ∑ e : Bool, a n e * m' n e ≤ ∑' n : ℕ, ∑ e : Bool, a (n + K) e * m (n + K) e := by
  have hsplit := Summable.sum_add_tsum_nat_add' (f := fun n : ℕ => ∑ e : Bool, a n e * m' n e) (k := K) ENNReal.summable
  rw [← hsplit]
  have hz : ∑ n ∈ Finset.range K, ∑ e : Bool, a n e * m' n e = 0 :=
    Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun e _ => by rw [h0 n (Finset.mem_range.1 hn) e, mul_zero]
  rw [hz, zero_add]
  exact ENNReal.tsum_le_tsum fun n => Finset.sum_le_sum fun e _ => mul_le_mul' le_rfl (h _ _)

/-- A small moment of a double series is at most the series of the moments. -/
theorem series_moment {X : Type} [MeasurableSpace X] {P : Measure X} {f : ℕ → Bool → X → ℝ≥0∞} {q : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (hf : ∀ n e, AEMeasurable (f n e) P) {b : ℕ → ℝ≥0∞} (hb : ∀ n e, ∫⁻ x, f n e x ^ q ∂P ≤ b n) :
    ∫⁻ x, (∑' n : ℕ, ∑ e : Bool, f n e x) ^ q ∂P ≤ ∑' n, 2 * b n := by
  have m2 : ∀ n e, AEMeasurable (fun x => f n e x ^ q) P := fun n e => (hf n e).pow_const _
  calc _ ≤ ∫⁻ x, ∑' n : ℕ, (f n true x ^ q + f n false x ^ q) ∂P := by
        refine lintegral_mono fun x => (P44.rpow_tsum_le _ hq hq1).trans (ENNReal.tsum_le_tsum fun n => ?_)
        rw [Fintype.sum_bool]
        exact ENNReal.rpow_add_le_add_rpow _ _ hq.le hq1
    _ = ∑' n : ℕ, (∫⁻ x, f n true x ^ q ∂P + ∫⁻ x, f n false x ^ q ∂P) := by
        rw [lintegral_tsum (f := fun n x => f n true x ^ q + f n false x ^ q) fun n => (m2 n true).add (m2 n false)]
        exact tsum_congr fun n => lintegral_add_left' (m2 n true) _
    _ ≤ _ := ENNReal.tsum_le_tsum fun n => (add_le_add (hb n _) (hb n _)).trans (two_mul _).symm.le

theorem measurableSet_bd (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] (x : ℝ) :
    MeasurableSet (bd E x) := (isClosed_Icc.preimage continuous_norm).measurableSet

/-- The weighted mass of a set by bands. -/
theorem set_wt_le {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] (c lam : ℝ) (b : TwoSided)
    {ν : Measure E} (h0 : ν {0} = 0) (K : ℕ) {A : Set E}
    (hK : ∀ n < K, ∀ e, bd E (unitBand e n) ∩ A = ∅) :
    ∫⁻ x in A, wt c lam b x ∂ν ≤
      ∑' n : ℕ, ∑ e : Bool, supE c lam (n + K) (half e b) * ν (bd E (unitBand e (n + K))) := by
  have hr : ν.restrict A {0} = 0 := le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) bot_le
  refine (int_wt_le c lam b hr).trans (drop_first (fun n e => supE c lam n (half e b))
    (fun n e => ν (bd E (unitBand e n))) (fun n e => ν.restrict A (bd E (unitBand e n))) K
    (fun n e => Measure.restrict_apply_le _ _) fun n hn e => ?_)
  show ν.restrict A _ = 0
  rw [Measure.restrict_apply (measurableSet_bd E _), hK n hn e, measure_empty]

/-- Moments by bands on a set which does not meet the first `K` pairs of bands. -/
theorem band_tail {q lam₀ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hl : 0 < lam₀) (D : ℝ) :
    ∃ g : ℕ → ℝ≥0∞, (∑' n, g n) ≠ ⊤ ∧ ∀ (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
      (S : Type) [MeasurableSpace S] (μ : Measure S) [SFinite μ] (ν : S → Measure E) (C : ℝ≥0∞),
      (∀ᵐ Y ∂μ, ν Y {0} = 0) → (∀ x, AEMeasurable (fun Y => ν Y (bd E x)) μ) →
      (∀ x, ∫⁻ Y, ν Y (bd E x) ^ q ∂μ ≤ C) →
      ∀ c ∈ Icc 0 D, ∀ lam, lam₀ ≤ lam → ∀ (K : ℕ) (A : Set E),
      (∀ n < K, ∀ e, bd E (unitBand e n) ∩ A = ∅) →
      ∫⁻ p, (∫⁻ x in A, wt c lam p.1 x ∂ν p.2) ^ q ∂twoSided.prod μ ≤ 2 * C * ∑' n, g (n + K) := by
  obtain ⟨g, hg, hs⟩ := supE_uniform hq hl D
  refine ⟨g, hg, fun E _ _ _ S _ μ _ ν C h0 hm hC c hc lam hlam K A hK => ?_⟩
  have m1 : ∀ (n : ℕ) (e : Bool), Measurable fun b : TwoSided => supE c lam n (half e b) :=
    fun n e => (measurable_supE c lam n).comp (half_law e).measurable
  have hz : ∀ᵐ p ∂twoSided.prod μ, ν p.2 {0} = 0 := Measure.quasiMeasurePreserving_snd.ae h0
  have h1 := series_moment (P := twoSided.prod μ) (b := fun n => g (n + K) * C)
    (f := fun n e p => supE c lam (n + K) (half e p.1) * ν p.2 (bd E (unitBand e (n + K)))) hq hq1
    (fun n e => ((m1 _ e).comp measurable_fst).aemeasurable.mul (hm _).comp_snd) fun n e => by
      rw [term_eq (g := fun Y => ν Y (bd E (unitBand e (n + K)))) (m1 (n + K) e) (hm _) hq]
      exact mul_le_mul' (hs c hc lam hlam e _) (hC _)
  refine (lintegral_mono_ae (hz.mono fun p hp => ENNReal.rpow_le_rpow (set_wt_le c lam p.1 hp K hK) hq.le)).trans
    (h1.trans (le_of_eq ?_))
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => by ring

/-- The tails of the series go to zero. -/
theorem tail_small {g : ℕ → ℝ≥0∞} (hg : (∑' n, g n) ≠ ⊤) {C : ℝ≥0∞} (hC : C < ⊤) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K : ℕ, 2 * C * ∑' n, g (n + K) ≤ η := by
  have h := ENNReal.Tendsto.const_mul (a := 2 * C) (ENNReal.tendsto_sum_nat_add g hg)
    (Or.inr (ENNReal.mul_lt_top (by norm_num) hC).ne)
  rw [mul_zero] at h
  exact (h.eventually (ge_mem_nhds hη)).exists

/-- Markov for a small power. -/
theorem markov_rpow {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P)
    {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    P {ω | ENNReal.ofReal ε < X ω} ≤ (∫⁻ ω, X ω ^ q ∂P) / ENNReal.ofReal ε ^ q := by
  have h0 : ENNReal.ofReal ε ^ q ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top).ne'
  have h1 : ENNReal.ofReal ε ^ q ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top).ne
  refine le_trans (measure_mono fun ω hω => ?_) (meas_ge_le_lintegral_div (hX.pow_const q) h0 h1)
  exact ENNReal.rpow_le_rpow (le_of_lt hω) hq.le

end CriticalFK.P98
