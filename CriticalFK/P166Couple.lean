import CriticalFK.P166Run

/-! **Coupling theorem** for countably many fresh experiments with past dependent data. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P166
open S08

variable {W V B Z : Type} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace B]
  [MeasurableSpace Z]

/-- The data of each step before `D` converge along every matched subsequence. -/
def StepsConverge (S : Sys W V B Z) (eV : V) (D : ℕ∞) (P : ℕ → ℝ)
    (b : ℕ → ℕ → (ℕ → W) → B) (z : ℕ → (ℕ → V) → Z) : Prop :=
  ∀ i : ℕ, (i : ℕ∞) < D → ∀ᵐ v ∂sequentialLaw eV (fun i v => S.κ' (z i v)) i,
    ∀ ι : ℕ → ℕ, StrictMono ι → ∀ w : ℕ → ℕ → W,
      (∀ j < i, S.Marked (P ∘ ι) (fun n => b (ι n) j (w n)) (fun n => w n j) (v j)) →
      S.Conv (P ∘ ι) (fun n => b (ι n) i (w n)) (z i v)

namespace Run
variable {S : Sys W V B Z} {eW : W} {eV : V} {P : ℕ → ℝ} {b : ℕ → ℕ → (ℕ → W) → B}
  {z : ℕ → (ℕ → V) → Z} (R : Run S eW eV P b z) [Countable B] [DiscreteMeasurableSpace B]

/-- All mean scores vanish. -/
theorem mean_tendsto (hA : S.Approx) {D : ℕ∞} (H : StepsConverge S eV D P b z) :
    ∀ i : ℕ, (i : ℕ∞) < D → Tendsto (fun n => ∫⁻ y, R.s n i y ∂(R.μ)) atTop (𝓝 0) := by
  have hprob := R.prob
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨m0, -, hm0⟩ := strictMono_subseq_of_tendsto_atTop hns
    -- earlier scores vanish almost surely along a subsequence
    have hsum : Tendsto (fun n => ∫⁻ y, ∑ j ∈ Finset.range i, R.s (ns (m0 n)) j y ∂(R.μ)) atTop
        (𝓝 0) := by
      have e : ∀ n, ∫⁻ y, ∑ j ∈ Finset.range i, R.s (ns (m0 n)) j y ∂(R.μ) =
          ∑ j ∈ Finset.range i, ∫⁻ y, R.s (ns (m0 n)) j y ∂(R.μ) := fun n =>
        lintegral_finsetSum _ fun j _ => R.measurable_s _ j
      simp only [e]
      have := tendsto_finsetSum (Finset.range i) fun j hj =>
        (ih j (Finset.mem_range.1 hj) (lt_trans (by exact_mod_cast Finset.mem_range.1 hj) hi)).comp
          hm0.tendsto_atTop
      simpa using this
    obtain ⟨m1, hm1, hae⟩ := exists_ae_subseq
      (fun n => Finset.measurable_fun_sum _ fun j _ => R.measurable_s (ns (m0 n)) j) hsum
    refine ⟨m0 ∘ m1, ?_⟩
    let ι : ℕ → ℕ := fun n => ns (m0 (m1 n))
    have hι : StrictMono ι := hm0.comp hm1
    -- the data converge almost surely
    have hlaw := R.law_v i
    have hH := H i hi
    rw [← hlaw] at hH
    have hH' := ae_of_ae_map ((measurable_trunc eV i).comp R.measurable_v).aemeasurable hH
    choose D' hD1 hD2 hD3 hD4 using fun n => R.mean_le n i
    have hconv : ∀ᵐ y ∂(R.μ), Tendsto (fun n => D' (ι n) y) atTop (𝓝 0) := by
      filter_upwards [hae, hH'] with y hy hc
      have hmark : ∀ j < i, S.Marked (P ∘ ι) (fun n => b (ι n) j (R.w (ι n) y))
          (fun n => R.w (ι n) y j) (trunc eV i (R.v y) j) := by
        intro j hj
        rw [trunc_apply eV hj]
        refine S.marked_of_score (m := ι) hι.tendsto_atTop ?_
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy (fun _ => zero_le)
          fun n => ?_
        exact Finset.single_le_sum (f := fun j => R.s (ι n) j y) (fun _ _ => zero_le)
          (Finset.mem_range.2 hj)
      have hcv := hc ι hι (fun n => R.w (ι n) y) hmark
      rw [Function.comp_apply, R.past.pz i (trunc eV i (R.v y)) (R.v y) fun j hj => trunc_apply eV hj _] at hcv
      refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
      have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
      filter_upwards [S.cost hA hcv hε2, (tol_tendsto.comp hι.tendsto_atTop).eventually_le_const
        (pos_iff_ne_zero.2 hε2)] with n h1 h2
      calc D' (ι n) y ≤ R.best (ι n) i y + tol (ι n) := hD3 _ y
        _ ≤ ε / 2 + ε / 2 := add_le_add (h1 (ι n)) h2
        _ = ε := ENNReal.add_halves ε
    have hdom := tendsto_lintegral_of_dominated_convergence (μ := R.μ) (fun _ => (1 : ℝ≥0∞))
      (fun n => hD1 (ι n)) (fun n => .of_forall fun y => hD2 (ι n) y) (by simp) hconv
    rw [lintegral_zero] at hdom
    refine hdom.congr fun n => (hD4 (ι n)).symm
end Run

/-- **Countably many fresh experiments on one sample space.** -/
theorem coupling (S : Sys W V B Z) [StandardBorelSpace W] [Countable B]
    [DiscreteMeasurableSpace B] (hA : S.Approx) (eW : W) (eV : V) {D : ℕ∞} {P : ℕ → ℝ}
    {b : ℕ → ℕ → (ℕ → W) → B} {z : ℕ → (ℕ → V) → Z} (h : Past P b z)
    (H : StepsConverge S eV D P b z) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∃ μ : Measure ((ℕ → ℕ → W) × (ℕ → V)), IsProbabilityMeasure μ ∧
      (∀ n d, μ.map (fun x => trunc eW d (x.1 n)) =
        sequentialLaw eW (fun i w => S.κ (b (ι n) i w)) d) ∧
      (∀ d, μ.map (fun x => trunc eV d x.2) = sequentialLaw eV (fun i v => S.κ' (z i v)) d) ∧
      ∀ᵐ x ∂μ, ∀ i : ℕ, (i : ℕ∞) < D →
        S.Marked (P ∘ ι) (fun n => b (ι n) i (x.1 n)) (fun n => x.1 n i) (x.2 i) := by
  have : Nonempty W := ⟨eW⟩
  obtain ⟨R⟩ := exists_run S eW eV h
  have hprob := R.prob
  let f : ℕ → ℕ → (ℕ → V × Seeds) → ℝ≥0∞ := fun n i y => if (i : ℕ∞) < D then R.s n i y else 0
  have hf : ∀ n i, Measurable (f n i) := fun n i => by
    by_cases hi : (i : ℕ∞) < D
    · simp only [f, hi, ite_true]; exact R.measurable_s n i
    · simp only [f, hi, ite_false]; exact measurable_const
  have hf1 : ∀ n i y, f n i y ≤ 1 := fun n i y => by
    simp only [f]; split_ifs
    · exact S.score_le_one _ _ _ _
    · exact zero_le
  have hf0 : ∀ i, Tendsto (fun n => ∫⁻ y, f n i y ∂(R.μ)) atTop (𝓝 0) := fun i => by
    by_cases hi : (i : ℕ∞) < D
    · simp only [f, hi, ite_true]; exact R.mean_tendsto hA H i hi
    · simp only [f, hi, ite_false, lintegral_zero]; exact tendsto_const_nhds
  let T : ℕ → (ℕ → V × Seeds) → ℝ≥0∞ := fun n y =>
    ∑ i ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹ ^ (i + 1) * f n i y
  have hT : ∀ n, Measurable (T n) := fun n => Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (hf n i)
  have hT0 : Tendsto (fun n => ∫⁻ y, T n y ∂(R.μ)) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨M, hM⟩ : ∃ M : ℕ, (2 : ℝ≥0∞)⁻¹ ^ M < ε / 2 :=
      ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)).eventually_lt_const hε2).exists
    have hs : Tendsto (fun n => ∑ i ∈ Finset.range M, ∫⁻ y, f n i y ∂(R.μ)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range M) fun i _ => hf0 i
    filter_upwards [hs.eventually_le_const hε2] with n hn
    calc ∫⁻ y, T n y ∂(R.μ) ≤ ∫⁻ y, (∑ i ∈ Finset.range M, f n i y + 2⁻¹ ^ M) ∂(R.μ) := by
          refine lintegral_mono fun y => (weighted_le (hf1 n · y) M n).trans ?_
          gcongr
          exact min_le_right _ _
      _ = ∑ i ∈ Finset.range M, ∫⁻ y, f n i y ∂(R.μ) + 2⁻¹ ^ M := by
          rw [lintegral_add_right _ measurable_const, lintegral_finsetSum _ fun i _ => hf n i]
          simp
      _ ≤ ε / 2 + ε / 2 := add_le_add hn hM.le
      _ = ε := ENNReal.add_halves ε
  obtain ⟨ι, hι, hae⟩ := exists_ae_subseq hT hT0
  let X : (ℕ → V × Seeds) → (ℕ → ℕ → W) × (ℕ → V) := fun y => (fun n => R.w (ι n) y, R.v y)
  have hX : Measurable X := (Measurable.of_eval fun n => R.measurable_w (ι n)).prodMk R.measurable_v
  refine ⟨ι, hι, R.μ.map X, inferInstance, fun n d => ?_, fun d => ?_, ?_⟩
  · have hm : Measurable fun x : (ℕ → ℕ → W) × (ℕ → V) => trunc eW d (x.1 n) :=
      (measurable_trunc eW d).comp ((measurable_pi_apply n).comp measurable_fst)
    rw [Measure.map_map hm hX]
    exact R.law_w (ι n) d
  · have hm : Measurable fun x : (ℕ → ℕ → W) × (ℕ → V) => trunc eV d x.2 :=
      (measurable_trunc eV d).comp measurable_snd
    rw [Measure.map_map hm hX]
    exact R.law_v d
  · have hgood : MeasurableSet {x : (ℕ → ℕ → W) × (ℕ → V) | ∀ i : ℕ, (i : ℕ∞) < D →
        ∀ τ, ∀ᶠ n in atTop, S.rel τ (P (ι n)) (b (ι n) i (x.1 n)) (x.1 n i) (S.cell τ (x.2 i))} := by
      simp only [eventually_atTop, setOf_forall, setOf_exists]
      refine .iInter fun i => .iInter fun _ => .iInter fun τ => .iUnion fun N => .iInter fun n =>
        .iInter fun _ => ?_
      have hr : MeasurableSet {q : (B × ℕ) × W | S.rel τ (P (ι n)) q.1.1 q.2 q.1.2} := by
        have : Measurable fun q : (B × ℕ) × W => S.rel τ (P (ι n)) q.1.1 q.2 q.1.2 :=
          measurable_from_prod_countable_right fun q =>
            measurableSet_setOfPred.1 (S.rel_meas τ (P (ι n)) q.1 q.2)
        exact measurableSet_setOfPred.2 this
      have hx : Measurable fun x : (ℕ → ℕ → W) × (ℕ → V) => x.1 n :=
        (measurable_pi_apply n).comp measurable_fst
      exact hr.preimage ((((h.mb (ι n) i).comp hx).prodMk ((S.cell_meas τ).comp
        ((measurable_pi_apply i).comp measurable_snd))).prodMk ((measurable_pi_apply i).comp hx))
    refine (ae_map_iff hX.aemeasurable hgood).2 ?_
    filter_upwards [hae] with y hy i hi
    refine S.marked_of_score (P := P ∘ ι) (b := fun n => b (ι n) i (R.w (ι n) y))
      (w := fun n => R.w (ι n) y i) (v := R.v y i) (m := ι) hι.tendsto_atTop ?_
    have hc : (2 : ℝ≥0∞) ^ (i + 1) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
    have h2 := ENNReal.Tendsto.const_mul hy (Or.inr hc)
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hι.tendsto_atTop.eventually_gt_atTop i] with n hn
    have h3 : (2 : ℝ≥0∞)⁻¹ ^ (i + 1) * f (ι n) i y ≤ T (ι n) y :=
      Finset.single_le_sum (f := fun i => (2 : ℝ≥0∞)⁻¹ ^ (i + 1) * f (ι n) i y)
        (fun _ _ => zero_le) (Finset.mem_range.2 hn)
    calc R.s (ι n) i y = 2 ^ (i + 1) * (2⁻¹ ^ (i + 1) * f (ι n) i y) := by
          simp only [f, hi, ite_true]
          rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul]
      _ ≤ _ := by gcongr

end CriticalFK.P166
