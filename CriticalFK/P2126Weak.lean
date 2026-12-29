import CriticalFK.P2126Close
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! P2126: the law of the free labels of a sample which is close to the limit data is close to its limit. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal symmDiff BoundedContinuousFunction
namespace CriticalFK.P2126
open I01 P564 P1192

variable {c : FiniteChartCode} {s : ChartScales} {g : S12.Address → EntryFrame}

theorem fair_prob : IsProbabilityMeasure fairCoin := by
  have := seed_prob
  have h : Measurable fun u : ℝ => decide (u < 1 / 2) := measurable_to_bool (by
    convert (measurableSet_Iio : MeasurableSet (Iio (1 / 2 : ℝ))) using 1
    ext u; simp)
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance

/-- Weak limits of finitely many independent variables and a coin. -/
theorem pi_limit {S : Type*} [Fintype S] {μ : ℕ → S → Measure ℝ} {ν : S → Measure ℝ} (hν : ∀ e, IsProbabilityMeasure (ν e))
    (hμ : ∀ n e, IsProbabilityMeasure (μ n e)) (h : ∀ e, ∀ φ : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ u, φ u ∂μ n e) atTop (𝓝 (∫ u, φ u ∂ν e)))
    (f : ((S → ℝ) × Bool) →ᵇ ℝ) :
    Tendsto (fun n => ∫ y, f y ∂(Measure.pi (μ n)).prod fairCoin) atTop (𝓝 (∫ y, f y ∂(Measure.pi ν).prod fairCoin)) := by
  have := fair_prob
  let M : ℕ → S → ProbabilityMeasure ℝ := fun n e => ⟨μ n e,hμ n e⟩
  let N : S → ProbabilityMeasure ℝ := fun e => ⟨ν e,hν e⟩
  let q : ProbabilityMeasure Bool := ⟨fairCoin,fair_prob⟩
  have h1 : Tendsto M atTop (𝓝 N) := tendsto_pi_nhds.2 fun e => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 (h e)
  have h2 := (ProbabilityMeasure.continuous_pi.tendsto N).comp h1
  have h3 := (ProbabilityMeasure.continuous_prod.tendsto (ProbabilityMeasure.pi N,q)).comp (h2.prodMk_nhds tendsto_const_nhds)
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h3 f

section
variable {η : ℕ → ℝ} {ε : ℝ} {x : ℕ → PalmSample} {P : ℕ → ℝ} {m : ℕ → MosaicMarks} {a : S12.Address}

/-- At almost every seed the free sets and the labels converge. -/
theorem seeds_converge (hx : ∀ n, Close c s g (η n) ε (x n) (P n) (m n)) (hη : Tendsto η atTop (𝓝 0)) (ha : a ∈ chartCallers c)
    (hb : ∀ n, Born (x n) a) (k : ℕ) : ∀ᵐ u ∂seedLaw, (∀ᶠ n in atTop, (u ∈ freeSeeds c (x n) a k ↔ u ∈ (holes c s g a k)ᶜ)) ∧
      Tendsto (fun n => seedLabel (x n) a u) atTop (𝓝 u) := by
  have hends : ∀ᵐ u ∂seedLaw, ∀ b ∈ chartCallers c, u ≠ (g b).lo ∧ u ≠ (g b).hi := by
    refine (ae_ball_iff (chart_finite c).countable).2 fun b _ => ae_restrict_of_ae ?_
    exact (Measure.ae_ne volume _).and (Measure.ae_ne volume _)
  filter_upwards [hends, ae_restrict_mem measurableSet_Ico] with u hu hu'
  have e : ∀ n, ∃ d, mosaicCaller (x n) a = some d ∧ d.fresh = true := fun n => by
    obtain ⟨d,h1,h2,-⟩ := hb n; exact ⟨d,h1,h2⟩
  constructor
  · have hd : ∀ᶠ n in atTop, ∀ b ∈ chartCallers c, 2 * η n < |u - (g b).lo| ∧ 2 * η n < |u - (g b).hi| := by
      refine (eventually_all_finite (chart_finite c)).2 fun b hb' => ?_
      have h2 : Tendsto (fun n => 2 * η n) atTop (𝓝 0) := by simpa using hη.const_mul 2
      exact (h2.eventually (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 (hu b hb').1)))).and
        (h2.eventually (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 (hu b hb').2))))
    filter_upwards [hd] with n hn
    obtain ⟨d,h1,h2⟩ := e n
    by_contra hno
    have : u ∈ freeSeeds c (x n) a k ∆ (holes c s g a k)ᶜ := by
      rw [mem_symmDiff]; tauto
    obtain ⟨b,h3,h4⟩ := (hx n).seeds ha h1 h2 k hu' this
    rcases h4 with h4 | h4
    · exact absurd h4 (not_le.2 (hn b h3.chart).1)
    · exact absurd h4 (not_le.2 (hn b h3.chart).2)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hη)
    obtain ⟨d,h1,-⟩ := e n
    obtain ⟨h3,h4⟩ := (hx n).long a ha
    rw [rimLength_eq h1] at h3 h4
    rw [Real.dist_eq]
    simp only [seedLabel, h1]
    exact (place_near h1 h3 hu').trans h4.le

/-- Limits of integrals over the free seeds. -/
theorem free_integral (hx : ∀ n, Close c s g (η n) ε (x n) (P n) (m n)) (hη : Tendsto η atTop (𝓝 0)) (ha : a ∈ chartCallers c)
    (hb : ∀ n, Born (x n) a) (k : ℕ) (φ : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ u in freeSeeds c (x n) a k, φ (seedLabel (x n) a u) ∂seedLaw) atTop (𝓝 (∫ u in (holes c s g a k)ᶜ, φ u ∂seedLaw)) := by
  have := seed_prob
  simp only [← integral_indicator (freeSeeds_measurable c _ a k), ← integral_indicator (holes_measurable c s g a k).compl]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖) (fun n => ?_) (integrable_const _) (fun n => .of_forall fun u => ?_) ?_
  · exact ((φ.continuous.measurable.comp (seedLabel_measurable _ a)).indicator (freeSeeds_measurable c _ a k)).aestronglyMeasurable
  · exact (norm_indicator_le_norm_self _ _).trans (φ.norm_coe_le_norm _)
  · filter_upwards [seeds_converge hx hη ha hb k] with u ⟨h1,h2⟩
    by_cases hu : u ∈ (holes c s g a k)ᶜ
    · rw [indicator_of_mem hu]
      refine ((φ.continuous.tendsto u).comp h2).congr' ?_
      filter_upwards [h1] with n hn
      rw [indicator_of_mem (hn.2 hu)]; rfl
    · rw [indicator_of_notMem hu]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1] with n hn
      rw [indicator_of_notMem fun h => hu (hn.1 h)]

theorem free_mass (hx : ∀ n, Close c s g (η n) ε (x n) (P n) (m n)) (hη : Tendsto η atTop (𝓝 0)) (ha : a ∈ chartCallers c)
    (hb : ∀ n, Born (x n) a) (k : ℕ) :
    Tendsto (fun n => seedLaw.real (freeSeeds c (x n) a k)) atTop (𝓝 (seedLaw.real (holes c s g a k)ᶜ)) := by
  simpa using free_integral hx hη ha hb k (BoundedContinuousFunction.const ℝ 1)

theorem cond_mean (A : Set ℝ) (φ : ℝ → ℝ) : ∫ u, φ u ∂seedLaw[|A] = (seedLaw.real A)⁻¹ * ∫ u in A, φ u ∂seedLaw := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]; rfl

/-- One free label. -/
theorem free_label (hx : ∀ n, Close c s g (η n) ε (x n) (P n) (m n)) (hη : Tendsto η atTop (𝓝 0)) (ha : a ∈ chartCallers c)
    (hb : ∀ n, Born (x n) a) (k : ℕ) (h0 : seedLaw (holes c s g a k)ᶜ ≠ 0) (φ : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ u, φ u ∂freeLaw c (x n) a k) atTop (𝓝 (∫ u, φ u ∂seedLaw[|(holes c s g a k)ᶜ])) := by
  have := seed_prob
  have e : ∀ n, ∫ u, φ u ∂freeLaw c (x n) a k = (seedLaw.real (freeSeeds c (x n) a k))⁻¹ *
      ∫ u in freeSeeds c (x n) a k, φ (seedLabel (x n) a u) ∂seedLaw := fun n => by
    rw [freeLaw, integral_map (seedLabel_measurable _ a).aemeasurable φ.continuous.measurable.aestronglyMeasurable]
    exact cond_mean _ _
  simp only [e, cond_mean]
  exact ((free_mass hx hη ha hb k).inv₀ (ENNReal.toReal_ne_zero.2 ⟨h0,measure_ne_top _ _⟩)).mul (free_integral hx hη ha hb k φ)

end

theorem free_prob {x : PalmSample} {a : S12.Address} {k : ℕ} (h : seedLaw (freeSeeds c x a k) ≠ 0) : IsProbabilityMeasure (freeLaw c x a k) := by
  have := seed_prob
  have := cond_isProbabilityMeasure h
  exact (Measure.isProbabilityMeasure_map_iff (seedLabel_measurable x a).aemeasurable).2 inferInstance

/-- A property of all close samples, from sequences. -/
theorem from_sequences {ε : ℝ} (hε : 0 < ε) {A : PalmSample → Prop}
    (h : ∀ (η : ℕ → ℝ) (x : ℕ → PalmSample) (P : ℕ → ℝ) (m : ℕ → MosaicMarks), Tendsto η atTop (𝓝 0) → (∀ n, Close c s g (η n) ε (x n) (P n) (m n)) →
      ∃ n, A (x n)) : ∃ η : ℝ, 0 < η ∧ 2 * η < ε ∧ ∀ x P m, Close c s g η ε x P m → A x := by
  by_contra hno
  push Not at hno
  have h1 : ∀ n : ℕ, ∃ x P m, Close c s g (ε / 4 * (1 / ((n:ℝ) + 1))) ε x P m ∧ ¬ A x := fun n => by
    have h2 : 1 / ((n:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    exact hno _ (by positivity) (by nlinarith)
  choose x P m h2 h3 using h1
  obtain ⟨n,hn⟩ := h _ x P m (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε / 4)) h2
  exact h3 n hn

/-- The mass of the free seeds of close samples. -/
theorem mass_near {ε : ℝ} (hε : 0 < ε) {a : S12.Address} (ha : a ∈ chartCallers c) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ 2 * η < ε ∧ ∀ x P m, Close c s g η ε x P m → Born x a → |seedLaw.real (freeSeeds c x a k) - seedLaw.real (holes c s g a k)ᶜ| < δ := by
  refine from_sequences hε fun η x P m hη hx => ?_
  by_cases hb : ∀ n, Born (x n) a
  · obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.1 (free_mass hx hη ha hb k) δ hδ).exists
    exact ⟨n,fun _ => hn⟩
  · obtain ⟨n,hn⟩ := not_forall.1 hb
    exact ⟨n,fun h => absurd h hn⟩

/-- **The mean over the free labels** of close samples. -/
theorem mean_near {ε : ℝ} (hε : 0 < ε) (S : Finset (S12.Address × ℕ)) (hS : ∀ e ∈ S, e.1 ∈ chartCallers c)
    (h0 : ∀ e ∈ S, seedLaw (holes c s g e.1 e.2)ᶜ ≠ 0) (f : ((S → ℝ) × Bool) →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ 2 * η < ε ∧ ∀ x P m, Close c s g η ε x P m → (∀ e ∈ S, Born x e.1) →
      |freeMean c S f x - ∫ y, f y ∂(Measure.pi fun e : S => seedLaw[|(holes c s g e.1.1 e.1.2)ᶜ]).prod fairCoin| < δ := by
  have := seed_prob
  refine from_sequences hε fun η x P m hη hx => ?_
  by_cases hb : ∀ n, ∀ e ∈ S, Born (x n) e.1
  swap
  · obtain ⟨n,hn⟩ := not_forall.1 hb
    exact ⟨n,fun h => absurd h hn⟩
  have hp : ∀ᶠ n in atTop, ∀ e : S, seedLaw (freeSeeds c (x n) e.1.1 e.1.2) ≠ 0 := eventually_all.2 fun e => by
    have h1 := free_mass hx hη (hS _ e.2) (fun n => hb n _ e.2) e.1.2
    have h2 : seedLaw.real (holes c s g e.1.1 e.1.2)ᶜ ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h0 _ e.2,measure_ne_top _ _⟩
    filter_upwards [h1.eventually_ne h2] with n hn
    exact (ENNReal.toReal_ne_zero.1 hn).1
  obtain ⟨N,hN⟩ := eventually_atTop.1 hp
  have hη' := (tendsto_add_atTop_iff_nat N).2 hη
  have := pi_limit (S := S) (μ := fun n e => freeLaw c (x (n+N)) e.1.1 e.1.2) (ν := fun e => seedLaw[|(holes c s g e.1.1 e.1.2)ᶜ])
    (fun e => cond_isProbabilityMeasure (h0 _ e.2)) (fun n e => free_prob (hN _ (Nat.le_add_left _ _) e))
    (fun e φ => free_label (fun n => hx (n+N)) hη' (hS _ e.2) (fun n => hb _ _ e.2) _ (h0 _ e.2) φ) f
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.1 this δ hδ).exists
  exact ⟨n+N,fun _ => hn⟩

#print axioms mean_near
#print axioms mass_near
end CriticalFK.P2126
