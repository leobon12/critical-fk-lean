import CriticalFK.S21StatementsWitness

/-! P702. L11.1, pp.197–198: the slow diagonal of finite witnesses, the exact
average over the phase, and Markov's inequality. No hypotheses. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter
namespace CriticalFK.P702

/-- A slow diagonal through countably many null sequences. -/
theorem diagonal (q : ℕ → ℕ → ℝ≥0∞) (hq : ∀ m, Tendsto (q m) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (fun n => q (k n) n) atTop (𝓝 0) := by
  have h1 : ∀ m : ℕ, ∃ M : ℕ, ∀ n ≥ M, q m n ≤ ((m : ℝ≥0∞) + 1)⁻¹ := fun m =>
    eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 (hq m)) _
      (ENNReal.inv_pos.2 (by finiteness)))
  choose M hM using h1
  have hk : Tendsto (fun n => Nat.findGreatest (fun m => M m ≤ n) n) atTop atTop :=
    tendsto_atTop.2 fun m => eventually_atTop.2 ⟨max m (M m), fun n hn =>
      Nat.le_findGreatest (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)⟩
  refine ⟨_, hk, ?_⟩
  have hinv : Tendsto (fun m : ℕ => ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hinv.comp hk)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (M 0)] with n hn
  exact hM _ n (Nat.findGreatest_spec (P := fun m => M m ≤ n) (Nat.zero_le n) hn)

theorem uniformOn_univ (K : ℕ) (hK : 0 < K) :
    S20.uniformOn (Finset.range K) Set.univ = 1 := by
  simp [S20.uniformOn, ENNReal.inv_mul_cancel, hK.ne']

theorem uniformOn_singleton (K : ℕ) (r : ℕ) (hr : r < K) :
    S20.uniformOn (Finset.range K) {r} = (K : ℝ≥0∞)⁻¹ := by
  simp [S20.uniformOn, Measure.dirac_apply', Set.indicator_apply, hr]

/-- Exact average over the phase, then Markov. -/
theorem markov_phase {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (K : ℕ) (hK : 0 < K) (A : Finset ℕ) (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i))
    (t : ℝ) (ht : 0 < t) :
    (Q.prod (S20.uniformOn (Finset.range K)))
      {z | t < (((A.filter fun i => i % K = z.2).filter fun i => z.1 ∈ F i).card : ℝ)} ≤
      (∑ i ∈ A, Q (F i)) * (K : ℝ≥0∞)⁻¹ / ENNReal.ofReal t := by
  have : IsProbabilityMeasure (S20.uniformOn (Finset.range K)) := ⟨uniformOn_univ K hK⟩
  set μ := Q.prod (S20.uniformOn (Finset.range K))
  have hS : ∀ i, MeasurableSet (F i ×ˢ ({i % K} : Set ℕ)) := fun i =>
    (hF i).prod (measurableSet_singleton _)
  let f : Ω × ℕ → ℝ≥0∞ := fun z => ∑ i ∈ A, (F i ×ˢ ({i % K} : Set ℕ)).indicator 1 z
  have hf : Measurable f := Finset.measurable_sum _ fun i _ => measurable_one.indicator (hS i)
  have hint : ∫⁻ z, f z ∂μ = (∑ i ∈ A, Q (F i)) * (K : ℝ≥0∞)⁻¹ := by
    rw [lintegral_finsetSum _ fun i _ => measurable_one.indicator (hS i), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_indicator_one (hS i), Measure.prod_prod,
      uniformOn_singleton K _ (Nat.mod_lt _ hK)]
  have hcard : ∀ z : Ω × ℕ, f z =
      (((A.filter fun i => i % K = z.2).filter fun i => z.1 ∈ F i).card : ℝ≥0∞) := by
    intro z
    rw [Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : i % K = z.2 <;> by_cases h2 : z.1 ∈ F i <;>
      simp [Set.indicator_apply, Set.mem_prod, h1, h2, eq_comm]
    exact fun h => (h1 h.symm).elim
  rw [← hint]
  refine le_trans (measure_mono fun z hz => ?_)
    (meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top)
  simp only [Set.mem_ofPred_eq] at hz ⊢
  rw [hcard, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hz.le

theorem probeSet_filter (s : S21.Scales) (x y : ℝ) (K φ : ℕ) :
    S21.probeSet s x y K φ = (S21.probeSet s x y 1 0).filter fun i => i % K = φ := by
  ext i
  simp [S21.probeSet, Nat.mod_one, and_assoc]

theorem probeSet_card (s : S21.Scales) (x y : ℝ) (hg : 0 < s.g) (hb : 0 ≤ s.b)
    (hN : 0 ≤ s.N) : ((S21.probeSet s x y 1 0).card : ℝ) ≤ s.b * s.N / s.g + 1 := by
  have h1 : (S21.probeSet s x y 1 0).card ≤ s.J + 1 := by
    unfold S21.probeSet
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have h2 : (s.J : ℝ) ≤ s.b * s.N / s.g := Nat.floor_le (by positivity)
  have h3 : ((S21.probeSet s x y 1 0).card : ℝ) ≤ s.J + 1 := by exact_mod_cast h1
  linarith

/-- The arithmetic of the Markov bound: `p` is the mean failure rate. -/
theorem numeric (p b g N m η : ℝ) (k : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 < g)
    (hgN : g ≤ N) (hk : 0 < k) (hη : 0 < η) (hpη : p ≤ η ^ 2) (hm : m ≤ b * N / g + 1) :
    p * m * k⁻¹ / (η * N / (g * k)) ≤ (b + 1) * η := by
  have hN : 0 < N := hg.trans_le hgN
  have h1 : g * m ≤ (b + 1) * N := by
    have := mul_le_mul_of_nonneg_left hm hg.le
    have h2 : g * (b * N / g + 1) = b * N + g := by field_simp
    nlinarith
  have h3 : p * m * k⁻¹ / (η * N / (g * k)) = p * (g * m) / (η * N) := by field_simp
  rw [h3, div_le_iff₀ (by positivity)]
  calc p * (g * m) ≤ p * ((b + 1) * N) := mul_le_mul_of_nonneg_left h1 hp
    _ ≤ η ^ 2 * ((b + 1) * N) := mul_le_mul_of_nonneg_right hpη (by positivity)
    _ = _ := by ring

theorem SparseWitnessExtraction_of : S21.SparseWitnessExtraction := by
  intro Ω _ d _ Q o a R h aPlus bMinus C c ha hR _ _ _ _ _ hQ htest
  obtain ⟨hexp, -, -, -, hNlim, -, -⟩ := ha
  have hb : 0 ≤ a.exponent.b := by
    have h1 := hexp.2.2.2.2.2.2.2.1
    have h2 := hexp.2.2.2.2.2.2.2.2.1
    linarith
  have hg : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR)
  have hNR : Tendsto (fun n => (a.N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNlim
  let A : ℕ → Finset ℕ := fun n => S21.probeSet (a.scale R n) aPlus bMinus 1 0
  let F : ℕ → ℕ → ℕ → Set Ω := fun m n i =>
    {ω | ¬ S21.ProbeSuccess (o n ω) (a.scale R n) (m + 1) h C c (1 / ((m : ℝ) + 1)) i}
  let p : ℕ → ℕ → ℝ≥0∞ := fun m n => (∑ i ∈ A n, Q n (F m n i)) / ((A n).card : ℝ≥0∞)
  have hF : ∀ m n i, MeasurableSet (F m n i) := fun m n i =>
    ((htest (m + 1) m.succ_pos (1 / ((m : ℝ) + 1)) (by positivity)).1 n i).compl
  have hp : ∀ m, Tendsto (p m) atTop (𝓝 0) := fun m =>
    (htest (m + 1) m.succ_pos (1 / ((m : ℝ) + 1)) (by positivity)).2
  have hslow : ∀ m : ℕ, Tendsto (fun n => ENNReal.ofReal
      (Real.log R * ((m + 1 : ℕ) : ℝ) / a.N n)) atTop (𝓝 0) := by
    intro m
    have := ENNReal.tendsto_ofReal (hNR.const_div_atTop (Real.log R * ((m + 1 : ℕ) : ℝ)))
    simpa only [ENNReal.ofReal_zero] using this
  obtain ⟨k, hk, hq⟩ := diagonal
    (fun m n => p m n + ENNReal.ofReal (Real.log R * ((m + 1 : ℕ) : ℝ) / a.N n))
    (fun m => by simpa using (hp m).add (hslow m))
  have hpk : Tendsto (fun n => p (k n) n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq
      (fun _ => zero_le) (fun _ => le_self_add)
  have hsk : Tendsto (fun n => ENNReal.ofReal
      (Real.log R * ((k n + 1 : ℕ) : ℝ) / a.N n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq
      (fun _ => zero_le) (fun _ => le_add_self)
  have hsum : ∀ m n, (∑ i ∈ A n, Q n (F m n i)) = p m n * ((A n).card : ℝ≥0∞) := by
    intro m n
    by_cases h0 : (A n).card = 0
    · rw [Finset.card_eq_zero] at h0
      simp [h0]
    · exact (ENNReal.div_mul_cancel (by exact_mod_cast h0) (ENNReal.natCast_ne_top _)).symm
  have hptop : ∀ m n, p m n ≠ ∞ := by
    intro m n
    have := hQ n
    by_cases h0 : (A n).card = 0
    · have : A n = ∅ := Finset.card_eq_zero.1 h0
      simp [p, this]
    · exact ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun i _ => measure_ne_top _ _)
        (by exact_mod_cast h0)
  let η : ℕ → ℝ := fun n => Real.sqrt (p (k n) n).toReal + 1 / ((n : ℝ) + 1)
  have hηpos : ∀ n, 0 < η n := fun n => by positivity
  have hη : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (p (k n) n).toReal) atTop (𝓝 0) := by
      have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hpk
      rw [ENNReal.toReal_zero] at h0
      exact h0
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    have h3 := h2.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.sqrt_zero, add_zero] at h3
    exact h3
  have hpη : ∀ n, (p (k n) n).toReal ≤ η n ^ 2 := by
    intro n
    have h1 : Real.sqrt (p (k n) n).toReal ≤ η n := le_add_of_nonneg_right (by positivity)
    calc _ = Real.sqrt (p (k n) n).toReal ^ 2 := (Real.sq_sqrt ENNReal.toReal_nonneg).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  refine ⟨fun n => k n + 1, η, fun n => 1 / ((k n : ℝ) + 1),
    ⟨fun n => Nat.succ_pos _, (tendsto_add_atTop_nat 1).comp hk, ?_⟩,
    ⟨fun n => (hηpos n).le, hη⟩,
    ⟨fun n => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat.comp hk⟩,
    fun n => by positivity, ?_⟩
  · have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsk
    rw [ENNReal.toReal_zero] at h1
    refine Tendsto.congr (fun n => ?_) h1
    exact ENNReal.toReal_ofReal
      (div_nonneg (mul_nonneg hg.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · have hlim : Tendsto (fun n => ENNReal.ofReal ((a.exponent.b + 1) * η n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hη.const_mul (a.exponent.b + 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hNR.eventually_ge_atTop (Real.log R)] with n hn
    have := hQ n
    have hNpos : 0 < (a.N n : ℝ) := hg.trans_le hn
    have hKpos : (0 : ℝ) < ((k n + 1 : ℕ) : ℝ) := by positivity
    have ht : 0 < η n * (a.N n : ℝ) / (Real.log R * ((k n + 1 : ℕ) : ℝ)) :=
      div_pos (mul_pos (hηpos n) hNpos) (mul_pos hg hKpos)
    have hM := markov_phase (Q n) (k n + 1) (Nat.succ_pos _) (A n) (F (k n) n)
      (hF (k n) n) _ ht
    refine le_trans (le_of_eq ?_) (hM.trans ?_)
    · congr 1
      ext z
      simp only [Set.mem_ofPred_eq, S21.failedProbes]
      rw [probeSet_filter]
      refine iff_of_eq (congrArg (fun m : ℕ => η n * (a.N n : ℝ) /
        (Real.log R * ((k n + 1 : ℕ) : ℝ)) < (m : ℝ)) ?_)
      congr 1
      ext i
      simp only [Finset.mem_filter]
      rfl
    · have hm := probeSet_card (a.scale R n) aPlus bMinus hg hb hNpos.le
      have hnum := numeric (p (k n) n).toReal a.exponent.b (Real.log R) (a.N n)
        ((A n).card : ℝ) (η n) ((k n + 1 : ℕ) : ℝ) ENNReal.toReal_nonneg hb hg hn hKpos
        (hηpos n) (hpη n) hm
      refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hnum)
      rw [hsum, ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_mul
          (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hptop _ _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos hKpos, ENNReal.ofReal_natCast]

end CriticalFK.P702
