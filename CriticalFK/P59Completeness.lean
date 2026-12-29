import CriticalFK.P59Probability
import Mathlib.Analysis.Normed.Group.Completeness

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma inMeasure_of_product {l : Filter ι} {k : Filter κ} [NeBot k]
    {X : ι → Ω → ℝ} {Z : κ → Ω → ℝ} {Y : Ω → ℝ}
    (hXZ : TendstoInMeasure P (fun p : ι × κ => fun ω => X p.1 ω - Z p.2 ω)
      (l ×ˢ k) (fun _ => 0)) (hZ : TendstoInMeasure P Z k Y) :
    TendstoInMeasure P X l Y := by
  have hh := inMeasure_add hXZ (hZ.comp tendsto_snd)
  have hh' : TendstoInMeasure P (fun p : ι × κ => X p.1) (l ×ˢ k) Y := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hh
  intro ε hε
  have ht := hh' ε hε
  change Tendsto ((fun i => P {ω | ε ≤ edist (X i ω) (Y ω)}) ∘ Prod.fst) (l ×ˢ k) (𝓝 0) at ht
  rw [← tendsto_map'_iff, map_fst_prod] at ht
  exact ht

/-- Completeness of convergence in probability, in the real sequential case. -/
lemma exists_limit_of_cauchy_inMeasure [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hC : TendstoInMeasure P (fun p : ℕ × ℕ => fun ω => X p.1 ω - X p.2 ω)
      (atTop ×ˢ atTop) (fun _ => 0)) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ TendstoInMeasure P X atTop Y := by
  have hpair : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      P {ω | (2 : ℝ≥0∞)⁻¹ ^ k ≤ edist (X m ω) (X n ω)} ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    have hk : 0 < (2 : ℝ≥0∞)⁻¹ ^ k := ENNReal.pow_pos (by simp) _
    have hev := (ENNReal.tendsto_nhds_zero.1 (hC _ hk)) _ hk
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 hev
    obtain ⟨M, hM⟩ := eventually_atTop.1 hpa
    obtain ⟨N, hN⟩ := eventually_atTop.1 hpb
    refine ⟨max M N, fun m hm n hn => ?_⟩
    simpa only [edist_dist, Real.dist_eq, sub_zero] using hp (hM m ((le_max_left _ _).trans hm))
      (hN n ((le_max_right _ _).trans hn))
  choose N hN using hpair
  let s : ℕ → ℕ := fun n => n + ∑ j ∈ Finset.range (n + 1), N j
  have hs (n : ℕ) : N n ≤ s n := by
    have hsum : N n ≤ ∑ j ∈ Finset.range (n + 1), N j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_range.2 (Nat.lt_succ_self n))
    exact hsum.trans (Nat.le_add_left _ _)
  have hmono : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    dsimp [s]
    rw [Finset.sum_range_succ (f := N) (n + 1)]
    omega
  have hst : Tendsto s atTop atTop := by
    apply tendsto_atTop_mono (fun n => Nat.le_add_right _ _) tendsto_id
  let E (n : ℕ) := {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ edist (X (s n) ω) (X (s (n + 1)) ω)}
  have hE (n : ℕ) : P (E n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n :=
    hN n _ (hs n) _ ((hs n).trans (hmono (Nat.le_succ n)))
  have hsum : ∑' n, P (E n) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hE)
    rw [ENNReal.tsum_geometric]
    norm_num
  have hAE := ae_eventually_notMem hsum
  let Y : Ω → ℝ := fun ω => limUnder atTop (fun n => X (s n) ω)
  have hYm : Measurable Y :=
    (StronglyMeasurable.limUnder (fun n => (hX (s n)).stronglyMeasurable)).measurable
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X (s n) ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hAE] with ω hω
    have hd : ∀ᶠ n in atTop, dist (X (s n) ω) (X (s (n + 1)) ω) ≤ (1 / 2 : ℝ) ^ n := by
      filter_upwards [hω] with n hn
      have hh : edist (X (s n) ω) (X (s (n + 1)) ω) < (2 : ℝ≥0∞)⁻¹ ^ n := lt_of_not_ge hn
      have he : ENNReal.ofReal ((1 / 2 : ℝ) ^ n) = (2 : ℝ≥0∞)⁻¹ ^ n := by
        rw [ENNReal.ofReal_pow (by norm_num)]
        congr 1
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat, one_div]
      rw [← he, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hh
      exact hh.le
    have hcs : CauchySeq (fun n => X (s n) ω) := by
      apply cauchySeq_of_summable_dist
      apply (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).of_norm_bounded_eventually
      simpa only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Nat.cofinite_eq_atTop] using hd
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcs
    change Tendsto (fun n => X (s n) ω) atTop (𝓝 (limUnder atTop (fun n => X (s n) ω)))
    rw [hy.limUnder_eq]
    exact hy
  have hsub : TendstoInMeasure P (fun n => X (s n)) atTop Y :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hX (s n)).aestronglyMeasurable) hlim
  refine ⟨Y, hYm, inMeasure_of_product ?_ hsub⟩
  simpa only [Function.comp_def] using hC.comp (tendsto_fst.prodMk (hst.comp tendsto_snd))

end CriticalFK.P59
