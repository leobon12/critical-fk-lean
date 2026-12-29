import CriticalFK.P229Grid
import CriticalFK.P31SignedPowerIntegrals

/-! P229: the raw Cauchy pair satisfies the full recovery: Borel-Cantelli on the grid, strong
law for the number of jumps of both signs. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace CriticalFK.P229
open P31 P151

theorem exp_grid {A : ℝ} (hA : 0 < A) (k : ℕ) : Real.exp (-A / grid k) ≤ 1 / A * grid k := by
  have hg := grid_pos k
  have h1 : 0 < A / grid k := div_pos hA hg
  have h2 := Real.add_one_le_exp (A / grid k)
  rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  have h3 : (1 / A * grid k)⁻¹ = A / grid k := by field_simp
  rw [h3]; linarith

theorem summable_grid : Summable grid := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
  refine h.congr fun k => ?_
  unfold grid; push_cast; rfl

theorem variance_half {δ : ℝ} (hδ : 0 < δ) : varianceRate (1 / 2) (criticalIndex : ℝ) false δ = δ := by
  have hc : (criticalIndex : ℝ) = 1 := rfl
  unfold varianceRate
  rw [hc, positiveWeight_false, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  ring

theorem scalar_grid : ∀ᵐ j ∂jumpLaw, ∀ T : ℝ≥0, ∀ η > 0, ∀ᶠ k : ℕ in atTop, ∀ t ≤ T,
    |scalarRun t j - scalarRun 0 j - largeSum (fun t => scalarRun t j) (grid k) t| < η := by
  let S : ℕ → ℕ → ℕ → Set JumpList := fun N p k => {j | ∃ t ≤ (N : ℝ≥0), 1 / ((p : ℝ) + 1) <
    |signedLimit (1 / 2) (criticalIndex : ℝ) false (MoT.pointMeasure j) t -
      compensatedSum (1 / 2) (criticalIndex : ℝ) false (MoT.pointMeasure j) (grid k) t|}
  have hS : ∀ N p, ∀ᵐ j ∂jumpLaw, ∀ᶠ k in atTop, j ∉ S N p k := by
    intro N p
    refine ae_eventually_notMem ?_
    set u : ℝ := 1 / ((p : ℝ) + 1)
    have hu : 0 < u := by positivity
    set A : ℝ := u ^ 2 / (2 * ((N : ℝ) + u / 3))
    have hA : 0 < A := by positivity
    have hb : ∀ k, jumpLaw (S N p k) ≤ ENNReal.ofReal (2 * (1 / A * grid k)) := fun k => by
      refine (signed_small_maximal (c := 1 / 2) (by norm_num) criticalIndex false jumpLaw_poisson
        MoT.S04J0.measurable_pointMeasure (grid_pos k) (N : ℝ≥0) hu).2.trans
          (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      have hg := grid_pos k
      have e : -u ^ 2 / (2 * (((N : ℝ≥0) : ℝ) * varianceRate (1 / 2) (criticalIndex : ℝ) false (grid k) +
          grid k * u / 3)) = -A / grid k := by
        rw [variance_half hg]
        simp only [A, NNReal.coe_natCast]
        field_simp
      rw [e]; exact exp_grid hA k
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := grid_pos k; positivity)
      ((summable_grid.mul_left _).mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_all_iff.2 fun N => ae_all_iff.2 fun p => hS N p,
    signed_atoms (c := 1 / 2) (by norm_num) criticalIndex false
      jumpLaw_poisson MoT.S04J0.measurable_pointMeasure,
    scalarRun_levy.zero, scalarRun_levy.cadlag] with j h1 h2 h0 hc T η hη
  obtain ⟨N, hN⟩ := exists_nat_ge T
  obtain ⟨p, hp⟩ := exists_nat_one_div_lt hη
  filter_upwards [h1 N p] with k hk t ht
  have h5 : compensatedSum (1 / 2) (criticalIndex : ℝ) false (MoT.pointMeasure j) (grid k) t =
      largeSum (fun t => scalarRun t j) (grid k) t := by
    simp only [compensatedSum, cutoffDrift_symmetric, mul_zero, add_zero]
    rw [h2]
    exact cutoffSum_marks (f := fun t => scalarRun t j) hc (grid_pos k) t
  rw [h0, sub_zero, ← h5]
  refine lt_of_le_of_lt (not_lt.1 fun h => hk ⟨t, ht.trans hN, h⟩) hp

theorem levy_abs_tail {δ : ℝ} (hδ : 0 < δ) :
    levyMeasure (1 / 2) (criticalIndex : ℝ) false {x | δ < |x|} = ENNReal.ofReal (1 * δ ^ (-(1 : ℝ))) := by
  have hc : (criticalIndex : ℝ) = 1 := rfl
  have hA : MeasurableSet {x : ℝ | δ < |x|} := measurableSet_lt measurable_const measurable_abs
  have h1 : halfMeasure (1 / 2) 1 {x : ℝ | δ < |x|} = halfMeasure (1 / 2) 1 (Ioi δ) := by
    have h0 : halfMeasure (1 / 2) 1 = (halfMeasure (1 / 2) 1).restrict (Ioi 0) := by
      have := levyMeasure_restrict_positive (1 / 2) 1 false
      rw [positiveWeight_false, mul_one] at this
      rw [← this, Measure.restrict_restrict measurableSet_Ioi, inter_self]
    rw [h0, Measure.restrict_apply hA, Measure.restrict_apply measurableSet_Ioi]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi]
    exact ⟨fun ⟨a, b⟩ => ⟨by rwa [abs_of_pos b] at a, b⟩, fun ⟨a, b⟩ => ⟨by rwa [abs_of_pos b], b⟩⟩
  rw [levyMeasure_split, hc, positiveWeight_false, mul_one, Measure.add_apply,
    Measure.map_apply measurable_neg hA]
  have e : (fun x : ℝ => -x) ⁻¹' {x | δ < |x|} = {x | δ < |x|} := by ext x; simp
  rw [e, h1, half_tail_mass (by norm_num) one_pos hδ, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

theorem scalar_count : ∀ᵐ j ∂jumpLaw, ∀ T : ℝ≥0, CountLaw (fun t => scalarRun t j) T := by
  have hs := MoT.S04C0.strongLaw_sets (ν := levyMeasure (1 / 2) (criticalIndex : ℝ) false)
    (K := 1) (β := 1) (A := fun δ => {x : ℝ | δ < |x|}) jumpLaw_poisson one_pos one_pos
    (fun _ _ => measurableSet_lt measurable_const measurable_abs)
    (fun _ _ _ h x hx => lt_of_le_of_lt h hx) (fun δ hδ => levy_abs_tail hδ)
  have hz : ∀ᵐ j ∂jumpLaw, MoT.pointMeasure j ({0} ×ˢ univ) = 0 := by
    apply poisson_zero_on jumpLaw_poisson MoT.S04J0.measurable_pointMeasure
      ((measurableSet_singleton _).prod .univ)
    rw [intensity, Measure.prod_prod, MoT.Pf.S27_F1.leb_singleton_zero, zero_mul]
  filter_upwards [hs, hz, signed_atoms (c := 1 / 2) (by norm_num) criticalIndex false
      jumpLaw_poisson MoT.S04J0.measurable_pointMeasure] with j h1 h3 h2 T
  refine ((h1.2 T).tendsto_at (mem_Iic.2 le_rfl)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ : (0 : ℝ) < δ := hδ
  have hA : MeasurableSet {x : ℝ | δ < |x|} := measurableSet_lt measurable_const measurable_abs
  rw [count_Iic_eq_Ioc h3 _ hA, h2, markMeasure_real _ _ (measurableSet_Ioc.prod hA), inv_one,
    one_mul, Real.rpow_one]
  congr 3
  ext u
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h
    exact ⟨fun h4 => by
      have h5 : δ < |MoT.Lev.jump (fun t => scalarRun t j) u| := h.2
      rw [show MoT.Lev.jump (fun t => scalarRun t j) u = 0 from h4, abs_zero] at h5
      exact lt_asymm h5 hδ, h⟩

theorem scalar_full : ∀ᵐ j ∂jumpLaw, ∀ T, FullRecovery (fun t => scalarRun t j) T := by
  filter_upwards [scalar_grid, scalar_count, scalarRun_levy.cadlag] with j h1 h2 h3 T
  exact full_of_grid h3 (h2 T) (h1 T)

theorem raw_full : ∀ᵐ w ∂S07.rawCauchyLaw, ∀ a T,
    FullRecovery (fun t => S07.coordinate a (w.val t)) T :=
  raw_of_run (S := fun f => ∀ T, FullRecovery f T) scalar_full

end CriticalFK.P229
