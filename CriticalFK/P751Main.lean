import CriticalFK.P751Mass
import CriticalFK.P751Path
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Assembly of the terminal tightness estimate. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P751
open F04 S07

theorem badTimes_countable {x : ℝ} (hx : 0 < x) : {t : ℝ≥0 | ¬ GoodTime x t}.Countable := by
  have := (P149.L5_1_of.2 (1, 1) ⟨one_pos, one_pos⟩).1.1
  have hc : {s : ℝ≥0∞ | 0 < cornerLaw (1, 1) {v | v.1 = s}}.Countable :=
    Measure.countable_meas_level_set_pos measurable_fst
  have hi : Function.Injective fun t : ℝ≥0 => ((x.toNNReal⁻¹ * t : ℝ≥0) : ℝ≥0∞) := by
    intro s t h
    exact mul_left_cancel₀ (inv_ne_zero (Real.toNNReal_pos.2 hx).ne') (ENNReal.coe_injective h)
  refine (hc.preimage hi).mono fun t ht => ?_
  exact pos_iff_ne_zero.2 ht

theorem exists_good {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {a b : ℝ≥0} (hab : a < b) :
    ∃ t, a < t ∧ t < b ∧ GoodTime z.1 t ∧ GoodTime z.2 t := by
  have hc := (((badTimes_countable hz.1).union (badTimes_countable hz.2)).image
    ((↑) : ℝ≥0 → ℝ)).dense_compl ℝ
  obtain ⟨s, hs, hsab⟩ := hc.exists_between (NNReal.coe_lt_coe.2 hab)
  lift s to ℝ≥0 using a.coe_nonneg.trans hsab.1.le
  have hn : s ∉ {t : ℝ≥0 | ¬ GoodTime z.1 t} ∪ {t : ℝ≥0 | ¬ GoodTime z.2 t} :=
    fun h => hs ⟨s, h, rfl⟩
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
  exact ⟨s, NNReal.coe_lt_coe.1 hsab.1, NNReal.coe_lt_coe.1 hsab.2, hn.1, hn.2⟩

/-- The loss when a start is replaced by a nearby one. -/
def loss (t : ℝ≥0) (z y : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ w, (P165.density t (y, w) - P165.density t (z, w)) ∂rawCauchyLaw

theorem measurable_density_start (t : ℝ≥0) (y : ℝ × ℝ) :
    Measurable fun w => P165.density t (y, w) :=
  (P165.measurable_density t).comp (measurable_const.prodMk measurable_id)

def small (t : ℝ≥0) (η : ℝ) : Set CornerPath := {v | (t : ℝ≥0∞) < v.1 ∧ ‖v.2.val t‖ ≤ η}

theorem measurableSet_small (t : ℝ≥0) (η : ℝ) : MeasurableSet (small t η) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le ((measurable_at t).comp measurable_snd).norm measurable_const)

theorem small_eq (t : ℝ≥0) (η : ℝ) {y : ℝ × ℝ} (hy : y ∈ positiveQuadrant) :
    cornerLaw y (small t η) =
      ∫⁻ w in {w : CadlagPath | ‖y + w.val t‖ ≤ η}, P165.density t (y, w) ∂rawCauchyLaw := by
  have h := prefix_event (P149.L5_1_of.2 y hy).1 t
    (A := {f | ‖f t‖ ≤ η}) (measurableSet_le (measurable_pi_apply t).norm measurable_const)
  simp only [mem_ofPred_eq, stoppedPrefix, min_self] at h
  exact h.trans (lintegral_congr_ae (ae_restrict_of_ae (P165.density_ae P149.L5_1_of.1 hy t)))

theorem small_le (t : ℝ≥0) {η : ℝ} {z y : ℝ × ℝ} (hz : z ∈ positiveQuadrant)
    (hy : y ∈ positiveQuadrant) (hd : ‖y - z‖ ≤ η) :
    cornerLaw y (small t η) ≤ cornerLaw z (small t (2 * η)) + loss t z y := by
  rw [small_eq t η hy, small_eq t (2 * η) hz]
  have hsub : {w : CadlagPath | ‖y + w.val t‖ ≤ η} ⊆ {w | ‖z + w.val t‖ ≤ 2 * η} := by
    intro w hw
    have hw' : ‖y + w.val t‖ ≤ η := hw
    change ‖z + w.val t‖ ≤ 2 * η
    have := norm_sub_le (y + w.val t) (y - z)
    rw [show y + w.val t - (y - z) = z + w.val t by abel] at this
    linarith
  calc _ ≤ ∫⁻ w in {w : CadlagPath | ‖y + w.val t‖ ≤ η},
        (P165.density t (z, w) + (P165.density t (y, w) - P165.density t (z, w)))
          ∂rawCauchyLaw := lintegral_mono fun w => le_add_tsub
    _ = _ := lintegral_add_left (measurable_density_start t z) _
    _ ≤ _ := add_le_add (lintegral_mono_set hsub) (setLIntegral_le_lintegral _ _)

theorem survive_le (t : ℝ≥0) {z y : ℝ × ℝ} (hz : z ∈ positiveQuadrant)
    (hy : y ∈ positiveQuadrant) : cornerLaw y {v | (t : ℝ≥0∞) < v.1} ≤
      cornerLaw z {v | (t : ℝ≥0∞) < v.1} + loss t z y := by
  rw [mass_eq t hy, mass_eq t hz, loss, ← lintegral_add_left (measurable_density_start t z)]
  exact lintegral_mono fun w => le_add_tsub

theorem small_tendsto (t : ℝ≥0) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    Tendsto (fun n : ℕ => cornerLaw z (small t (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
  have hQ := (P149.L5_1_of.2 z hz).1
  letI := hQ.1
  have hanti : Antitone fun n : ℕ => small t (1 / ((n : ℝ) + 1)) := by
    rintro n m hnm v ⟨h1, h2⟩
    exact ⟨h1, h2.trans (one_div_le_one_div_of_le (by positivity) (by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      linarith))⟩
  have h0 : cornerLaw z (⋂ n : ℕ, small t (1 / ((n : ℝ) + 1))) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hQ.2.2.1] with v hv hmem
    have hm := mem_iInter.1 hmem
    have hq := hv.2.2.2.1 t (hm 0).1
    have hpos : 0 < ‖v.2.val t‖ := by
      rw [norm_pos_iff]
      intro h
      rw [h] at hq
      exact lt_irrefl _ hq.1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact absurd (hm n).2 (not_le.2 hn)
  have hl := tendsto_measure_iInter_atTop (μ := cornerLaw z)
    (fun n : ℕ => (measurableSet_small t (1 / ((n : ℝ) + 1))).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rwa [h0] at hl

theorem exists_horizon {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {θ : ℝ≥0∞} (hθ : θ ≠ 0) :
    ∃ T : ℝ≥0, GoodTime z.1 T ∧ GoodTime z.2 T ∧
      cornerLaw z {v | (T : ℝ≥0∞) < v.1} ≤ θ := by
  have hQ := (P149.L5_1_of.2 z hz).1
  letI := hQ.1
  have hanti : Antitone fun n : ℕ => {v : CornerPath | ((n : ℝ≥0) : ℝ≥0∞) < v.1} :=
    fun n m hnm v hv => lt_of_le_of_lt (by exact_mod_cast hnm) (show ((m : ℝ≥0) : ℝ≥0∞) < v.1 from hv)
  have h0 : cornerLaw z (⋂ n : ℕ, {v : CornerPath | ((n : ℝ≥0) : ℝ≥0∞) < v.1}) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hQ.2.2.1] with v hv hmem
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hv.2.2.1.ne
    have h : ((n : ℝ≥0) : ℝ≥0∞) < v.1 := mem_iInter.1 hmem n
    rw [ENNReal.coe_natCast] at h
    exact lt_asymm h hn
  have hl := tendsto_measure_iInter_atTop (μ := cornerLaw z)
    (fun n : ℕ => (measurableSet_lt (measurable_const (a := ((n : ℝ≥0) : ℝ≥0∞)))
      measurable_fst).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [h0] at hl
  obtain ⟨n, hn⟩ := (hl.eventually_le_const (pos_iff_ne_zero.2 hθ)).exists
  obtain ⟨T, h1, -, h2, h3⟩ := exists_good hz (lt_add_one (n : ℝ≥0))
  exact ⟨T, h2, h3, (measure_mono fun v hv => (ENNReal.coe_lt_coe.2 h1).trans hv).trans hn⟩

/-- A finite mesh of good times. -/
theorem exists_mesh {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (τ : ℕ → ℝ≥0) (K : ℕ), (∀ k, GoodTime z.1 (τ k) ∧ GoodTime z.2 (τ k)) ∧
      ∀ t ≤ T, ∃ k < K, t ≤ τ k ∧ (τ k : ℝ≥0∞) < t + ENNReal.ofReal ε := by
  let h : ℝ≥0 := (ε / 2).toNNReal
  have hh : 0 < h := Real.toNNReal_pos.2 (half_pos hε)
  have h2 : ENNReal.ofReal ε = ((h + h : ℝ≥0) : ℝ≥0∞) := by
    change ((ε.toNNReal : ℝ≥0) : ℝ≥0∞) = _
    rw [← Real.toNNReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  have hex (k : ℕ) := exists_good hz
    (show (k : ℝ≥0) * h < (k + 1 : ℝ≥0) * h from mul_lt_mul_of_pos_right (lt_add_one _) hh)
  choose τ h3 h4 h5 h6 using hex
  refine ⟨τ, ⌈T / h⌉₊ + 1, fun k => ⟨h5 k, h6 k⟩, fun t ht => ⟨⌈t / h⌉₊, ?_, ?_, ?_⟩⟩
  · exact Nat.lt_succ_of_le (Nat.ceil_mono (by gcongr))
  · exact ((div_le_iff₀ hh).1 (Nat.le_ceil (t / h))).trans (h3 _).le
  · rw [h2, ← ENNReal.coe_add, ENNReal.coe_lt_coe]
    refine (h4 _).trans ?_
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (zero_le (a := t / h))) hh
    rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at this
    rw [add_mul, one_mul, ← add_assoc]
    gcongr

theorem CornerTailControl_of : P471.CornerTailControl := by
  intro z hz zn hzn hlim δ _ hδ0 ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro κ hκ
  let θ : ℝ≥0∞ := κ / 5
  have hθ : θ ≠ 0 := ENNReal.div_ne_zero.2 ⟨hκ.ne', by norm_num⟩
  obtain ⟨T, hT1, hT2, hT⟩ := exists_horizon hz hθ
  obtain ⟨τ, K, hτ, hmesh⟩ := exists_mesh hz T hε
  obtain ⟨ρ₀, hρ₀, hr₀⟩ := rise_small hz hzn hlim T (half_pos hε) hθ
  have hsum : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range K,
      cornerLaw z (small (τ k) (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range K) fun k _ => small_tendsto (τ k) hz
  obtain ⟨m, hm, hm1⟩ := ((hsum.eventually_le_const (pos_iff_ne_zero.2 hθ)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).eventually_lt_const
      (show 0 < min ε (ρ₀ / 2) from lt_min hε (half_pos hρ₀)))).exists
  let η : ℝ := 1 / ((m : ℝ) + 1) / 2
  have hη : 0 < η := by positivity
  have hη2 : 2 * η = 1 / ((m : ℝ) + 1) := mul_div_cancel₀ _ two_ne_zero
  obtain ⟨hηε, hηρ⟩ := lt_min_iff.1 hm1
  rw [← hη2] at hηε hηρ hm
  obtain ⟨ρ₁, hρ₁, hr₁⟩ := rise_small hz hzn hlim T hη hθ
  have hloss : Tendsto (fun n => loss T z (zn n) + ∑ k ∈ Finset.range K, loss (τ k) z (zn n))
      atTop (𝓝 0) := by
    simpa only [loss, Finset.sum_const_zero, add_zero] using
      (density_tsub_tendsto hz hT1 hT2 hzn hlim).add
        (tendsto_finsetSum (Finset.range K) fun k _ =>
          density_tsub_tendsto hz (hτ k).1 (hτ k).2 hzn hlim)
  have hclose : ∀ᶠ n in atTop, ‖zn n - z‖ ≤ η := by
    filter_upwards [Metric.tendsto_nhds.1 hlim η hη] with n hn
    rw [dist_eq_norm] at hn
    exact hn.le
  filter_upwards [hr₀, hr₁, hloss.eventually_le_const (pos_iff_ne_zero.2 hθ), hclose,
    hδ0.eventually_lt_const (half_pos hρ₁)] with n h0 h1 h2 h3 h4
  have hcover : ∀ᵐ v ∂cornerLaw (zn n), v ∈ P471.cornerTailBad ε (δ n) →
      v ∈ {v : CornerPath | (T : ℝ≥0∞) < v.1} ∪ (rise T (ρ₁ / 2) η ∪
        (rise T (ρ₀ / 2) (ε / 2) ∪ ⋃ k ∈ Finset.range K, small (τ k) η)) := by
    filter_upwards [(P149.L5_1_of.2 (zn n) (hzn n)).2.1] with v hv hbad
    rcases bad_cover hv hη (by linarith) h4 hηρ.le hmesh hbad with h | h | h | ⟨k, hk, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, h⟩)))
  have hslices : cornerLaw (zn n) (⋃ k ∈ Finset.range K, small (τ k) η) ≤
      θ + ∑ k ∈ Finset.range K, loss (τ k) z (zn n) := by
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun k _ => small_le (τ k) hz (hzn n) h3).trans ?_)
    rw [Finset.sum_add_distrib]
    gcongr
  calc cornerLaw (zn n) (P471.cornerTailBad ε (δ n))
      ≤ cornerLaw (zn n) ({v : CornerPath | (T : ℝ≥0∞) < v.1} ∪ (rise T (ρ₁ / 2) η ∪
        (rise T (ρ₀ / 2) (ε / 2) ∪ ⋃ k ∈ Finset.range K, small (τ k) η))) :=
        measure_mono_ae hcover
    _ ≤ (θ + loss T z (zn n)) + (θ + (θ + (θ + ∑ k ∈ Finset.range K, loss (τ k) z (zn n)))) := by
        refine (measure_union_le _ _).trans (add_le_add
          ((survive_le T hz (hzn n)).trans (by gcongr)) ?_)
        refine (measure_union_le _ _).trans (add_le_add h1 ?_)
        exact (measure_union_le _ _).trans (add_le_add h0 hslices)
    _ = 4 * θ + (loss T z (zn n) + ∑ k ∈ Finset.range K, loss (τ k) z (zn n)) := by ring
    _ ≤ 4 * θ + θ := by gcongr
    _ = 5 * θ := by ring
    _ ≤ κ := ENNReal.mul_div_le

/-- P471, Gap 2: terminal tightness for the corner transform. No hypotheses. -/
theorem Gap2_of : CriticalFK.P471.Gap2 := CornerTailControl_of

#print axioms Gap2_of

end CriticalFK.P751
