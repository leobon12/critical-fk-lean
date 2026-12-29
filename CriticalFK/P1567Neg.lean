import CriticalFK.P151Jumps
import CriticalFK.P1376Free
import CriticalFK.P156Main

/-! P1567: negative jumps are dense. The positive jumps above 2^-n number about 2^n t / 2 up to time t, so those
between two neighbouring levels have a total size of at least t / 4; but the symmetric sums of the jumps converge.
Hence there are negative jumps in every interval. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1567
open S07 P151 P229

theorem count_sum {f : ℝ≥0 → ℝ} {F : Finset ℝ≥0} {δ : ℝ} {r : ℝ≥0}
    (hF : ∀ u, u ∈ bigJumps f δ r → u ∈ F) (h0 : ∀ u ∈ F, 0 < u) :
    ((bigJumps f δ r).ncard : ℝ) = ∑ u ∈ F, if u ≤ r ∧ δ < MoT.Lev.jump f u then (1:ℝ) else 0 := by
  rw [Finset.sum_boole, ← Set.ncard_coe_finset]
  congr 2
  ext u
  simp only [bigJumps, mem_ofPred_eq, mem_Ioc, Finset.coe_filter]
  exact ⟨fun h => ⟨hF u h, h.1.2, h.2⟩, fun h => ⟨⟨h0 u h.1, h.2.1⟩, h.2.2⟩⟩

theorem large_sum {f : ℝ≥0 → ℝ} {F : Finset ℝ≥0} {δ : ℝ} {r : ℝ≥0}
    (hF : ∀ u, u ∈ largeJumps f δ r → u ∈ F) (h0 : ∀ u ∈ F, 0 < u) :
    largeSum f δ r = ∑ u ∈ F, if u ≤ r ∧ δ < |MoT.Lev.jump f u| then MoT.Lev.jump f u else 0 := by
  have e : largeJumps f δ r = ((F.filter fun u => u ≤ r ∧ δ < |MoT.Lev.jump f u| : Finset ℝ≥0) : Set ℝ≥0) := by
    ext u
    simp only [largeJumps, mem_ofPred_eq, mem_Ioc, Finset.coe_filter]
    exact ⟨fun h => ⟨hF u h, h.1.2, h.2⟩, fun h => ⟨⟨h0 u h.1, h.2.1⟩, h.2.2⟩⟩
  rw [largeSum, e, finsum_mem_coe_finset, Finset.sum_filter]

/-- Between two levels: size at least the lower level times the number. -/
theorem level_step {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {s t : ℝ≥0} (hst : s ≤ t)
    (hpos : ∀ u ∈ Ioc s t, 0 ≤ MoT.Lev.jump f u) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a * ((((bigJumps f a t).ncard : ℝ) - (bigJumps f a s).ncard) - ((bigJumps f b t).ncard - (bigJumps f b s).ncard)) ≤
      (largeSum f a t - largeSum f a s) - (largeSum f b t - largeSum f b s) := by
  let F := (finite_largeJumps hf ha t).toFinset
  have hF : ∀ u, u ∈ F ↔ u ∈ largeJumps f a t := fun u => (finite_largeJumps hf ha t).mem_toFinset
  have h0 : ∀ u ∈ F, 0 < u := fun u hu => ((hF u).1 hu).1.1
  have k1 : ∀ {c : ℝ} {r : ℝ≥0}, a ≤ c → r ≤ t → ∀ u, u ∈ largeJumps f c r → u ∈ F := fun hc hr u hu =>
    (hF u).2 ⟨⟨hu.1.1, hu.1.2.trans hr⟩, hc.trans_lt hu.2⟩
  have k2 : ∀ {c : ℝ} {r : ℝ≥0}, a ≤ c → r ≤ t → ∀ u, u ∈ bigJumps f c r → u ∈ F := fun hc hr u hu =>
    k1 hc hr u ⟨hu.1, hu.2.trans_le (le_abs_self _)⟩
  rw [count_sum (k2 le_rfl le_rfl) h0, count_sum (k2 le_rfl hst) h0, count_sum (k2 hab le_rfl) h0,
    count_sum (k2 hab hst) h0, large_sum (k1 le_rfl le_rfl) h0, large_sum (k1 le_rfl hst) h0,
    large_sum (k1 hab le_rfl) h0, large_sum (k1 hab hst) h0, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  obtain ⟨⟨-, hut⟩, hu2⟩ := (hF u).1 hu
  by_cases hus : u ≤ s
  · simp [hus, hut]
  · have h1 := hpos u ⟨not_le.1 hus, hut⟩
    rw [abs_of_nonneg h1] at hu2 ⊢
    simp only [hus, hut, hu2, true_and, false_and, ite_true, ite_false, sub_zero]
    split_ifs
    · simp
    · simp only [sub_zero, mul_one]; exact hu2.le

/-- **A negative jump in every interval.** -/
theorem negative_jump {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0} (hc : SideClock f T) (hr : SideRecovery f T)
    {s t : ℝ≥0} (hst : s < t) (ht : t ≤ T) : ∃ u ∈ Ioc s t, MoT.Lev.jump f u < 0 := by
  by_contra hno
  push Not at hno
  have hhalf : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  have hC : ∀ r ≤ T, Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * ((bigJumps f ((1 / 2 : ℝ) ^ n) r).ncard : ℝ)) atTop
      (𝓝 (r / 2)) := fun r hrT => by
    have h1 := ((hc.tendsto_at (mem_Iic.2 hrT)).comp hhalf).div_const 2
    refine h1.congr fun n => ?_
    simp only [Function.comp]; ring
  have hL : ∀ r ≤ T, Tendsto (fun n : ℕ => largeSum f ((1 / 2 : ℝ) ^ n) r) atTop (𝓝 (f r - f 0)) := fun r hrT => by
    refine Metric.tendsto_nhds.2 fun η hη => (hr η hη).mono fun n hn => ?_
    rw [dist_comm, Real.dist_eq]; exact hn r hrT
  have hs := hst.le.trans ht
  have up : ∀ {g : ℕ → ℝ} {l : ℝ}, Tendsto g atTop (𝓝 l) → Tendsto (fun n => g (n + 1)) atTop (𝓝 l) := fun h =>
    h.comp (tendsto_add_atTop_nat 1)
  have h1 := (((up (hC t ht)).sub (up (hC s hs))).sub (((hC t ht).sub (hC s hs)).const_mul (1/2)))
  have h2 := (((up (hL t ht)).sub (up (hL s hs))).sub ((hL t ht).sub (hL s hs)))
  have h3 := le_of_tendsto_of_tendsto' h1 h2 fun n => by
    refine le_trans (le_of_eq ?_) (level_step hf hst.le hno (a := (1 / 2 : ℝ) ^ (n + 1)) (b := (1 / 2 : ℝ) ^ n)
      (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)))
    rw [pow_succ]; ring
  have h4 : (s : ℝ) < t := by exact_mod_cast hst
  linarith

/-- Negative jumps between any two rational times. -/
def NegDense (v : CornerPath) : Prop := ∀ s t : ℚ≥0, s < t → ((t : ℝ≥0) : ℝ≥0∞) < v.1 →
  ∃ n, negativeJump v n ∧ ∃ a, ∃ j, jumpEnumeration v n = some j ∧ j.2 = a ∧ j.1 ∈ Ioc (s : ℝ≥0) t

theorem corner_neg {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ v ∂cornerLaw z, NegDense v := by
  filter_upwards [corner_clock hz, corner_recovery hz] with v h1 h2 s t hst ht
  obtain ⟨u, hu, hneg⟩ := negative_jump (P142.cadlag_side v .left) (h1 t ht .left) (h2 t ht .left)
    (show (s : ℝ≥0) < t by exact_mod_cast hst) le_rfl
  have hJ : IsJump v (u, .left) := ⟨zero_le.trans_lt hu.1, (ENNReal.coe_le_coe.2 hu.2).trans_lt ht, ne_of_lt hneg⟩
  obtain ⟨n, hn⟩ := ((P142.isJumpEnumeration.2 v).1 _).1 hJ
  exact ⟨n, ⟨_, hn, hneg⟩, .left, _, hn, rfl, hu⟩

theorem measurable_neg : MeasurableSet {v : CornerPath | NegDense v} := by
  have hs : ∀ (n : ℕ) (a : Side) (s t : ℚ≥0), MeasurableSet
      {v : CornerPath | ∃ j, jumpEnumeration v n = some j ∧ j.2 = a ∧ j.1 ∈ Ioc (s : ℝ≥0) t} := fun n a s t => by
    simp only [P142.slot_iff _ _ fun r => r ∈ Ioc (s : ℝ≥0) t]
    have h := P142.measurable_code n
    exact ((h.fst (measurableSet_singleton 1)).inter ((h.snd.snd (measurableSet_singleton a)).inter
      (h.snd.fst measurableSet_Ioc)))
  refine measurableSet_setOfPred.2 (Measurable.forall fun s => Measurable.forall fun t =>
    Measurable.imp measurable_const (Measurable.imp ?_ (Measurable.exists fun n => Measurable.and ?_
      (Measurable.exists fun a => measurableSet_setOfPred.1 (hs n a s t)))))
  · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const measurable_fst)
  · exact measurableSet_setOfPred.1 (P156.measurableSet_negative n)

/-- As `P1376.fan_clock`. -/
theorem fan_neg {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : S48.TreeSpace Ω} {Φ : S48.FanSpace T Z}
    (h : S48.IsFan Φ) : ∀ᵐ z ∂Φ.law, ∀ a, NegDense (Φ.path z a) := by
  have h1 : ∀ᵐ v ∂uniformSplitLaw 1, NegDense v := by
    have h : uniformSplitLaw 1 {v : CornerPath | NegDense v}ᶜ = 0 := by
      have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) :=
        (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
      rw [uniformSplitLaw, Measure.bind_apply measurable_neg.compl hk.aemeasurable]
      refine (setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_).trans lintegral_zero
      have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := by
        constructor
        · simpa using hu.1
        · simpa using hu.2
      have h1 : {v : CornerPath | NegDense v} ∈ ae (cornerLaw (1 * u, 1 * (1 - u))) := corner_neg hz
      exact mem_ae_iff.1 h1
    exact mem_ae_iff.2 h
  rw [← (P488.path_law h.1).map_eq] at h1
  exact ae_all_iff.2 fun a => ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable
    ((P660.node_law h a).ae_le (ae_of_ae_map h.1.2.2.1.aemeasurable h1))

#print axioms fan_neg
end CriticalFK.P1567
