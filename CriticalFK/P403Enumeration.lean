import CriticalFK.S21StatementsErasure
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! P403: subleading cost of the erasure bins and of the sharing partitions
(p. 200). Sharing: disjointness of the groups is dropped, so the weighted sum
is at most `∏ (1 + w a) ≤ exp (∑ w a)`. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
open Filter
namespace CriticalFK.P403
open CriticalFK.S21

lemma geom_le {a : ℝ} (ha : 0 < a) (b : ℕ) :
    ∑ i : Fin (b + 1), Real.exp (-a * i) ≤ 1 + 1 / a := by
  have hq : Real.exp (-a) ≤ 1 / (1 + a) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp a])
  have hlt : 1 / (1 + a) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h1 : ∑ i : Fin (b + 1), Real.exp (-a * i) = ∑ i ∈ Finset.range (b + 1), Real.exp (-a) ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.exp (-a * i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h1]
  have h2 := (summable_geometric_of_lt_one (Real.exp_pos (-a)).le (hq.trans_lt hlt)).sum_le_tsum
    (Finset.range (b + 1)) (fun i _ => by positivity)
  rw [tsum_geometric_of_lt_one (Real.exp_pos (-a)).le (hq.trans_lt hlt)] at h2
  refine h2.trans ?_
  have h3 : a / (1 + a) ≤ 1 - Real.exp (-a) := by
    have : a / (1 + a) = 1 - 1 / (1 + a) := by field_simp; ring
    linarith
  calc (1 - Real.exp (-a))⁻¹ ≤ (a / (1 + a))⁻¹ := inv_anti₀ (by positivity) h3
    _ = 1 + 1 / a := by field_simp; ring

lemma binCount_le {a : ℝ} (ha : 0 < a) (m b : ℕ) :
    (binCount m b : ℝ) ≤ Real.exp (a * b + m * Real.log (1 + 1 / a)) := by
  have hp : 0 < 1 + 1 / a := by positivity
  have h1 : (binCount m b : ℝ) ≤ ∑ v : Fin m → Fin (b + 1),
      Real.exp (a * b) * ∏ e, Real.exp (-a * (v e : ℕ)) := by
    unfold binCount
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine (Finset.sum_le_sum fun v hv => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity)
    have hv' : ((∑ e, (v e : ℕ) : ℕ) : ℝ) ≤ b := by
      exact_mod_cast (Finset.mem_filter.1 hv).2
    rw [← Real.exp_sum, ← Real.exp_add, Nat.cast_one, ← Finset.mul_sum]
    apply Real.one_le_exp
    push_cast at hv'
    nlinarith
  refine h1.trans ?_
  rw [← Finset.mul_sum, ← Fintype.sum_pow (fun i : Fin (b + 1) => Real.exp (-a * (i : ℕ))),
    Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Real.exp_nat_mul, Real.exp_log hp]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (geom_le ha b) m

/-- Error function of the bin count. -/
def binErr (ε a : ℝ) : ℝ := a * ε + a * Real.log (a + 1) - a * Real.log a

lemma binErr_tendsto (ε : ℝ) : Tendsto (binErr ε) (𝓝 0) (𝓝 0) := by
  have h1 : ContinuousAt (fun a : ℝ => Real.log (a + 1)) 0 :=
    (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
  have h : ContinuousAt (binErr ε) 0 :=
    ((continuousAt_id.mul continuousAt_const).add (continuousAt_id.mul h1)).sub
      Real.continuous_mul_log.continuousAt
  simpa [binErr, ContinuousAt] using h

lemma bins (ε : ℝ) (hε : 0 < ε) (N : ℕ → ℝ) (m : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 0)) :
    ∃ η : ℕ → ℝ, UniformError η ∧ ∀ᶠ n in atTop, ∀ H : ℝ, N n ≤ H →
      (binCount (m n) ⌊ε * H⌋₊ : ℝ) ≤ Real.exp (η n * H) := by
  set a : ℕ → ℝ := fun n => (m n : ℝ) / N n + 1 / N n with ha
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have : Tendsto (fun n => 1 / N n) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hN
    simpa [ha] using hm.add this
  refine ⟨fun n => |binErr ε (a n)|, ⟨fun n => abs_nonneg _, ?_⟩, ?_⟩
  · simpa using ((binErr_tendsto ε).comp ha0).abs
  filter_upwards [hN.eventually_gt_atTop 0] with n hn H hH
  have hH0 : 0 < H := hn.trans_le hH
  have hap : 0 < a n := by simp only [ha]; positivity
  refine (binCount_le hap _ _).trans (Real.exp_le_exp.2 ?_)
  have hl : Real.log (1 + 1 / a n) = Real.log (a n + 1) - Real.log (a n) := by
    rw [← Real.log_div (by linarith) hap.ne']; congr 1; field_simp
  have hl0 : 0 ≤ Real.log (1 + 1 / a n) :=
    Real.log_nonneg (by linarith [show 0 < 1 / a n by positivity])
  have hmH : (m n : ℝ) ≤ a n * H := by
    have h1 : a n * N n = m n + 1 := by simp only [ha]; field_simp
    have h2 := mul_le_mul_of_nonneg_left hH hap.le
    linarith
  have hfl : (⌊ε * H⌋₊ : ℝ) ≤ ε * H := Nat.floor_le (by positivity)
  calc a n * (⌊ε * H⌋₊ : ℝ) + m n * Real.log (1 + 1 / a n)
      ≤ a n * (ε * H) + a n * H * Real.log (1 + 1 / a n) :=
        add_le_add (mul_le_mul_of_nonneg_left hfl hap.le) (mul_le_mul_of_nonneg_right hmH hl0)
    _ = binErr ε (a n) * H := by rw [hl]; unfold binErr; ring
    _ ≤ |binErr ε (a n)| * H := mul_le_mul_of_nonneg_right (le_abs_self _) hH0.le

/-- Every member is within the span of every other member. -/
lemma depth_le_span {m : ℕ} (depth : Fin m → ℕ) {a : Finset (Fin m)} {e f : Fin m}
    (he : e ∈ a) (hf : f ∈ a) : depth f ≤ depth e + groupSpan depth a := by
  have hne : a.Nonempty := ⟨e, he⟩
  unfold groupSpan
  rw [dif_pos hne]
  have h1 : depth f ≤ a.sup depth := Finset.le_sup hf
  have h2 : (a.image depth).min' (hne.image depth) ≤ depth e :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)
  omega

/-- Number of groups through `e` whose span is `k` strides. -/
lemma groups_card {m D K φ : ℕ} (hK : 0 < K) (depth : Fin m → ℕ)
    (hφ : ∀ e, depth e % K = φ)
    (hD : ∀ j, (Finset.univ.filter fun e => depth e = j).card ≤ D) (e : Fin m) (k : ℕ) :
    (Finset.univ.filter fun a : Finset (Fin m) => e ∈ a ∧ groupSpan depth a / K = k).card ≤
      2 ^ (D * (2 * k + 1)) := by
  set W : Finset (Fin m) := Finset.univ.filter fun f =>
    depth f / K ∈ Finset.Icc (depth e / K - k) (depth e / K + k) with hW
  have hsub : (Finset.univ.filter fun a : Finset (Fin m) =>
      e ∈ a ∧ groupSpan depth a / K = k) ⊆ W.powerset := by
    intro a ha
    obtain ⟨-, hea, hk⟩ := Finset.mem_filter.1 ha
    rw [Finset.mem_powerset]
    intro f hf
    have key : ∀ x y : Fin m, x ∈ a → y ∈ a → depth y / K ≤ depth x / K + k := by
      intro x y hx hy
      have h := depth_le_span depth hx hy
      have e1 := Nat.div_add_mod (depth x) K
      have e2 := Nat.div_add_mod (depth y) K
      rw [hφ] at e1 e2
      have h3 : K * (depth y / K) ≤ K * (depth x / K) + groupSpan depth a := by omega
      have h4 := Nat.div_le_div_right (c := K) h3
      rwa [Nat.mul_div_cancel_left _ hK, Nat.mul_add_div hK, hk] at h4
    have h1 := key e f hea hf
    have h2 := key f e hf hea
    simp only [hW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    generalize depth e / K = u at h1 h2 ⊢
    generalize depth f / K = v at h1 h2 ⊢
    omega
  have hWc : W.card ≤ D * (2 * k + 1) := by
    have h1 : W.card ≤ D * (Finset.Icc (depth e / K - k) (depth e / K + k)).card := by
      refine Finset.card_le_mul_card_image_of_maps_to
        (f := fun f => depth f / K) (fun f hf => (Finset.mem_filter.1 hf).2) D ?_
      intro j _
      refine (Finset.card_le_card ?_).trans (hD (K * j + φ))
      intro f hf
      have hf2 := (Finset.mem_filter.1 hf).2
      have e1 := Nat.div_add_mod (depth f) K
      rw [hφ, hf2] at e1
      simp [e1]
    refine h1.trans (Nat.mul_le_mul_left D ?_)
    rw [Nat.card_Icc]; omega
  calc _ ≤ W.powerset.card := Finset.card_le_card hsub
    _ = 2 ^ W.card := Finset.card_powerset W
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hWc

/-- Total weight of the groups through one label. -/
lemma groups_weight {m D K φ : ℕ} {c g : ℝ} (hc : 0 < c) (hg : 0 < g) (hK : 0 < K)
    (hq : Real.exp (-(c * g * K)) ≤ (1 / 2) ^ (2 * D + 1)) (depth : Fin m → ℕ)
    (hφ : ∀ e, depth e % K = φ)
    (hD : ∀ j, (Finset.univ.filter fun e => depth e = j).card ≤ D) (e : Fin m) :
    ∑ a ∈ Finset.univ.filter (fun a : Finset (Fin m) => e ∈ a),
      Real.exp (-c * g * groupSpan depth a) ≤ 2 ^ (D + 1) := by
  set q := Real.exp (-(c * g * K)) with hqd
  set A := Finset.univ.filter (fun a : Finset (Fin m) => e ∈ a)
  have h1 : ∀ a ∈ A, Real.exp (-c * g * groupSpan depth a) ≤ q ^ (groupSpan depth a / K) := by
    intro a _
    rw [hqd, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have h : ((groupSpan depth a / K : ℕ) : ℝ) * K ≤ groupSpan depth a := by
      exact_mod_cast Nat.div_mul_le_self _ _
    have := mul_le_mul_of_nonneg_left h (mul_pos hc hg).le
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  set T := A.image fun a => groupSpan depth a / K
  rw [← Finset.sum_fiberwise_of_maps_to (t := T)
    (g := fun a => groupSpan depth a / K) (fun a ha => Finset.mem_image_of_mem _ ha)]
  have h2 : ∀ k ∈ T, ∑ a ∈ A.filter (fun a => groupSpan depth a / K = k),
      q ^ (groupSpan depth a / K) ≤ 2 ^ D * (1 / 2 : ℝ) ^ k := by
    intro k _
    rw [Finset.sum_congr rfl (g := fun _ => q ^ k)
      (fun a ha => by rw [(Finset.mem_filter.1 ha).2]), Finset.sum_const, nsmul_eq_mul]
    have hc' : ((A.filter fun a => groupSpan depth a / K = k).card : ℝ) ≤
        2 ^ (D * (2 * k + 1)) := by
      have := groups_card hK depth hφ hD e k
      rw [← Finset.filter_filter] at this
      exact_mod_cast this
    calc _ ≤ (2 : ℝ) ^ (D * (2 * k + 1)) * ((1 / 2) ^ (2 * D + 1)) ^ k :=
          mul_le_mul hc' (pow_le_pow_left₀ (Real.exp_pos _).le hq k)
            (by positivity) (by positivity)
      _ = 2 ^ D * (1 / 2 : ℝ) ^ k := by
          have e1 : D * (2 * k + 1) = D + 2 * D * k := by ring
          have e2 : ((1 / 2 : ℝ) ^ (2 * D + 1)) ^ k = (1 / 2) ^ (2 * D * k) * (1 / 2) ^ k := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
          rw [e1, e2, pow_add]
          have : (2 : ℝ) ^ (2 * D * k) * (1 / 2) ^ (2 * D * k) = 1 := by
            rw [← mul_pow]; norm_num
          calc _ = 2 ^ D * ((2 : ℝ) ^ (2 * D * k) * (1 / 2) ^ (2 * D * k)) * (1 / 2) ^ k := by ring
            _ = _ := by rw [this, mul_one]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum, pow_succ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (summable_geometric_two.sum_le_tsum T (fun _ _ => by positivity)).trans
    tsum_geometric_two.le

lemma sharing (D : ℕ) (c g : ℝ) (hc : 0 < c) (hg : 0 < g) :
    ∃ K₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, K₀ ≤ K → 0 < K →
      ∀ (m φ : ℕ) (depth : Fin m → ℕ),
      (∀ e, depth e % K = φ) →
      (∀ j, (Finset.univ.filter fun e => depth e = j).card ≤ D) →
      sharingSum depth c g ≤ Real.exp (C * m) := by
  have hcg : 0 < c * g := mul_pos hc hg
  refine ⟨⌈(2 * D + 1 : ℕ) * Real.log 2 / (c * g)⌉₊, 2 ^ (D + 1), by positivity, ?_⟩
  intro K hK₀ hK m φ depth hφ hD
  have hq : Real.exp (-(c * g * K)) ≤ (1 / 2 : ℝ) ^ (2 * D + 1) := by
    have h1 : (2 * D + 1 : ℕ) * Real.log 2 / (c * g) ≤ K :=
      (Nat.le_ceil _).trans (by exact_mod_cast hK₀)
    rw [div_le_iff₀ hcg] at h1
    have h2 : (1 / 2 : ℝ) ^ (2 * D + 1) = Real.exp (-((2 * D + 1 : ℕ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
    rw [h2]
    apply Real.exp_le_exp.2
    linarith
  set w : Finset (Fin m) → ℝ := fun a => Real.exp (-c * g * groupSpan depth a) with hw
  have hw0 : ∀ a, 0 ≤ w a := fun a => (Real.exp_pos _).le
  set NE : Finset (Finset (Fin m)) := Finset.univ.filter fun a => a.Nonempty
  have h1 : sharingSum depth c g ≤ ∑ p ∈ NE.powerset, ∏ a ∈ p, w a := by
    unfold sharingSum
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Finset.prod_nonneg fun a _ => hw0 a
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    rw [Finset.mem_powerset]
    intro a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'.1 a ha⟩
  have h2 : ∑ p ∈ NE.powerset, ∏ a ∈ p, w a = ∏ a ∈ NE, (1 + w a) :=
    (Finset.prod_one_add NE).symm
  have h3 : ∏ a ∈ NE, (1 + w a) ≤ Real.exp (∑ a ∈ NE, w a) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun a _ => by linarith [hw0 a])
      fun a _ => by linarith [Real.add_one_le_exp (w a)]
  have h4 : ∑ a ∈ NE, w a ≤ ∑ e : Fin m, ∑ a ∈ Finset.univ.filter (fun a => e ∈ a), w a := by
    simp_rw [NE, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with ha
    · obtain ⟨e, he⟩ := ha
      refine le_trans ?_ (Finset.single_le_sum (f := fun e => if e ∈ a then w a else 0)
        (fun e _ => by split_ifs <;> simp [hw0]) (Finset.mem_univ e))
      simp [he]
    · exact Finset.sum_nonneg fun e _ => by split_ifs <;> simp [hw0]
  have h5 : ∑ e : Fin m, ∑ a ∈ Finset.univ.filter (fun a => e ∈ a), w a ≤ 2 ^ (D + 1) * m := by
    refine (Finset.sum_le_sum fun e _ => groups_weight hc hg hK hq depth hφ hD e).trans ?_
    simp [mul_comm]
  exact h1.trans (h2.le.trans (h3.trans (Real.exp_le_exp.2 (h4.trans h5))))

theorem ErasureEnumeration_of : CriticalFK.S21.ErasureEnumeration :=
  ⟨bins, fun D c g _ hc hg => sharing D c g hc hg⟩

end CriticalFK.P403
