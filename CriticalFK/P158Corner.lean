import CriticalFK.P158Grid

/-! The stopped grid sums read on the corner law, and the choice of the parameters. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P158
open F04 P156

variable {η η' r t : ℝ} {δ : ℝ≥0} {P : Measure CadlagPath} {Q : Measure LifetimePath} {z : ℝ × ℝ}

/-- Lower bound of the terminal value. -/
def cc (t η η' : ℝ) : ℝ := 4 * η' ^ 2 / (4 * η' ^ 2 + t ^ 2) * phi (η ^ 2 + t ^ 2)

lemma cc_pos (hη' : 0 < η') : 0 < cc t η η' := by
  have : 0 < phi (η ^ 2 + t ^ 2) := phi_pos (by positivity)
  unfold cc; positivity

lemma cc_le (ht : 0 < t) (hη' : 0 < η') {s : ℝ} (h1 : 2 * η' ≤ s) (h2 : s ≤ η) :
    cc t η η' ≤ s ^ 2 * Gt t s := by
  have hs : 0 < s := by linarith
  have h0 := sq_pos ht s
  rw [Gt, gk_eq h0]
  have e : s ^ 2 * (phi (s ^ 2 + t ^ 2) / (s ^ 2 + t ^ 2)) = s ^ 2 / (s ^ 2 + t ^ 2) * phi (s ^ 2 + t ^ 2) := by
    ring
  rw [e]
  have a1 : phi (η ^ 2 + t ^ 2) ≤ phi (s ^ 2 + t ^ 2) := phi_anti h0.le (by gcongr)
  have a2 : 4 * η' ^ 2 / (4 * η' ^ 2 + t ^ 2) ≤ s ^ 2 / (s ^ 2 + t ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) h0]
    have : 4 * η' ^ 2 ≤ s ^ 2 := by nlinarith
    nlinarith [sq_nonneg t]
  have := phi_pos (show 0 ≤ η ^ 2 + t ^ 2 by positivity)
  exact mul_le_mul a2 a1 this.le (by positivity)

lemma stp_transfer (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant) (hQ : IsCornerTransform P z Q)
    (ht : 0 < t) (hη' : 0 < η') (k : ℕ) :
    ∫⁻ v in {v | (((k : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) < v.1}, stp η η' r δ k v.2.val ∂Q ≤
      ENNReal.ofReal (pr z ^ 2 / cc t η η') * Dk P z η η' r δ t k := by
  have hc := cc_pos (t := t) (η := η) hη'
  have h := corner_prefix hP hz hQ (k * δ) (meas_stp (η := η) (η' := η') (r := r) (δ := δ) k)
  have e1 : ∀ y : CoordinatePath, stp η η' r δ k (stoppedPrefix (k * δ) y) = stp η η' r δ k y :=
    fun y => stp_congr (prefix_grid k y)
  simp only [e1] at h
  rw [h, div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [Dk, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  change _ * stp η η' r δ k (translatedPath z w) ≤ _
  set y := translatedPath z w with hy
  by_cases hk : okk η η' δ k y ∧ pr (y (k * δ)) < η
  · have h1 := hk.1.1 k le_rfl
    have hS : 2 * η' ≤ pr (y (k * δ)) := by unfold pr; linarith [h1.1, h1.2]
    have hS0 : 0 < pr (y (k * δ)) := by linarith
    have h2 := cc_le (t := t) ht hη' hS hk.2.le
    rw [mul_left_comm, mul_comm]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_mul (by positivity)]
    split_ifs
    · refine ENNReal.ofReal_le_ofReal ?_
      change 1 / (pr (y (k * δ))) ^ 2 ≤ _
      rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) hc]
      linarith
    · exact zero_le
  · have : stp η η' r δ k y = 0 := ite_eq_right hk
    rw [this]; simp

/-- The grid functional on the corner side. -/
def HH (η η' r : ℝ) (δ : ℝ≥0) (N : ℕ) (v : LifetimePath) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range N, {v : LifetimePath | (((k : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) < v.1}.indicator
    (fun v => stp η η' r δ k v.2.val) v

lemma meas_life (a : ℝ≥0) : MeasurableSet {v : LifetimePath | (a : ℝ≥0∞) < v.1} :=
  measurableSet_lt measurable_const measurable_fst

lemma meas_term (k : ℕ) : Measurable ({v : LifetimePath | (((k : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) < v.1}.indicator
    (fun v : LifetimePath => stp η η' r δ k v.2.val)) := by
  have h : Measurable fun v : LifetimePath => stp η η' r δ k v.2.val :=
    (meas_stp k).comp (measurable_subtype_coe.comp measurable_snd)
  exact h.indicator (meas_life _)

lemma meas_HH (N : ℕ) : Measurable (HH η η' r δ N) :=
  Finset.measurable_fun_sum _ fun k _ => meas_term k

lemma HH_int (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant) (hQ : IsCornerTransform P z Q)
    (hδ : 0 < δ) (ht : 0 < t) (hst : sc δ ≤ t) (hr : 0 ≤ r) (hη' : 0 < η') (hη : 0 < η) (N : ℕ) :
    ∫⁻ v, HH η η' r δ N v ∂Q ≤ ENNReal.ofReal
      ((phi (pr z ^ 2) + pr z ^ 2 * (N * (δ * er t η η' r δ))) / cc t η η') := by
  have hc := cc_pos (t := t) (η := η) hη'
  have hS : 0 < pr z := add_pos hz.1 hz.2
  have he0 := er_nonneg (η := η) (η' := η') (δ := δ) ht hr
  unfold HH
  rw [lintegral_finsetSum _ fun k _ => meas_term k]
  simp only [lintegral_indicator (meas_life _)]
  calc _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (pr z ^ 2 / cc t η η') * Dk P z η η' r δ t k :=
        Finset.sum_le_sum fun k _ => stp_transfer hP hz hQ ht hη' k
    _ = ENNReal.ofReal (pr z ^ 2 / cc t η η') * ∑ k ∈ Finset.range N, Dk P z η η' r δ t k := by
        rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (pr z ^ 2 / cc t η η') * _ :=
        mul_le_mul_right (sum_stop hP hδ ht hst hr hη' hη N) _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div]
        gcongr
        rw [mul_add]
        gcongr
        rw [phi_eq (by positivity)]
        gcongr
        exact gk_anti (by positivity) (by nlinarith [sq_nonneg t])

/-- Choice of the parameters for given `η`, `η'`, `T`. -/
theorem stage (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant) (hQ : IsCornerTransform P z Q)
    (hη' : 0 < η') (hη : 0 < η) {T : ℝ≥0} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∫⁻ v, liminf (fun n => HH η η' r (mesh T n) (n + 1) v) atTop ∂Q ≤
      ENNReal.ofReal (phi (pr z ^ 2) / phi (η ^ 2) + ε) := by
  -- first `t`
  have hph : 0 < phi (η ^ 2) := phi_pos (sq_nonneg _)
  set g : ℝ → ℝ := fun t => (phi (pr z ^ 2) + pr z ^ 2 * (T * (16 * Real.pi * t / η ^ 4 + t))) / cc t η η' with hg
  have hlim : Tendsto g (𝓝 0) (𝓝 (phi (pr z ^ 2) / phi (η ^ 2))) := by
    have c1 : ContinuousAt (fun t : ℝ => phi (η ^ 2 + t ^ 2)) 0 := by
      have hf : ContinuousAt (fun t : ℝ => η ^ 2 + t ^ 2) 0 := by fun_prop
      have hp : ContinuousAt phi (η ^ 2 + (0 : ℝ) ^ 2) :=
        phi_cont.continuousAt (Ici_mem_nhds (by positivity))
      exact hp.comp (f := fun t : ℝ => η ^ 2 + t ^ 2) hf
    have c2 : ContinuousAt (fun t : ℝ => 4 * η' ^ 2 / (4 * η' ^ 2 + t ^ 2)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
    have c3 : ContinuousAt (fun t : ℝ => cc t η η') 0 := c2.mul c1
    have c4 : ContinuousAt g 0 := ContinuousAt.div (by fun_prop) c3 (cc_pos hη').ne'
    have e : g 0 = phi (pr z ^ 2) / phi (η ^ 2) := by
      have : cc 0 η η' = phi (η ^ 2) := by
        unfold cc; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [div_self (by positivity), one_mul]
      simp only [hg, this]; simp
    rw [← e]; exact c4
  have hev := (hlim.eventually_lt_const (show phi (pr z ^ 2) / phi (η ^ 2) <
    phi (pr z ^ 2) / phi (η ^ 2) + ε by linarith)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t, hgt, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht : 0 < t := ht
  obtain ⟨ρ, hρ, hD⟩ := eD_small (show 0 < t ^ 3 / 2 by positivity)
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  refine (lintegral_liminf_le fun n => meas_HH _).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  have hm : Tendsto (fun n => (mesh T n : ℝ)) atTop (𝓝 0) := by
    simpa using NNReal.tendsto_coe.2 (mesh_zero T)
  have hsc : Tendsto (fun n => sc (mesh T n)) atTop (𝓝 0) := by
    simpa [sc] using hm.const_mul (Real.pi / 2)
  obtain ⟨n, hn, h1, h2, h3⟩ := (hb.and ((hsc.eventually_lt_const hρ).and
    ((hsc.eventually_lt_const ht).and (hm.eventually_lt_const
      (show 0 < 2 * t ^ 3 * η' ^ 2 by positivity))))).exists
  have hδ := mesh_pos hT n
  refine hn.trans ((HH_int hP hz hQ hδ ht h2.le (half_pos hρ).le hη' hη (n + 1)).trans
    (ENNReal.ofReal_le_ofReal (le_trans ?_ hgt.le)))
  have hc := cc_pos (t := t) (η := η) hη'
  have hN : ((n + 1 : ℕ) : ℝ) * (mesh T n * er t η η' (ρ / 2) (mesh T n)) =
      T * er t η η' (ρ / 2) (mesh T n) := by rw [← mul_assoc, mesh_mul]
  rw [hN]
  simp only [hg]
  gcongr
  have d1 := hD (ρ / 2) (sc (mesh T n)) (half_pos hρ) (half_lt_self hρ) (sc_pos hδ) h1
  have d2 : (∫ h, eD (ρ / 2) (sc (mesh T n)) h) / t ^ 2 ≤ t / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have d3 : (mesh T n : ℝ) / (4 * t ^ 2 * η' ^ 2) ≤ t / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  unfold er; linarith

end CriticalFK.P158
