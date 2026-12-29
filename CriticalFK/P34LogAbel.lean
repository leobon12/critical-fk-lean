import CriticalFK.P34LogKernel
import CriticalFK.P185WeakSpitzerInt

/-! The characteristic function of an integer law with tails `c log j / j²` near zero:
`1 - φ(v) ~ c π v log (1/v)` as `v ↓ 0`. -/

noncomputable section
open Set Filter Topology Asymptotics MeasureTheory
open Real (log cos sin)
namespace CriticalFK.P34

lemma tendsto_neg_log : Tendsto (fun v : ℝ => -log v) (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

lemma id_littleO : (fun v : ℝ => v) =o[𝓝[>] 0] lV := by
  have h : (fun _ : ℝ => (1 : ℝ)) =o[𝓝[>] 0] fun v => -log v :=
    (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_neg_log)))
  have := (isBigO_refl (fun v : ℝ => v) (𝓝[>] 0)).mul_isLittleO h
  have e : lV = fun v => v * -log v := rfl
  rw [e]; simpa only [mul_one] using this

/-- `0 < v ≤ 1` and `1 ≤ log (1/v)` near `0`. -/
lemma small_ev : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v ∧ v ≤ 1 ∧ 1 ≤ -log v := by
  filter_upwards [self_mem_nhdsWithin, tendsto_neg_log.eventually_ge_atTop 1] with v hv h
  have hv' : 0 < v := hv
  refine ⟨hv', ?_, h⟩
  by_contra h1
  have := Real.log_pos (not_le.1 h1)
  linarith

/-- A sequence small against `log j / j²` contributes little against a kernel. -/
lemma abel {K : ℝ → ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hK0 : ∀ v j, 0 ≤ K v j)
    (hs : ∀ᶠ v in 𝓝[>] 0, Summable (fun j => lw j * K v j) ∧ ∑' j, lw j * K v j ≤ D * lV v)
    (hj : ∀ j, (fun v => K v j) =o[𝓝[>] 0] lV) {r : ℕ → ℝ} (hr : r =o[atTop] lw) :
    (∀ᶠ v in 𝓝[>] 0, Summable fun j => |r j| * K v j) ∧
      (fun v => ∑' j, |r j| * K v j) =o[𝓝[>] 0] lV := by
  have main (ε : ℝ) (hε : 0 < ε) : ∃ J : ℕ, ∀ᶠ v in 𝓝[>] 0,
      Summable (fun j => |r j| * K v j) ∧
        ∑' j, |r j| * K v j ≤ ∑ j ∈ Finset.range J, |r j| * K v j + ε * (D * lV v) := by
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (isLittleO_iff.1 hr hε)
    refine ⟨J, hs.mono fun v hv => ?_⟩
    have h1 : HasSum (fun j => if j ∈ Finset.range J then |r j| * K v j else 0)
        (∑ j ∈ Finset.range J, |r j| * K v j) := by
      have : HasSum (fun j => if j ∈ Finset.range J then |r j| * K v j else 0)
          (∑ j ∈ Finset.range J, if j ∈ Finset.range J then |r j| * K v j else 0) :=
        hasSum_sum_of_ne_finset_zero fun j hj => if_neg hj
      rwa [Finset.sum_congr rfl fun j hj => if_pos hj] at this
    have h2 := h1.add (hv.1.hasSum.mul_left ε)
    have hle (j : ℕ) : |r j| * K v j ≤
        (if j ∈ Finset.range J then |r j| * K v j else 0) + ε * (lw j * K v j) := by
      by_cases h : j ∈ Finset.range J
      · rw [if_pos h]
        have := mul_nonneg hε.le (mul_nonneg (lw_nonneg j) (hK0 v j)); linarith
      · rw [if_neg h, zero_add, ← mul_assoc]
        have := hJ j (by simpa using h)
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (lw_nonneg j)] at this
        exact mul_le_mul_of_nonneg_right this (hK0 v j)
    have h3 := Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (hK0 v j)) hle
      h2.summable
    refine ⟨h3, (h3.tsum_le_tsum hle h2.summable).trans ?_⟩
    rw [h2.tsum_eq]
    gcongr
    exact hv.2
  refine ⟨?_, isLittleO_iff.2 fun c hc => ?_⟩
  · obtain ⟨J, hJ⟩ := main 1 one_pos
    exact hJ.mono fun v hv => hv.1
  · obtain ⟨J, hJ⟩ := main (c / (2 * (D + 1))) (by positivity)
    have hF : (fun v => ∑ j ∈ Finset.range J, |r j| * K v j) =o[𝓝[>] 0] lV :=
      IsLittleO.fun_sum fun j _ => (hj j).const_mul_left _
    filter_upwards [hJ, isLittleO_iff.1 hF (half_pos hc), small_ev] with v h1 h2 h3
    have hV : 0 ≤ lV v := mul_nonneg h3.1.le (by linarith)
    rw [Real.norm_of_nonneg hV] at h2 ⊢
    rw [Real.norm_of_nonneg (tsum_nonneg fun j => mul_nonneg (abs_nonneg _) (hK0 v j))]
    have h4 := (le_abs_self _).trans h2
    have h5 : c / (2 * (D + 1)) * (D * lV v) ≤ c / 2 * lV v := by
      have : c / (2 * (D + 1)) * D ≤ c / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      calc _ = c / (2 * (D + 1)) * D * lV v := by ring
        _ ≤ _ := by gcongr
    linarith [h1.2]

/-! ### The two kernels -/

lemma cos_ratio : Tendsto (fun v => (∑' j : ℕ, lw j * (1 - cos (j * v))) / lV v) (𝓝[>] 0)
    (𝓝 (Real.pi / 2)) := by
  have h1 : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h2 := (h1.div_const 4).add ((tendsto_inv_atTop_zero.comp tendsto_neg_log).const_mul 18)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (by simpa using h2)
  filter_upwards [small_ev] with v hv
  have hL : 0 < -log v := by linarith [hv.2.2]
  have hV : 0 < lV v := mul_pos hv.1 hL
  have h3 := (cos_weight hv.1 hv.2.1).2
  rw [Real.dist_eq]
  have e : (∑' j : ℕ, lw j * (1 - cos (j * v))) / lV v - Real.pi / 2 =
      (∑' j : ℕ, lw j * (1 - cos (j * v)) - -log v * (Real.pi * v / 2 - v ^ 2 / 4)) / lV v
        + -(v / 4) := by
    have hv0 := hv.1.ne'
    have hl0 : log v ≠ 0 := by intro h; rw [h] at hL; simp at hL
    generalize (∑' j : ℕ, lw j * (1 - cos (j * v))) = S
    rw [lV]; field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_of_pos (by linarith [hv.1] : 0 < v / 4), abs_div, abs_of_pos hV, add_comm]
  gcongr
  rw [div_le_iff₀ hV]
  refine h3.trans (le_of_eq ?_)
  have hl0 : log v ≠ 0 := by intro h; rw [h] at hL; simp at hL
  rw [lV]; field_simp

lemma cos_kernel {r : ℕ → ℝ} (hr : r =o[atTop] lw) :
    (∀ᶠ v : ℝ in 𝓝[>] 0, Summable fun j : ℕ => |r j| * (1 - cos (j * v))) ∧
      (fun v : ℝ => ∑' j : ℕ, |r j| * (1 - cos (j * v))) =o[𝓝[>] 0] lV := by
  refine abel (K := fun v j => 1 - cos (j * v)) (D := Real.pi / 2 + 1) (by positivity)
    (fun v j => by have := Real.cos_le_one (j * v); linarith) ?_ (fun j => ?_) hr
  · filter_upwards [small_ev, cos_ratio.eventually_le_const (lt_add_one _)] with v hv h
    have hV : 0 < lV v := mul_pos hv.1 (by linarith [hv.2.2])
    exact ⟨(cos_weight hv.1 hv.2.1).1, (div_le_iff₀ hV).1 h⟩
  · refine IsBigO.trans_isLittleO (IsBigO.of_bound ((j : ℝ) ^ 2 / 2) ?_) id_littleO
    filter_upwards [small_ev] with v hv
    rw [Real.norm_of_nonneg (by have := Real.cos_le_one (j * v); linarith),
      Real.norm_of_nonneg hv.1.le]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := j * v)
    have h2 : (j : ℝ) ^ 2 / 2 * v ^ 2 ≤ (j : ℝ) ^ 2 / 2 * v := by
      gcongr; nlinarith [hv.1, hv.2.1]
    nlinarith

lemma tail_kernel {r : ℕ → ℝ} (hr : r =o[atTop] lw) :
    (∀ᶠ v : ℝ in 𝓝[>] 0, Summable fun j : ℕ => |r j| * (if 1 < j * v then 1 else 0)) ∧
      (fun v : ℝ => ∑' j : ℕ, |r j| * (if 1 < j * v then 1 else 0)) =o[𝓝[>] 0] lV := by
  refine abel (K := fun v j => if 1 < j * v then 1 else 0) (D := 12) (by positivity)
    (fun v j => by split_ifs <;> norm_num) ?_ (fun j => ?_) hr
  · filter_upwards [small_ev] with v hv
    exact tail_weight hv.1 hv.2.2
  · have h : Tendsto (fun v : ℝ => (j : ℝ) * v) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul (j : ℝ)
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine (isLittleO_zero lV _).congr' ?_ EventuallyEq.rfl
    filter_upwards [h.eventually_le_const one_pos] with v hv
    rw [if_neg (not_lt.2 hv)]

/-- `sin` against the truncated identity. -/
lemma sin_split {x : ℝ} (hx : 0 ≤ x) :
    |sin x - (if x ≤ 1 then x else 0)| ≤ (1 - cos x) + (if 1 < x then 1 else 0) := by
  by_cases h : x ≤ 1
  · rw [if_pos h, if_neg (not_lt.2 h), add_zero, abs_sub_comm, abs_of_nonneg (by
      have := Real.sin_le hx; linarith)]
    rcases hx.eq_or_lt with rfl | hx
    · simp
    have h1 := Real.sin_gt_sub_cube hx
    have hπ := Real.pi_gt_three
    have hπ2 := Real.pi_lt_d2
    have h2 := Real.cos_le_one_sub_mul_cos_sq (x := x) (by rw [abs_of_pos hx]; linarith)
    have h3 : 1 / 6 ≤ 2 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have h4 : 1 / 6 * x ^ 2 ≤ 2 / Real.pi ^ 2 * x ^ 2 := by gcongr
    have h5 : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one hx.le h (by norm_num)
    linarith
  · rw [if_neg h, if_pos (not_le.1 h), sub_zero]
    have := Real.abs_sin_le_one x
    have := Real.cos_le_one x
    linarith

end CriticalFK.P34
