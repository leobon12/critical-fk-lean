import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.CompactOpen
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! P285, 3: the limit for one sample. A chain is given by arrays: labels `u`, lengths `x`, `y` of the two banks, `z` the
one along which positions are read, tests `G`; `Val` is the integrand of `Q3_chain_limit`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P285

/-- (position, shift, factor). -/
abbrev Par : Type := ℝ × (ℝ × ℝ)

/-- Total length. -/
def tot (x : ℕ → ℝ) : ℝ≥0∞ := ∑' m, ENNReal.ofReal (x m)
/-- Length before the label `v`. -/
def bef (u z : ℕ → ℝ) (v : ℝ) : ℝ≥0∞ := ∑' j, if u j < v then ENNReal.ofReal (z j) else 0
/-- The argument of the test number `m`; `R` is the scaling factor. -/
def par (k R : ℝ) (u z : ℕ → ℝ) (m : ℕ) : Par := ((bef u z (u m)).toReal * R, (k * Real.log R, R))
/-- The exponent. -/
def enr (k R : ℝ) (u z : ℕ → ℝ) (G : ℕ → C(Par, ℝ)) : ℝ≥0∞ := ∑' m, ENNReal.ofReal (G m (par k R u z m))
/-- The integrand. -/
def Val (f : ℝ → ℝ) (T k b : ℝ) (u x y z : ℕ → ℝ) (G : ℕ → C(Par, ℝ)) : ℝ :=
  (tot x ^ (-b)).toReal * (f ((tot y).toReal * (T / (tot x).toReal)) *
    Real.exp (-(enr k (T / (tot x).toReal) u z G).toReal))

/-- Closeness in `ℝ≥0∞` with an error which tends to 0. -/
theorem tendsto_close {a d : ℕ → ℝ≥0∞} {a₀ : ℝ≥0∞} (hd : Tendsto d atTop (𝓝 0))
    (h1 : ∀ n, a n ≤ a₀ + d n) (h2 : ∀ n, a₀ ≤ a n + d n) (ha : a₀ ≠ ⊤) : Tendsto a atTop (𝓝 a₀) := by
  have u1 : Tendsto (fun n => a₀ + d n) atTop (𝓝 a₀) := by simpa using tendsto_const_nhds.add hd
  have u2 : Tendsto (fun n => a₀ - d n) atTop (𝓝 a₀) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := a₀)) hd (Or.inl ha)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le u2 u1 (fun n => tsub_le_iff_right.2 (h2 n)) h1

theorem ofReal_near (a b : ℝ) : ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal |a - b| :=
  (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (a - b)])).trans ENNReal.ofReal_add_le

/-- `ℓ¹` distance. -/
def dst (x x₀ : ℕ → ℝ) : ℝ≥0∞ := ∑' m, ENNReal.ofReal |x m - x₀ m|

theorem part_near (p : ℕ → Prop) (x x₀ : ℕ → ℝ) :
    (∑' m, if p m then ENNReal.ofReal (x m) else 0) ≤ (∑' m, if p m then ENNReal.ofReal (x₀ m) else 0) + dst x x₀ := by
  rw [dst, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun m => ?_
  split_ifs
  · exact ofReal_near _ _
  · exact zero_le

theorem dst_comm (x x₀ : ℕ → ℝ) : dst x x₀ = dst x₀ x := by unfold dst; simp only [abs_sub_comm]

theorem part_tendsto (p : ℕ → Prop) {x : ℕ → ℕ → ℝ} {x₀ : ℕ → ℝ} (hd : Tendsto (fun n => dst (x n) x₀) atTop (𝓝 0))
    (h0 : tot x₀ ≠ ⊤) : Tendsto (fun n => ∑' m, if p m then ENNReal.ofReal (x n m) else 0) atTop
      (𝓝 (∑' m, if p m then ENNReal.ofReal (x₀ m) else 0)) := by
  refine tendsto_close hd (fun n => part_near p _ _) (fun n => dst_comm (x n) x₀ ▸ part_near p _ _)
    (ne_top_of_le_ne_top h0 (ENNReal.tsum_le_tsum fun m => ?_))
  split_ifs
  · exact le_rfl
  · exact zero_le

theorem tot_tendsto {x : ℕ → ℕ → ℝ} {x₀ : ℕ → ℝ} (hd : Tendsto (fun n => dst (x n) x₀) atTop (𝓝 0))
    (h0 : tot x₀ ≠ ⊤) : Tendsto (fun n => tot (x n)) atTop (𝓝 (tot x₀)) := by
  simpa [tot] using part_tendsto (fun _ => True) hd h0

theorem abs_le_dst (x x₀ : ℕ → ℝ) (m : ℕ) : ENNReal.ofReal |x m - x₀ m| ≤ dst x x₀ :=
  ENNReal.le_tsum (f := fun m => ENNReal.ofReal |x m - x₀ m|) m

/-- From the lengths cut off at 1 to the lengths. -/
theorem cut_dst {x : ℕ → ℕ → ℝ} {x₀ : ℕ → ℝ} (hp : ∀ m, Tendsto (fun n => x n m) atTop (𝓝 (x₀ m)))
    (hd : Tendsto (fun n => dst (fun m => min (x n m) 1) fun m => min (x₀ m) 1) atTop (𝓝 0))
    (h0 : tot (fun m => min (x₀ m) 1) ≠ ⊤) : Tendsto (fun n => dst (x n) x₀) atTop (𝓝 0) ∧ tot x₀ ≠ ⊤ := by
  have hfin : {m | ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (min (x₀ m) 1)}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top h0 (by simp)
  set F := hfin.toFinset
  have hF : ∀ m ∉ F, x₀ m < 1 / 2 := by
    intro m hm
    rw [Finite.mem_toFinset, mem_ofPred_eq, not_le] at hm
    have h1 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 hm
    rcases min_lt_iff.1 h1 with h | h
    · exact h
    · norm_num at h
  constructor
  · have hev : ∀ᶠ n in atTop, dst (x n) x₀ ≤ (∑ m ∈ F, ENNReal.ofReal |x n m - x₀ m|) +
        dst (fun m => min (x n m) 1) fun m => min (x₀ m) 1 := by
      filter_upwards [hd.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) by simp))] with n hn
      have e : (∑ m ∈ F, ENNReal.ofReal |x n m - x₀ m|) = ∑' m, if m ∈ F then ENNReal.ofReal |x n m - x₀ m| else 0 := by
        rw [tsum_eq_sum (s := F) fun m hm => by simp [hm]]
        exact Finset.sum_congr rfl fun m hm => by simp [hm]
      rw [e]
      unfold dst
      rw [← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun m => ?_
      by_cases hm : m ∈ F
      · simp only [hm, ite_true]; exact le_self_add
      · simp only [hm, ite_false, zero_add]
        have h1 := hF m hm
        have h2 := (abs_le_dst (fun m => min (x n m) 1) (fun m => min (x₀ m) 1) m).trans_lt hn
        have h3 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 h2
        have h4 : min (x₀ m) 1 = x₀ m := min_eq_left (by linarith)
        simp only [h4] at h3 ⊢
        have h5 := (abs_lt.1 h3).2
        have h6 : min (x n m) 1 = x n m := by
          rcases min_choice (x n m) 1 with h | h
          · exact h
          · rw [h] at h5; linarith
        rw [h6]
    have hz : Tendsto (fun n => (∑ m ∈ F, ENNReal.ofReal |x n m - x₀ m|) +
        dst (fun m => min (x n m) 1) fun m => min (x₀ m) 1) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ∑ m ∈ F, ENNReal.ofReal |x n m - x₀ m|) atTop (𝓝 (∑ m ∈ F, 0)) := by
        refine tendsto_finsetSum _ fun m _ => ?_
        have := ((hp m).sub_const (x₀ m)).abs
        rw [sub_self, abs_zero] at this
        simpa using ENNReal.tendsto_ofReal this
      simpa using h1.add hd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz (Eventually.of_forall fun _ => zero_le) hev
  · have h1 : tot x₀ ≤ (∑ m ∈ F, ENNReal.ofReal (x₀ m)) + tot fun m => min (x₀ m) 1 := by
      have e : (∑ m ∈ F, ENNReal.ofReal (x₀ m)) = ∑' m, if m ∈ F then ENNReal.ofReal (x₀ m) else 0 := by
        rw [tsum_eq_sum (s := F) fun m hm => by simp [hm]]
        exact Finset.sum_congr rfl fun m hm => by simp [hm]
      rw [e]; unfold tot
      rw [← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun m => ?_
      by_cases hm : m ∈ F
      · simp only [hm, ite_true]; exact le_self_add
      · simp only [hm, ite_false, zero_add]
        rw [min_eq_left (by linarith [hF m hm])]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, h0⟩) h1
    exact ENNReal.sum_ne_top.2 fun m _ => ENNReal.ofReal_ne_top

/-- **The limit for one sample.** -/
theorem val_tendsto {f : ℝ → ℝ} (hf : Continuous f) {T k b : ℕ → ℝ} {T₀ k₀ b₀ cut : ℝ} (hcut : 0 < cut)
    (hT : Tendsto T atTop (𝓝 T₀)) (hk : Tendsto k atTop (𝓝 k₀)) (hb : Tendsto b atTop (𝓝 b₀)) (hT₀ : 0 < T₀)
    {u : ℕ → ℝ} {x y z : ℕ → ℕ → ℝ} {x₀ y₀ z₀ : ℕ → ℝ} {G : ℕ → ℕ → C(Par, ℝ)} {G₀ : ℕ → C(Par, ℝ)}
    (hG : ∀ m, Tendsto (fun n => G n m) atTop (𝓝 (G₀ m)))
    (dx : Tendsto (fun n => dst (x n) x₀) atTop (𝓝 0)) (tx : tot x₀ ≠ ⊤) (px : tot x₀ ≠ 0)
    (dy : Tendsto (fun n => dst (y n) y₀) atTop (𝓝 0)) (ty : tot y₀ ≠ ⊤)
    (dz : Tendsto (fun n => dst (z n) z₀) atTop (𝓝 0)) (tz : tot z₀ ≠ ⊤)
    (nx : ∀ m, 0 ≤ x₀ m) (ny : ∀ m, 0 ≤ y₀ m)
    (v : ∀ n m p s R, 0 < R → (x n m + y n m) * R ≤ cut → G n m (p, (s, R)) = 0)
    (v₀ : ∀ m p s R, 0 < R → (x₀ m + y₀ m) * R ≤ cut → G₀ m (p, (s, R)) = 0) :
    Tendsto (fun n => Val f (T n) (k n) (b n) u (x n) (y n) (z n) (G n)) atTop (𝓝 (Val f T₀ k₀ b₀ u x₀ y₀ z₀ G₀)) := by
  have hx := tot_tendsto dx tx
  have hxr : Tendsto (fun n => (tot (x n)).toReal) atTop (𝓝 (tot x₀).toReal) := (ENNReal.tendsto_toReal tx).comp hx
  have hyr : Tendsto (fun n => (tot (y n)).toReal) atTop (𝓝 (tot y₀).toReal) :=
    (ENNReal.tendsto_toReal ty).comp (tot_tendsto dy ty)
  have p0 : 0 < (tot x₀).toReal := ENNReal.toReal_pos px tx
  set R₀ := T₀ / (tot x₀).toReal with hR₀
  have R0 : 0 < R₀ := div_pos hT₀ p0
  have hR : Tendsto (fun n => T n / (tot (x n)).toReal) atTop (𝓝 R₀) := hT.div hxr p0.ne'
  have hpar : ∀ m, Tendsto (fun n => par (k n) (T n / (tot (x n)).toReal) u (z n) m) atTop (𝓝 (par k₀ R₀ u z₀ m)) := by
    intro m
    have h1 : Tendsto (fun n => (bef u (z n) (u m)).toReal) atTop (𝓝 (bef u z₀ (u m)).toReal) := by
      refine (ENNReal.tendsto_toReal ?_).comp (part_tendsto (fun j => u j < u m) dz tz)
      refine ne_top_of_le_ne_top tz (ENNReal.tsum_le_tsum fun j => ?_)
      split_ifs
      · exact le_rfl
      · exact zero_le
    exact (h1.mul hR).prodMk_nhds ((hk.mul (hR.log R0.ne')).prodMk_nhds hR)
  have hterm : ∀ m, Tendsto (fun n => ENNReal.ofReal (G n m (par (k n) (T n / (tot (x n)).toReal) u (z n) m))) atTop
      (𝓝 (ENNReal.ofReal (G₀ m (par k₀ R₀ u z₀ m)))) := fun m =>
    ENNReal.tendsto_ofReal ((ContinuousEval.continuous_eval.tendsto (G₀ m, par k₀ R₀ u z₀ m)).comp ((hG m).prodMk_nhds (hpar m)))
  -- the beads which count
  set c₀ := cut / (4 * R₀) with hc₀
  have c0 : 0 < c₀ := by positivity
  have hsum : ∑' m, ENNReal.ofReal (x₀ m + y₀ m) ≠ ⊤ := by
    have : ∑' m, ENNReal.ofReal (x₀ m + y₀ m) = tot x₀ + tot y₀ := by
      unfold tot; rw [← ENNReal.tsum_add]
      exact tsum_congr fun m => ENNReal.ofReal_add (nx m) (ny m)
    rw [this]; exact ENNReal.add_ne_top.2 ⟨tx, ty⟩
  have hfin : {m | ENNReal.ofReal c₀ ≤ ENNReal.ofReal (x₀ m + y₀ m)}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top hsum (by simpa using c0)
  set F := hfin.toFinset
  have hF : ∀ m ∉ F, x₀ m + y₀ m < c₀ := by
    intro m hm
    rw [Finite.mem_toFinset, mem_ofPred_eq, not_le] at hm
    exact (ENNReal.ofReal_lt_ofReal_iff c0).1 hm
  have hc : c₀ * (2 * (2 * R₀)) = cut := by rw [hc₀]; field_simp; ring
  have e₀ : enr k₀ R₀ u z₀ G₀ = ∑ m ∈ F, ENNReal.ofReal (G₀ m (par k₀ R₀ u z₀ m)) := by
    refine tsum_eq_sum fun m hm => ?_
    unfold par
    rw [v₀ m _ _ R₀ R0, ENNReal.ofReal_zero]
    have h1 : (x₀ m + y₀ m) * R₀ ≤ c₀ * R₀ := mul_le_mul_of_nonneg_right (hF m hm).le R0.le
    nlinarith [mul_pos c0 R0]
  have hsmall : ∀ᶠ n in atTop, enr (k n) (T n / (tot (x n)).toReal) u (z n) (G n) =
      ∑ m ∈ F, ENNReal.ofReal (G n m (par (k n) (T n / (tot (x n)).toReal) u (z n) m)) := by
    have hc2 : (0 : ℝ≥0∞) < ENNReal.ofReal (c₀ / 2) := by simpa using c0
    filter_upwards [dx.eventually (gt_mem_nhds hc2), dy.eventually (gt_mem_nhds hc2),
      hR.eventually (lt_mem_nhds R0), hR.eventually (gt_mem_nhds (show R₀ < 2 * R₀ by linarith))] with n h1 h2 h3 h4
    refine tsum_eq_sum fun m hm => ?_
    unfold par
    rw [v n m _ _ _ h3, ENNReal.ofReal_zero]
    have a1 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 ((abs_le_dst (x n) x₀ m).trans_lt h1)
    have a2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 ((abs_le_dst (y n) y₀ m).trans_lt h2)
    have a3 := (abs_lt.1 a1).2
    have a4 := (abs_lt.1 a2).2
    have a5 := hF m hm
    have a6 : x n m + y n m ≤ 2 * c₀ := by linarith
    calc _ ≤ 2 * c₀ * (T n / (tot (x n)).toReal) := mul_le_mul_of_nonneg_right a6 h3.le
      _ ≤ 2 * c₀ * (2 * R₀) := mul_le_mul_of_nonneg_left h4.le (by positivity)
      _ = cut := by rw [← hc]; ring
  have henr : Tendsto (fun n => (enr (k n) (T n / (tot (x n)).toReal) u (z n) (G n)).toReal) atTop
      (𝓝 (enr k₀ R₀ u z₀ G₀).toReal) := by
    rw [e₀]
    refine Tendsto.congr' (hsmall.mono fun n hn => (congrArg ENNReal.toReal hn).symm) ?_
    exact (ENNReal.tendsto_toReal (ENNReal.sum_ne_top.2 fun m _ => ENNReal.ofReal_ne_top)).comp
      (tendsto_finsetSum _ fun m _ => hterm m)
  unfold Val
  refine Tendsto.mul ?_ (((hf.tendsto _).comp (hyr.mul hR)).mul ((Real.continuous_exp.tendsto _).comp henr.neg))
  simp only [← ENNReal.toReal_rpow]
  exact hxr.rpow hb.neg (Or.inl p0.ne')

end CriticalFK.P285
