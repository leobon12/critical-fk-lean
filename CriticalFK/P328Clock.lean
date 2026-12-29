import CriticalFK.P328Exits

/-! P328, part 2: the clock of one path: continuity, strict growth, the inverse, the modulus. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P328
open CriticalFK.S15

/-- weight and level of the `k`-th scale -/
def wt (k : ℕ) : ℝ := (2 : ℝ)^(-((k+1 : ℕ) : ℤ))
def lev (k : ℕ) : ℝ := (2 : ℝ)^(-(k : ℤ))

theorem lev_pos (k : ℕ) : 0 < lev k := by unfold lev; positivity
theorem wt_pos (k : ℕ) : 0 < wt k := by unfold wt; positivity

theorem wt_hasSum : HasSum wt 1 := by
  have h := hasSum_geometric_two.mul_left (1/2 : ℝ)
  have e : wt = fun k : ℕ => (1/2 : ℝ) * (1/2)^k := by
    funext k
    rw [wt, zpow_neg, zpow_natCast, pow_succ, one_div, inv_pow, mul_inv, mul_comm]
  rw [e]
  simpa using h

theorem ic_mono {a b : ℝ} (h : a < b) : Monotone (intervalClock a b) := by
  intro x y hxy
  have h0 : 0 < b - a := sub_pos.2 h
  have : (x-a)/(b-a) ≤ (y-a)/(b-a) := by gcongr
  exact max_le_max le_rfl (min_le_min le_rfl this)

theorem ic_nonneg (a b t : ℝ) : 0 ≤ intervalClock a b t := le_max_left _ _
theorem ic_le_one (a b t : ℝ) : intervalClock a b t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem ic_left {a b t : ℝ} (h : a < b) (ht : t ≤ a) : intervalClock a b t = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

theorem ic_right {a b t : ℝ} (h : a < b) (ht : b ≤ t) : intervalClock a b t = 1 := by
  have : 1 ≤ (t-a)/(b-a) := by rw [le_div_iff₀ (sub_pos.2 h)]; linarith
  rw [intervalClock, min_eq_left this, max_eq_right zero_le_one]

theorem ic_cont (a b : ℝ) : Continuous (intervalClock a b) := by
  unfold intervalClock; fun_prop

variable (γ : Curve ℂ)

theorem comp_lt {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : j ∈ completeExits γ s) :
    greedyTime γ s j < greedyTime γ s (j+1) :=
  greedy_succ_lt γ hs ((lt_terminal_iff γ hs j).1 ((mem_complete γ hs j).1 hj).1)

theorem sc_mono {s : ℝ} (hs : 0 < s) : Monotone (scaleClock γ s) := by
  intro x y hxy
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j hj => ic_mono (comp_lt γ hs hj) hxy) (by positivity)

theorem sc_nonneg (s t : ℝ) : 0 ≤ scaleClock γ s t :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ic_nonneg _ _ _)

theorem sc_le_one (s t : ℝ) : scaleClock γ s t ≤ 1 := by
  have h : ∑ j ∈ completeExits γ s,
      intervalClock (greedyTime γ s j) (greedyTime γ s (j+1)) t ≤ (completeExits γ s).card := by
    refine (Finset.sum_le_sum fun j _ => ic_le_one _ _ t).trans ?_
    simp
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans inv_mul_le_one

theorem sc_cont (s : ℝ) : Continuous (scaleClock γ s) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => ic_cont _ _)

theorem sc_zero {s : ℝ} (hs : 0 < s) : scaleClock γ s 0 = 0 := by
  rw [scaleClock, Finset.sum_eq_zero, mul_zero]
  exact fun j hj => ic_left (comp_lt γ hs hj) (greedy_mem γ hs j).1

/-- A complete exit inside `[t,t']` has the full share of its scale. -/
theorem sc_gain {s t t' : ℝ} (hs : 0 < s) (htt : t ≤ t') {j : ℕ} (hj : j ∈ completeExits γ s)
    (h1 : t ≤ greedyTime γ s j) (h2 : greedyTime γ s (j+1) ≤ t') :
    ((completeExits γ s).card : ℝ)⁻¹ ≤ scaleClock γ s t' - scaleClock γ s t := by
  rw [scaleClock, scaleClock, ← mul_sub, ← Finset.sum_sub_distrib]
  refine le_mul_of_one_le_right (by positivity) ?_
  have h := Finset.single_le_sum (f := fun j =>
    intervalClock (greedyTime γ s j) (greedyTime γ s (j+1)) t' -
      intervalClock (greedyTime γ s j) (greedyTime γ s (j+1)) t)
    (fun i hi => sub_nonneg.2 (ic_mono (comp_lt γ hs hi) htt)) hj
  simp only [ic_right (comp_lt γ hs hj) h2, ic_left (comp_lt γ hs hj) h1, sub_zero] at h
  exact h

theorem un_eq (t : ℝ) : unnormalizedClock γ t = t + ∑' k, wt k * scaleClock γ (lev k) t := rfl

theorem term_le (k : ℕ) (t : ℝ) : wt k * scaleClock γ (lev k) t ≤ wt k :=
  mul_le_of_le_one_right (wt_pos k).le (sc_le_one γ _ _)

theorem term_nonneg (k : ℕ) (t : ℝ) : 0 ≤ wt k * scaleClock γ (lev k) t :=
  mul_nonneg (wt_pos k).le (sc_nonneg γ _ _)

theorem un_summable (t : ℝ) : Summable fun k => wt k * scaleClock γ (lev k) t :=
  Summable.of_nonneg_of_le (term_nonneg γ · t) (term_le γ · t) wt_hasSum.summable

theorem un_cont : Continuous (unnormalizedClock γ) := by
  refine continuous_id.add (continuous_tsum (fun k => continuous_const.mul (sc_cont γ (lev k)))
    wt_hasSum.summable fun k t => ?_)
  change ‖wt k * scaleClock γ (lev k) t‖ ≤ wt k
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg γ k t)]
  exact term_le γ k t

theorem un_zero : unnormalizedClock γ 0 = 0 := by
  rw [un_eq]
  simp [sc_zero γ (lev_pos _)]

theorem un_gain {t t' : ℝ} (h : t ≤ t') (k : ℕ) :
    (t' - t) + wt k * (scaleClock γ (lev k) t' - scaleClock γ (lev k) t) ≤
      unnormalizedClock γ t' - unnormalizedClock γ t := by
  have hs := (un_summable γ t').sub (un_summable γ t)
  have h1 := hs.le_tsum k fun i _ => by
    rw [← mul_sub]
    exact mul_nonneg (wt_pos i).le (sub_nonneg.2 (sc_mono γ (lev_pos i) h))
  rw [(un_summable γ t').tsum_sub (un_summable γ t)] at h1
  rw [un_eq, un_eq, mul_sub]
  linarith

theorem un_strictMono : StrictMono (unnormalizedClock γ) := by
  intro t t' h
  have h1 := un_gain γ h.le 0
  have h2 := mul_nonneg (wt_pos 0).le (sub_nonneg.2 (sc_mono γ (lev_pos 0) h.le))
  linarith

theorem un_one : 1 ≤ unnormalizedClock γ 1 ∧ unnormalizedClock γ 1 ≤ 2 := by
  rw [un_eq]
  have h1 : 0 ≤ ∑' k, wt k * scaleClock γ (lev k) 1 := tsum_nonneg (term_nonneg γ · 1)
  have h2 := (un_summable γ 1).tsum_le_tsum (term_le γ · 1) wt_hasSum.summable
  rw [wt_hasSum.tsum_eq] at h2
  constructor <;> linarith

theorem ex_eq (t : ℝ) : exitClock γ t = unnormalizedClock γ t / unnormalizedClock γ 1 := by
  rw [exitClock, if_pos (by linarith [(un_one γ).1])]

theorem ex_cont : Continuous (exitClock γ) := by
  rw [show exitClock γ = fun t => _ from funext (ex_eq γ)]
  exact (un_cont γ).div_const _

theorem ex_strictMono : StrictMono (exitClock γ) := by
  intro t t' h
  rw [ex_eq, ex_eq]
  exact div_lt_div_of_pos_right (un_strictMono γ h) (by linarith [(un_one γ).1])

theorem ex_zero : exitClock γ 0 = 0 := by rw [ex_eq, un_zero, zero_div]
theorem ex_one : exitClock γ 1 = 1 := by
  rw [ex_eq, div_self (by linarith [(un_one γ).1])]

theorem inverse_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : inverseClock γ (exitClock γ t) = t :=
  IsLeast.csInf_eq ⟨⟨ht, le_rfl⟩, fun _ hx => (ex_strictMono γ).le_iff_le.1 hx.2⟩

theorem retime_spec : ∃ f : Time ≃ₜ Time, StrictMono f ∧
    (∀ u : Time, ((f u : Time) : ℝ) = inverseClock γ u) ∧
    (∀ u : Time, exitClock γ (f u) = u) ∧
    retimedPath γ = γ.comp (⟨f, f.continuous⟩ : C(Time, Time)) := by
  have hm := (ex_strictMono γ).monotone
  let e : Time → Time := fun t => ⟨exitClock γ t,
    by rw [← ex_zero γ]; exact hm t.2.1, by rw [← ex_one γ]; exact hm t.2.2⟩
  have he : StrictMono e := fun a b h => ex_strictMono γ h
  have hsurj : Function.Surjective e := by
    intro u
    have h := intermediate_value_Icc (zero_le_one' ℝ) (ex_cont γ).continuousOn
    rw [ex_zero, ex_one] at h
    obtain ⟨t, ht, h2⟩ := h u.2
    exact ⟨⟨t, ht⟩, Subtype.ext h2⟩
  let E := StrictMono.orderIsoOfSurjective e he hsurj
  have hE : ∀ u : Time, exitClock γ (E.symm u) = u := fun u =>
    congrArg Subtype.val (E.apply_symm_apply u)
  have hinv : ∀ u : Time, ((E.symm u : Time) : ℝ) = inverseClock γ u := by
    intro u
    have := inverse_eq γ (E.symm u).2
    rw [hE u] at this
    exact this.symm
  have hp : (fun u : Time => pathAt γ (inverseClock γ u)) = fun u => γ (E.symm u) := by
    funext u
    rw [← hinv u, pathAt, timeClamp_of_mem (E.symm u).2]
  refine ⟨E.symm.toHomeomorph, E.symm.strictMono, hinv, hE, ?_⟩
  have hc : Continuous (fun u : Time => pathAt γ (inverseClock γ u)) := by
    rw [hp]; exact γ.continuous.comp E.symm.toHomeomorph.continuous
  rw [retimedPath, dif_pos hc]
  ext u
  exact congrFun hp u

theorem locate {s t : ℝ} (hs : 0 < s) (h0 : 0 ≤ t) (h1 : t < 1) :
    ∃ j, greedyTime γ s j ≤ t ∧ t < greedyTime γ s (j+1) := by
  have hex : ∃ n, t < greedyTime γ s n := ⟨_, by rw [terminal_eq γ hs]; exact h1⟩
  have h := Nat.find_spec hex
  have hmin := fun m => Nat.find_min hex (m := m)
  generalize Nat.find hex = n at h hmin
  cases n with
  | zero => simp only [greedyTime] at h; linarith
  | succ j => exact ⟨j, not_lt.1 (hmin j (Nat.lt_succ_self j)), h⟩

/-- Either the two points are near, or a complete exit lies between them. -/
theorem near_or_exit {s t t' : ℝ} (hs : 0 < s) (h0 : 0 ≤ t) (htt : t < t') (h1 : t' ≤ 1) :
    dist (pathAt γ t) (pathAt γ t') ≤ 4 * s ∨
    ∃ j ∈ completeExits γ s, t ≤ greedyTime γ s j ∧ greedyTime γ s (j+1) ≤ t' := by
  obtain ⟨j, hj, hj'⟩ := locate γ hs h0 (htt.trans_le h1)
  have ha := greedy_near γ hs (hj.trans_lt (htt.trans_le h1)) ⟨hj, hj'.le⟩
  rw [dist_comm] at ha
  rcases le_or_gt t' (greedyTime γ s (j+1)) with h2 | h2
  · left
    have hb := greedy_near γ hs (hj.trans_lt (htt.trans_le h1)) ⟨hj.trans htt.le, h2⟩
    linarith [dist_triangle (pathAt γ t) (pathAt γ (greedyTime γ s j)) (pathAt γ t')]
  have h3 := h2.trans_le h1
  rcases le_or_gt t' (greedyTime γ s (j+2)) with h4 | h4
  · left
    have hb := greedy_near γ hs (hj.trans_lt (htt.trans_le h1)) ⟨hj.trans hj'.le, le_rfl⟩
    have hc := greedy_near γ hs h3 ⟨h2.le, h4⟩
    linarith [dist_triangle4 (pathAt γ t) (pathAt γ (greedyTime γ s j))
      (pathAt γ (greedyTime γ s (j+1))) (pathAt γ t')]
  · right
    exact ⟨j+1, mem_complete_of_succ γ hs ((lt_terminal_iff γ hs _).2 (h4.trans_le h1)),
      hj'.le, h4.le⟩

theorem modulus_lt {k M : ℕ} (hM : (completeExits γ (lev k)).card ≤ M) {t t' : ℝ}
    (h0 : 0 ≤ t) (htt : t < t') (h1 : t' ≤ 1)
    (h : exitClock γ t' - exitClock γ t < (2 : ℝ)^(-((k+3 : ℕ) : ℤ)) / (M+1)) :
    dist (pathAt γ t) (pathAt γ t') ≤ 4 * lev k := by
  rcases near_or_exit γ (lev_pos k) h0 htt h1 with h2 | ⟨j, hj, h2, h3⟩
  · exact h2
  exfalso
  have hc : 0 < (completeExits γ (lev k)).card := Finset.card_pos.2 ⟨j, hj⟩
  have hg := un_gain γ htt.le k
  have hs := sc_gain γ (lev_pos k) htt.le hj h2 h3
  have hM' : ((M:ℝ)+1)⁻¹ ≤ ((completeExits γ (lev k)).card : ℝ)⁻¹ := by
    have : ((completeExits γ (lev k)).card : ℝ) ≤ M := by exact_mod_cast hM
    have : (0:ℝ) < (completeExits γ (lev k)).card := by exact_mod_cast hc
    gcongr
    linarith
  have hw : (2 : ℝ)^(-((k+3 : ℕ) : ℤ)) = wt k / 4 := by
    rw [wt, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    field_simp
    ring
  have hd : wt k * ((M:ℝ)+1)⁻¹ ≤ unnormalizedClock γ t' - unnormalizedClock γ t := by
    have := mul_le_mul_of_nonneg_left (hM'.trans hs) (wt_pos k).le
    linarith
  obtain ⟨hu1, hu2⟩ := un_one γ
  rw [ex_eq, ex_eq, ← sub_div, hw, div_lt_iff₀ (by linarith)] at h
  have hp : 0 < wt k * ((M:ℝ)+1)⁻¹ := mul_pos (wt_pos k) (by positivity)
  have : wt k / 4 / ((M:ℝ)+1) = (wt k * ((M:ℝ)+1)⁻¹) / 4 := by ring
  rw [this] at h
  nlinarith

/-- `S15.U8_5_clock_modulus`, no hypotheses. -/
theorem U8_5_clock_modulus_of : S15.U8_5_clock_modulus := by
  intro γ k M hM
  obtain ⟨f, hf, -, hE, hr⟩ := retime_spec γ
  have hv : ∀ u : Time, retimedPath γ u = pathAt γ (f u) := by
    intro u
    rw [hr, pathAt, timeClamp_of_mem (f u).2]
    rfl
  have key : ∀ u v : Time, u < v →
      |(u : ℝ) - (v : ℝ)| < (2 : ℝ)^(-((k+3 : ℕ) : ℤ)) / (M+1) →
      dist (retimedPath γ u) (retimedPath γ v) ≤ 4 * (2 : ℝ)^(-(k : ℤ)) := by
    intro u v huv h
    rw [hv, hv]
    refine modulus_lt γ hM (f u).2.1 (hf huv) (f v).2.2 ?_
    rw [hE, hE]
    rw [abs_sub_comm] at h
    exact (le_abs_self _).trans_lt h
  intro u v h
  rcases lt_trichotomy u v with h1 | h1 | h1
  · exact key u v h1 h
  · rw [h1, dist_self]; positivity
  · rw [dist_comm]; exact key v u h1 (by rwa [abs_sub_comm])

end CriticalFK.P328
#print axioms CriticalFK.P328.U8_5_clock_modulus_of
