import CriticalFK.P44Radial
import CriticalFK.P44CouplingPaths
import MoT.S04L5A
import MoT.S04B1K

/-! P619, the radial part `R = radialDeficit 0`: exponential moments of its oscillation on `[t-n, t+n]`, uniform in `t`, and the decay of
`E exp(-κ R_t)`, uniform in `κ² |t|`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S01 MoT
open MoT.S04L1 (incr measurable_incr)

/-- `sup_{s ≤ n} e^{a|w_s|}`. -/
def supE (a : ℝ) (n : ℝ≥0) (w : HalfPath) : ℝ≥0∞ := ⨆ s : ℝ≥0, ENNReal.ofReal (Real.exp (a * |w (min s n)|))

theorem le_supE (a : ℝ) (n : ℝ≥0) (w : HalfPath) {s : ℝ≥0} (hs : s ≤ n) : ENNReal.ofReal (Real.exp (a * |w s|)) ≤ supE a n w := by
  have h := le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (a * |w (min s n)|))) s
  rwa [min_eq_left hs] at h

theorem measurable_supE (a : ℝ) (n : ℝ≥0) : Measurable (supE a n) :=
  (lowerSemicontinuous_iSup fun s =>
    (show Continuous fun w : HalfPath => ENNReal.ofReal (Real.exp (a * |w (min s n)|)) from
      ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous).measurable

/-- The same proof as for `gSup`, with the dependence on the length of the interval. -/
theorem lintegral_supE_le (a : ℝ) (n : ℝ≥0) : ∫⁻ w, supE a n w ∂wiener ≤ ENNReal.ofReal (6 * Real.exp (a ^ 2 * n)) := by
  set D : Set ℝ≥0 := range fun k => min (TopologicalSpace.denseSeq ℝ≥0 k) n
  have hD : D.Countable := countable_range _
  have hDT : ∀ t ∈ D, t ≤ n := by rintro _ ⟨k, rfl⟩; exact min_le_right _ _
  let S : ℝ → HalfPath → ℝ≥0∞ := fun γ w => ⨆ t ∈ D, ENNReal.ofReal (Real.exp (γ * w t - γ ^ 2 / 2 * t))
  have hS : ∀ γ, ∫⁻ w, S γ w ∂wiener ≤ 1 + 2 * ENNReal.ofReal (Real.sqrt (Real.exp (γ ^ 2 * n) - 1)) := fun γ =>
    QuantumZipper.E6.lintegral_iSup_expMart_le isWiener_wiener.toIsPreBrownianReal γ n hD hDT
  have hSm : ∀ γ, Measurable (S γ) := fun γ => Measurable.biSup D hD fun t _ =>
    (((S04L1.measurable_eval t).const_mul γ).sub_const _).exp.ennreal_ofReal
  have hle : ∀ (γ : ℝ) (w : HalfPath), ∀ t ∈ D, ENNReal.ofReal (Real.exp (γ * w t)) ≤ ENNReal.ofReal (Real.exp (γ ^ 2 * n / 2)) * S γ w := by
    intro γ w t ht
    refine le_trans ?_ (mul_le_mul_right (le_biSup (fun t => ENNReal.ofReal (Real.exp (γ * w t - γ ^ 2 / 2 * t))) ht) _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 : (t : ℝ) ≤ n := by exact_mod_cast hDT t ht
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg γ)]
  have key : ∀ w, supE a n w ≤ ENNReal.ofReal (Real.exp (a ^ 2 * n / 2)) * (S a w + S (-a) w) := by
    intro w
    refine iSup_le fun s => ?_
    have hcl : IsClosed {s : ℝ≥0 | ENNReal.ofReal (Real.exp (a * |w (min s n)|)) ≤
        ENNReal.ofReal (Real.exp (a ^ 2 * n / 2)) * (S a w + S (-a) w)} :=
      isClosed_le (ENNReal.continuous_ofReal.comp (by fun_prop)) continuous_const
    refine hcl.closure_subset_iff.2 ?_ ((TopologicalSpace.denseRange_denseSeq ℝ≥0) s)
    rintro _ ⟨k, rfl⟩
    have htD : min (TopologicalSpace.denseSeq ℝ≥0 k) n ∈ D := ⟨k, rfl⟩
    simp only [mem_ofPred_eq]
    rw [mul_add]
    rcases abs_cases (w (min (TopologicalSpace.denseSeq ℝ≥0 k) n)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact (hle a w _ htD).trans le_self_add
    · have := hle (-a) w _ htD
      rw [neg_sq] at this
      rw [mul_neg, ← neg_mul]
      exact this.trans le_add_self
  refine (lintegral_mono key).trans ?_
  rw [lintegral_const_mul _ (show Measurable fun w => S a w + S (-a) w from (hSm _).add (hSm _)), lintegral_add_left (hSm _)]
  refine (mul_le_mul_right (add_le_add (hS a) (hS (-a))) _).trans ?_
  set E : ℝ := Real.exp (a ^ 2 * n / 2) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hEE : Real.exp (a ^ 2 * n) = E ^ 2 := by rw [hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hs : Real.sqrt (Real.exp (a ^ 2 * n) - 1) ≤ E := by
    rw [hEE]; exact Real.sqrt_le_iff.2 ⟨by linarith, by linarith⟩
  have h1 : 1 + 2 * ENNReal.ofReal (Real.sqrt (Real.exp (a ^ 2 * n) - 1)) ≤ ENNReal.ofReal (3 * E) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [neg_sq]
  refine (mul_le_mul_right (add_le_add h1 h1) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), hEE]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ## Oscillation of one half -/

theorem condPos_norm (v : VectorPath) (t : ℝ≥0) : condPos 1 0 v t = ‖(WithLp.toLp 2 fun i => v i t : EuclideanSpace ℝ (Fin 3))‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  unfold condPos
  simp

theorem condPos_diff (v : VectorPath) (s t : ℝ≥0) : |condPos 1 0 v s - condPos 1 0 v t| ≤ ∑ i, |v i s - v i t| := by
  rw [condPos_norm, condPos_norm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← WithLp.toLp_sub, EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 ?_
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin 3))) (f := fun i => |v i s - v i t|) fun i _ => abs_nonneg _
  simpa using h

/-- The bound of the oscillation of one half on `[u, u+n]`. -/
def halfOsc (a : ℝ) (u n : ℝ≥0) (v : VectorPath) : ℝ≥0∞ := 2 * ∑ i, supE (6 * a) n (incr u (v i))

theorem measurable_halfOsc (a : ℝ) (u n : ℝ≥0) : Measurable (halfOsc a u n) :=
  (Finset.measurable_sum _ fun i _ => ((measurable_supE _ _).comp (measurable_incr u)).comp (measurable_pi_apply i)).const_mul _

theorem lintegral_halfOsc_le (a : ℝ) (u n : ℝ≥0) : ∫⁻ v, halfOsc a u n v ∂vectorWiener ≤ ENNReal.ofReal (36 * Real.exp (36 * a ^ 2 * n)) := by
  have hm : ∀ i : Fin 3, Measurable fun v : VectorPath => supE (6 * a) n (incr u (v i)) := fun i =>
    ((measurable_supE _ _).comp (measurable_incr u)).comp (measurable_pi_apply i)
  have h1 : ∀ i : Fin 3, ∫⁻ v : VectorPath, supE (6 * a) n (incr u (v i)) ∂vectorWiener ≤ ENNReal.ofReal (6 * Real.exp (36 * a ^ 2 * n)) := by
    intro i
    have h2 := (measurePreserving_eval (μ := fun _ : Fin 3 => wiener) i).lintegral_comp ((measurable_supE (6 * a) n).comp (measurable_incr u))
    have h3 := lintegral_map (μ := wiener) (measurable_supE (6 * a) n) (measurable_incr u)
    rw [S04L1.wiener_eq', S04L1.map_incr, ← S04L1.wiener_eq'] at h3
    refine (h2.trans h3.symm).trans_le ((lintegral_supE_le _ _).trans (le_of_eq ?_))
    congr 3; ring
  unfold halfOsc
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm i), lintegral_finsetSum _ fun i _ => hm i]
  refine (mul_le_mul_right (Finset.sum_le_sum fun i _ => h1 i) _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem exp_sum3 (x : Fin 3 → ℝ) : Real.exp (∑ i, x i) ≤ ∑ i, Real.exp (3 * x i) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ x ⟨0, Finset.mem_univ _⟩
  refine le_trans (Real.exp_le_exp.2 ?_) (Finset.single_le_sum (f := fun i => Real.exp (3 * x i)) (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ j))
  refine (Finset.sum_le_card_nsmul _ _ (x j) fun i hi => hj i hi).trans (le_of_eq ?_)
  simp

theorem exp_add_le (x y : ℝ) : Real.exp (x + y) ≤ Real.exp (2 * x) + Real.exp (2 * y) := by
  rcases le_total x y with h | h
  · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem halfOsc_spec {a : ℝ} (ha : 0 ≤ a) (u n : ℝ≥0) (v : VectorPath) {s t : ℝ≥0} (hs : s ∈ Icc u (u + n)) (ht : t ∈ Icc u (u + n)) :
    ENNReal.ofReal (Real.exp (a * |condPos 1 0 v s - condPos 1 0 v t|)) ≤ halfOsc a u n v := by
  obtain ⟨s', rfl⟩ := exists_add_of_le hs.1
  obtain ⟨t', rfl⟩ := exists_add_of_le ht.1
  have hs' : s' ≤ n := le_of_add_le_add_left hs.2
  have ht' : t' ≤ n := le_of_add_le_add_left ht.2
  have h1 : a * |condPos 1 0 v (u + s') - condPos 1 0 v (u + t')| ≤ ∑ i, a * (|incr u (v i) s'| + |incr u (v i) t'|) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((condPos_diff v _ _).trans (Finset.sum_le_sum fun i _ => ?_)) ha
    have e : v i (u + s') - v i (u + t') = incr u (v i) s' - incr u (v i) t' := by
      show _ = (v i (u + s') - v i u) - (v i (u + t') - v i u); ring
    rw [e]; exact abs_sub _ _
  have h2 : Real.exp (a * |condPos 1 0 v (u + s') - condPos 1 0 v (u + t')|) ≤
      ∑ i, (Real.exp (6 * a * |incr u (v i) s'|) + Real.exp (6 * a * |incr u (v i) t'|)) := by
    refine (Real.exp_le_exp.2 h1).trans ((exp_sum3 _).trans (Finset.sum_le_sum fun i _ => ?_))
    refine (le_of_eq ?_).trans ((exp_add_le (3 * a * |incr u (v i) s'|) (3 * a * |incr u (v i) t'|)).trans (le_of_eq ?_))
    · congr 1; ring
    · congr 2 <;> ring
  refine (ENNReal.ofReal_le_ofReal h2).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  unfold halfOsc
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
  exact add_le_add (le_supE _ _ _ hs') (le_supE _ _ _ ht')

/-! ## Oscillation of `R` -/

theorem radial_split {ω : ShapeSample} (hω : (∀ i, ω.1 i 0 = 0) ∧ ∀ i, ω.2.1 i 0 = 0) (t : ℝ) :
    radialDeficit 0 ω t = condPos 1 0 ω.1 t.toNNReal + condPos 1 0 ω.2.1 (-t).toNNReal := by
  have h1 : condPos 1 0 ω.1 0 = 0 := by simp [condPos, hω.1]
  have h2 : condPos 1 0 ω.2.1 0 = 0 := by simp [condPos, hω.2]
  unfold radialDeficit
  split_ifs with ht
  · rw [Real.toNNReal_of_nonpos (by linarith : -t ≤ 0), h2, add_zero]
  · rw [Real.toNNReal_of_nonpos (by linarith : t ≤ 0), h1, zero_add]

/-- The bound of the oscillation of `R` on `[t-n, t+n]`. -/
def osc (a t : ℝ) (n : ℕ) (ω : ShapeSample) : ℝ≥0∞ :=
  halfOsc (2 * a) (t - n).toNNReal (2 * n) ω.1 + halfOsc (2 * a) (-t - n).toNNReal (2 * n) ω.2.1

theorem measurable_osc (a t : ℝ) (n : ℕ) : Measurable (osc a t n) :=
  ((measurable_halfOsc _ _ _).comp measurable_fst).add ((measurable_halfOsc _ _ _).comp measurable_snd.fst)

theorem pos_window {t s : ℝ} {n : ℕ} (hs : s ∈ Icc (t - n) (t + n)) : s.toNNReal ∈ Icc (t - n).toNNReal ((t - n).toNNReal + 2 * n) := by
  refine ⟨Real.toNNReal_le_toNNReal hs.1, ?_⟩
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal', Real.coe_toNNReal']
  rcases max_cases s 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [hs.2, le_max_left (t - n : ℝ) 0]
  · positivity

theorem fst_shape : MeasurePreserving (fun ω : ShapeSample => ω.1) shapeLaw vectorWiener := measurePreserving_fst
theorem snd_shape : MeasurePreserving (fun ω : ShapeSample => ω.2.1) shapeLaw vectorWiener :=
  (measurePreserving_fst (μ := vectorWiener) (ν := lateralLaw)).comp (measurePreserving_snd (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw))

theorem lintegral_osc_le (a t : ℝ) (n : ℕ) : ∫⁻ ω, osc a t n ω ∂shapeLaw ≤ ENNReal.ofReal (72 * Real.exp (288 * a ^ 2 * n)) := by
  unfold osc
  have hm : Measurable fun ω : ShapeSample => halfOsc (2 * a) (t - n).toNNReal (2 * n) ω.1 := (measurable_halfOsc _ _ _).comp measurable_fst
  rw [lintegral_add_left hm]
  have h1 := fst_shape.lintegral_comp (measurable_halfOsc (2 * a) (t - n).toNNReal (2 * n))
  have h2 := snd_shape.lintegral_comp (measurable_halfOsc (2 * a) (-t - n).toNNReal (2 * n))
  rw [h1, h2]
  refine (add_le_add (lintegral_halfOsc_le _ _ _) (lintegral_halfOsc_le _ _ _)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  push_cast
  rw [show 36 * (2 * a) ^ 2 * (2 * (n : ℝ)) = 288 * a ^ 2 * n by ring]; ring

theorem osc_spec {a : ℝ} (ha : 0 ≤ a) {ω : ShapeSample} (hω : (∀ i, ω.1 i 0 = 0) ∧ ∀ i, ω.2.1 i 0 = 0) {t s : ℝ} {n : ℕ}
    (hs : s ∈ Icc (t - n) (t + n)) : ENNReal.ofReal (Real.exp (a * |radialDeficit 0 ω s - radialDeficit 0 ω t|)) ≤ osc a t n ω := by
  have ht : t ∈ Icc (t - n) (t + n) := ⟨by linarith [n.cast_nonneg (α := ℝ)], by linarith [n.cast_nonneg (α := ℝ)]⟩
  have hs' : -s ∈ Icc (-t - n) (-t + n) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht' : -t ∈ Icc (-t - n) (-t + n) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := halfOsc_spec (a := 2 * a) (by positivity) _ _ ω.1 (pos_window hs) (pos_window ht)
  have h2 := halfOsc_spec (a := 2 * a) (by positivity) _ _ ω.2.1 (pos_window hs') (pos_window ht')
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, radial_split hω, radial_split hω]
  refine ENNReal.ofReal_le_ofReal ?_
  set p := condPos 1 0 ω.1 s.toNNReal - condPos 1 0 ω.1 t.toNNReal
  set q := condPos 1 0 ω.2.1 (-s).toNNReal - condPos 1 0 ω.2.1 (-t).toNNReal
  have e : condPos 1 0 ω.1 s.toNNReal + condPos 1 0 ω.2.1 (-s).toNNReal - (condPos 1 0 ω.1 t.toNNReal + condPos 1 0 ω.2.1 (-t).toNNReal) = p + q := by ring
  rw [e]
  refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_add_le p q) ha)).trans ?_
  rw [mul_add]
  refine (exp_add_le _ _).trans (le_of_eq ?_)
  rw [mul_assoc, mul_assoc]

/-! ## Decay at one time -/

theorem lintegral_exp_abs {κ : ℝ} (hκ : 0 < κ) : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-κ * |x|)) = ENNReal.ofReal (2 / κ) := by
  have hi : Integrable fun x : ℝ => Real.exp (-κ * |x|) := S04B1.integrable_exp_abs hκ
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le)]
  congr 1
  have h := integral_comp_abs (f := fun x : ℝ => Real.exp (-κ * x))
  rw [h, integral_exp_mul_Ioi (by linarith) 0]
  simp
  field_simp

theorem coord_decay {κ : ℝ} (hκ : 0 < κ) (t : ℝ≥0) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (-κ * |√1 * (w : HalfPath) t + 0|)) ∂wiener ≤ ENNReal.ofReal (2 * (1 + κ ^ 2 * t) ^ (-(1 / 2) : ℝ)) := by
  have h1 : ∫⁻ w, ENNReal.ofReal (Real.exp (-κ * |√1 * (w : HalfPath) t + 0|)) ∂wiener ≤ 1 := by
    refine (lintegral_mono (g := fun _ => 1) fun w => ?_).trans (by simp)
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)).trans ENNReal.ofReal_one.le
    nlinarith [mul_nonneg hκ.le (abs_nonneg (√1 * w t + 0))]
  have hp : 0 < 1 + κ ^ 2 * (t : ℝ) := by positivity
  rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
  by_cases hc : κ ^ 2 * (t : ℝ) ≤ 1
  · refine h1.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : √(1 + κ ^ 2 * (t : ℝ)) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
    have h3 : 0 < √(1 + κ ^ 2 * (t : ℝ)) := Real.sqrt_pos.2 hp
    rw [← div_eq_mul_inv, le_div_iff₀ h3]; linarith
  · rw [not_le] at hc
    have ht : 0 < t := by
      rcases eq_or_lt_of_le (zero_le (a := t)) with h | h
      · rw [← h] at hc; norm_num at hc
      · exact h
    refine (S04B1.lintegral_coord_le one_pos κ 0 ht).trans ?_
    rw [Real.sqrt_one, mul_one, lintegral_exp_abs hκ, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    have h2 : √(1 + κ ^ 2 * (t : ℝ)) ≤ κ * √(2 * Real.pi * t) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [Real.pi_gt_three]
    have h3 : 0 < √(1 + κ ^ 2 * (t : ℝ)) := Real.sqrt_pos.2 hp
    rw [show (√(2 * Real.pi * t))⁻¹ * (2 / κ) = 2 * (κ * √(2 * Real.pi * t))⁻¹ by field_simp]
    gcongr

theorem half_decay {κ : ℝ} (hκ : 0 < κ) (t : ℝ≥0) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (-κ * condPos 1 0 v t)) ∂vectorWiener ≤ ENNReal.ofReal (216 * (1 + κ ^ 2 * t) ^ (-(3 / 2) : ℝ)) := by
  have hf : Measurable fun w : HalfPath => ENNReal.ofReal (Real.exp (-(κ / 3) * |√1 * w t + 0|)) :=
    ((((S04L1.measurable_eval t).const_mul _).add_const 0).abs.const_mul _).exp.ennreal_ofReal
  have hκ3 : 0 < κ / 3 := by positivity
  have hq2 : Measurable fun q : HalfPath × HalfPath => ENNReal.ofReal (Real.exp (-(κ / 3) * |√1 * q.1 t + 0|)) *
      ENNReal.ofReal (Real.exp (-(κ / 3) * |√1 * q.2 t + 0|)) := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have hq : Measurable fun q : HalfPath × HalfPath × HalfPath => ENNReal.ofReal (Real.exp (-(κ / 3) * |√1 * q.1 t + 0|)) *
      (ENNReal.ofReal (Real.exp (-(κ / 3) * |√1 * q.2.1 t + 0|)) * ENNReal.ofReal (Real.exp (-(κ / 3) * |√1 * q.2.2 t + 0|))) :=
    (hf.comp measurable_fst).mul (hq2.comp measurable_snd)
  have hC := coord_decay hκ3 t
  have hp : 0 < 1 + (κ / 3) ^ 2 * (t : ℝ) := by positivity
  calc _ ≤ ∫⁻ b : VectorPath, ENNReal.ofReal (Real.exp (-(κ / 3) * |√1 * b 0 t + 0|)) *
        (ENNReal.ofReal (Real.exp (-(κ / 3) * |√1 * b 1 t + 0|)) * ENNReal.ofReal (Real.exp (-(κ / 3) * |√1 * b 2 t + 0|))) ∂vectorWiener := by
        refine lintegral_mono fun b => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        have := S04B1.exp_condPos_le (v := 1) (d := 0) hκ.le one_pos b t
        rw [zero_mul] at this
        exact ENNReal.ofReal_le_ofReal this
    _ = _ := S04B1.measurePreserving_three.lintegral_comp hq
    _ ≤ ENNReal.ofReal (2 * (1 + (κ / 3) ^ 2 * t) ^ (-(1 / 2) : ℝ)) * (ENNReal.ofReal (2 * (1 + (κ / 3) ^ 2 * t) ^ (-(1 / 2) : ℝ)) *
        ENNReal.ofReal (2 * (1 + (κ / 3) ^ 2 * t) ^ (-(1 / 2) : ℝ))) := by
        rw [lintegral_prod_mul hf.aemeasurable hq2.aemeasurable, lintegral_prod_mul hf.aemeasurable hf.aemeasurable]
        exact mul_le_mul' hC (mul_le_mul' hC hC)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        set x := 1 + (κ / 3) ^ 2 * (t : ℝ) with hx
        have e1 : 2 * x ^ (-(1 / 2) : ℝ) * (2 * x ^ (-(1 / 2) : ℝ) * (2 * x ^ (-(1 / 2) : ℝ))) = 8 * x ^ (-(3 / 2) : ℝ) := by
          rw [show (-(3 / 2) : ℝ) = -(1 / 2) + (-(1 / 2) + -(1 / 2)) by norm_num, Real.rpow_add hp, Real.rpow_add hp]; ring
        have e2 : 1 + κ ^ 2 * (t : ℝ) ≤ 9 * x := by rw [hx]; ring_nf; linarith
        have e3 : (9 * x) ^ (-(3 / 2) : ℝ) ≤ (1 + κ ^ 2 * (t : ℝ)) ^ (-(3 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) e2 (by norm_num)
        have e4 : (9 : ℝ) ^ (-(3 / 2) : ℝ) = 27⁻¹ := by
          rw [Real.rpow_neg (by norm_num), show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [Real.mul_rpow (by norm_num) hp.le, e4] at e3
        rw [e1]; linarith

/-- **Decay at one time**, with one constant for all `κ`, `t`. -/
theorem radial_decay {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-κ * radialDeficit 0 ω t)) ∂shapeLaw ≤ ENNReal.ofReal (216 * (1 + κ ^ 2 * |t|) ^ (-(3 / 2) : ℝ)) := by
  have hm : ∀ s : ℝ≥0, Measurable fun v : VectorPath => ENNReal.ofReal (Real.exp (-κ * condPos 1 0 v s)) := fun s =>
    ((P44.measurable_condPos_general (fun _ => 0) id (fun _ => s) measurable_const measurable_id measurable_const).const_mul _).exp.ennreal_ofReal
  rcases le_or_gt 0 t with h | h
  · have h1 := fst_shape.lintegral_comp (hm t.toNNReal)
    have h2 := half_decay hκ t.toNNReal
    rw [Real.coe_toNNReal t h] at h2
    simp only [radialDeficit, h, ite_true, abs_of_nonneg h]
    exact h1.trans_le h2
  · have h1 := snd_shape.lintegral_comp (hm (-t).toNNReal)
    have h2 := half_decay hκ (-t).toNNReal
    rw [Real.coe_toNNReal (-t) (by linarith)] at h2
    simp only [radialDeficit, not_le.2 h, ite_false, abs_of_neg h]
    exact h1.trans_le h2

end CriticalFK.P619
