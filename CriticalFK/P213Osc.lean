import CriticalFK.S10DefsEnergy
import QuantumZipper.Proofs.Complex.JSArea

/-! P213: oscillation of a conformal map on boxes near the circle, controlled by the area of the
image of the box, and the chain of boxes from a cell to the circle. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace CriticalFK.P213
open IGBlueprint

/-- The box of size `t` near the point `ζ` of the circle. -/
def box (ζ : ℂ) (t : ℝ) : Set ℂ := ball ζ (8 * t) ∩ ball 0 (1 - t / 4)

theorem isOpen_box (ζ : ℂ) (t : ℝ) : IsOpen (box ζ t) := isOpen_ball.inter isOpen_ball

theorem box_subset {ζ : ℂ} {t : ℝ} (ht : 0 < t) : box ζ t ⊆ D := fun x hx =>
  ball_subset_ball (by linarith) hx.2

variable {f : ℂ → ℂ}

theorem osc (hf : DifferentiableOn ℂ f D) (hi : InjOn f D) {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ D) {t l M : ℝ}
    (ht : 0 < t) (hl : 0 ≤ l) (hM : 0 ≤ M) {z w : ℂ} (hzw : dist z w ≤ l * t)
    (hb : ∀ x ∈ segment ℝ z w, ball x (t / 4) ⊆ U) (hV : volume (f '' U) ≤ ENNReal.ofReal (M ^ 2)) :
    dist (f z) (f w) ≤ 4 * l * M := by
  have ht4 : 0 < t / 4 := by linarith
  have h := QuantumZipper.JS.ediam_image_sq_le_of_convex (Q := segment ℝ z w) ht4 hU (hf.mono hUD) (hi.mono hUD)
    (convex_segment z w) hb
  have h1 : ediam (segment ℝ z w) = ENNReal.ofReal (dist z w) := by
    rw [← convexHull_pair, convexHull_ediam, ediam_pair, edist_dist]
  have h2 : ENNReal.ofReal (dist (f z) (f w)) ≤ ediam (f '' segment ℝ z w) := by
    rw [← edist_dist]
    exact edist_le_ediam_of_mem (mem_image_of_mem _ (left_mem_segment ℝ z w)) (mem_image_of_mem _ (right_mem_segment ℝ z w))
  have h3 : ENNReal.ofReal (Real.pi * (t / 4) ^ 2) * ENNReal.ofReal (dist (f z) (f w)) ^ 2 ≤
      ENNReal.ofReal (dist z w) ^ 2 * ENNReal.ofReal (M ^ 2) := by
    rw [h1] at h
    exact (mul_le_mul_right (pow_le_pow_left' h2 2) _).trans (h.trans (mul_le_mul_right hV _))
  rw [← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have h4 : dist z w ^ 2 ≤ (l * t) ^ 2 := pow_le_pow_left₀ dist_nonneg hzw 2
  have h5 : (t / 4) ^ 2 * dist (f z) (f w) ^ 2 ≤ (l * t) ^ 2 * M ^ 2 := by
    have h6 := mul_le_mul_of_nonneg_right h4 (sq_nonneg M)
    have h7 : 1 * ((t / 4) ^ 2 * dist (f z) (f w) ^ 2) ≤ Real.pi * ((t / 4) ^ 2 * dist (f z) (f w) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
    linarith
  have h8 : (t / 4 * dist (f z) (f w)) ^ 2 ≤ (l * t * M) ^ 2 := by rw [mul_pow, mul_pow (l * t)]; exact h5
  have h9 := le_of_sq_le_sq h8 (by positivity)
  have h10 : t * dist (f z) (f w) ≤ t * (4 * l * M) := by linarith
  exact le_of_mul_le_mul_left h10 ht

theorem box_osc (hf : DifferentiableOn ℂ f D) (hi : InjOn f D) {ζ : ℂ} {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) {z w : ℂ}
    (hz : dist z ζ ≤ 7 * t) (hw : dist w ζ ≤ 7 * t) (hz' : ‖z‖ ≤ 1 - t / 2) (hw' : ‖w‖ ≤ 1 - t / 2)
    (hzw : dist z w ≤ 2 * t) (hV : volume (f '' box ζ t) ≤ ENNReal.ofReal (M ^ 2)) : dist (f z) (f w) ≤ 8 * M := by
  have := osc hf hi (isOpen_box ζ t) (box_subset ht) ht two_pos.le hM hzw (fun x hx => ?_) hV
  · linarith
  · have h1 : x ∈ closedBall ζ (7 * t) := (convex_closedBall ζ (7 * t)).segment_subset hz hw hx
    have h2 : x ∈ closedBall (0 : ℂ) (1 - t / 2) := (convex_closedBall _ _).segment_subset
      (mem_closedBall_zero_iff.2 hz') (mem_closedBall_zero_iff.2 hw') hx
    rw [mem_closedBall] at h1 h2
    exact subset_inter (ball_subset_ball' (by linarith)) (ball_subset_ball' (by linarith))

theorem total_osc (hf : DifferentiableOn ℂ f D) (hi : InjOn f D) {τ N : ℝ} (hτ : 0 < τ) (hN : 0 ≤ N) {z w : ℂ}
    (hz' : ‖z‖ ≤ 1 - τ / 2) (hw' : ‖w‖ ≤ 1 - τ / 2) (hV : volume (f '' D) ≤ ENNReal.ofReal (N ^ 2)) :
    dist (f z) (f w) ≤ 8 * N / τ := by
  have hzw : dist z w ≤ 2 / τ * τ := by
    rw [div_mul_cancel₀ _ hτ.ne', dist_eq_norm]
    linarith [norm_sub_le z w]
  have := osc hf hi isOpen_ball le_rfl hτ (by positivity) hN hzw (fun x hx => ?_) hV
  · refine this.trans (le_of_eq ?_); ring
  · have h2 : x ∈ closedBall (0 : ℂ) (1 - τ / 2) := (convex_closedBall _ _).segment_subset
      (mem_closedBall_zero_iff.2 hz') (mem_closedBall_zero_iff.2 hw') hx
    rw [mem_closedBall] at h2
    exact ball_subset_ball' (by linarith)

/-- The scales. -/
def sc (τ : ℝ) (k : ℕ) : ℝ := τ / 2 ^ k

theorem sc_pos {τ : ℝ} (hτ : 0 < τ) (k : ℕ) : 0 < sc τ k := by unfold sc; positivity
theorem sc_le {τ : ℝ} (hτ : 0 < τ) (k : ℕ) : sc τ k ≤ τ := div_le_self hτ.le (one_le_pow₀ one_le_two)
theorem sc_succ (τ : ℝ) (k : ℕ) : sc τ (k + 1) = sc τ k / 2 := by unfold sc; rw [pow_succ, div_div]
theorem sc_add (τ : ℝ) (k n : ℕ) : 2 ^ n * sc τ (k + n) = sc τ k := by
  unfold sc; rw [pow_add]; field_simp
theorem sc_lim (τ : ℝ) : Tendsto (sc τ) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- The weights of the levels, with sum at most one. -/
def wt (j : ℕ) : ℝ := 1 / ((j + 1) * (j + 2))

theorem wt_pos (j : ℕ) : 0 < wt j := by unfold wt; positivity

theorem wt_sum (n : ℕ) : ∑ i ∈ Finset.range n, wt i = 1 - 1 / (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, wt]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring

/-- The set `S` is long at relative level `j` and touches the tent at `ζ` of size `t`. -/
def Touch (S : Set ℂ) (ζ : ℂ) (t : ℝ) (j : ℕ) : Prop :=
  (closure S ∩ S10.boundaryTent 3 2 ζ t).Nonempty ∧ (2 : ℝ) ^ j * t ≤ diam (closure S)

theorem exists_near {Z : Set ℂ} {t : ℝ} (hZ : ∀ p : ℂ, ‖p‖ = 1 → ∃ ζ ∈ Z, dist p ζ ≤ t) {a : ℂ} (h0 : 0 < ‖a‖)
    (h1 : ‖a‖ < 1) : ∃ ζ ∈ Z, dist a ζ ≤ (1 - ‖a‖) + t := by
  obtain ⟨ζ, hζ, hd⟩ := hZ (a / ‖a‖) (by rw [norm_div, Complex.norm_real, norm_norm, div_self h0.ne'])
  refine ⟨ζ, hζ, (dist_triangle _ (a / ‖a‖) _).trans (add_le_add (le_of_eq ?_) hd)⟩
  have hne : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [dist_comm, dist_eq_norm, show a / ‖a‖ - a = a / ‖a‖ * ((1 - ‖a‖ : ℝ) : ℂ) by push_cast; field_simp, norm_mul, norm_div,
    Complex.norm_real, Complex.norm_real, norm_norm, div_self h0.ne', one_mul, Real.norm_of_nonneg (by linarith)]

/-- The point `a` pushed inside at scale `t`. -/
def push (a : ℂ) (t : ℝ) : ℂ := ((1 - t : ℝ) : ℂ) * a

theorem norm_push {a : ℂ} {t : ℝ} (h1 : ‖a‖ < 1) (ht : t ≤ 1) : ‖push a t‖ ≤ 1 - t := by
  rw [push, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact mul_le_of_le_one_right (by linarith) h1.le

theorem dist_push {a : ℂ} (h1 : ‖a‖ < 1) (s t : ℝ) : dist (push a s) (push a t) ≤ |s - t| := by
  rw [dist_eq_norm, push, push, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show 1 - s - (1 - t) = -(s - t) by ring, abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) h1.le

theorem push_zero (a : ℂ) : push a 0 = a := by simp [push]

/-- **The chain from the scale `k₁` down to an interior point.** -/
theorem half_chain (hf : DifferentiableOn ℂ f D) (hi : InjOn f D) {τ M N : ℝ} (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4)
    (hM : 0 ≤ M) (hN : 0 ≤ N) {Z : ℕ → Set ℂ} (hZ : ∀ k, ∀ p : ℂ, ‖p‖ = 1 → ∃ ζ ∈ Z k, dist p ζ ≤ sc τ k)
    {S : Set ℂ} (hbox : ∀ k, ∀ ζ ∈ Z k, ∀ j, Touch S ζ (sc τ k) j →
      volume (f '' box ζ (sc τ k)) ≤ ENNReal.ofReal ((M * wt j) ^ 2))
    (htot : volume (f '' D) ≤ ENNReal.ofReal (N ^ 2)) {k₁ : ℕ} (hk : sc τ k₁ ≤ diam (closure S))
    (hk' : k₁ = 0 ∨ diam (closure S) < 2 * sc τ k₁) {a : ℂ} (ha : a ∈ S) (ha1 : ‖a‖ < 1)
    (had : 1 - ‖a‖ ≤ diam (closure S)) : dist (f (push a (sc τ k₁))) (f a) ≤ 8 * M + 8 * N / τ := by
  have hδ : 0 < 1 - ‖a‖ := by linarith
  have hsc1 : ∀ k, sc τ k ≤ 1 / 4 := fun k => (sc_le hτ k).trans hτ4
  have touch : ∀ n : ℕ, ∀ ζ : ℂ, dist a ζ ≤ 3 * sc τ (k₁ + n) → 1 - ‖a‖ ≤ 2 * sc τ (k₁ + n) → Touch S ζ (sc τ (k₁ + n)) n :=
    fun n ζ h1 h2 => ⟨⟨a, subset_closure ha, ha1.le, h1, h2⟩, by rw [sc_add]; exact hk⟩
  have steps : ∀ n : ℕ, (∀ i < n, 1 - ‖a‖ < sc τ (k₁ + i)) →
      dist (f (push a (sc τ k₁))) (f (push a (sc τ (k₁ + n)))) ≤ 8 * M * ∑ i ∈ Finset.range n, wt i := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro h
      have h1 := ih fun i hi => h i (by omega)
      have h2 := h n (by omega)
      set t := sc τ (k₁ + n) with ht
      have ht0 : 0 < t := sc_pos hτ _
      have ht4 : t ≤ 1 / 4 := hsc1 _
      have e : sc τ (k₁ + (n + 1)) = t / 2 := by rw [← add_assoc, sc_succ]
      obtain ⟨ζ, hζ, hd⟩ := exists_near (hZ (k₁ + n)) (a := a) (by linarith) ha1
      have d1 : dist (push a t) a ≤ t := by
        have := dist_push ha1 t 0; rwa [push_zero, sub_zero, abs_of_pos ht0] at this
      have d2 : dist (push a (t / 2)) a ≤ t / 2 := by
        have := dist_push ha1 (t / 2) 0; rwa [push_zero, sub_zero, abs_of_pos (by linarith)] at this
      have h3 := box_osc hf hi (ζ := ζ) (M := M * wt n) ht0 (mul_nonneg hM (wt_pos n).le) (z := push a t) (w := push a (t / 2))
        ((dist_triangle _ a _).trans (by linarith)) ((dist_triangle _ a _).trans (by linarith))
        ((norm_push ha1 (by linarith)).trans (by linarith)) ((norm_push ha1 (by linarith)).trans (by linarith))
        ((dist_triangle_right _ _ a).trans (by linarith)) (hbox _ ζ hζ n (touch n ζ (by linarith) (by linarith)))
      rw [e, Finset.sum_range_succ, mul_add]
      exact (dist_triangle _ (f (push a t)) _).trans (add_le_add h1 (h3.trans (le_of_eq (by ring))))
  have hex : ∃ n, sc τ (k₁ + n) ≤ 1 - ‖a‖ := by
    have h1 := (sc_lim τ).comp (tendsto_add_atTop_nat k₁)
    obtain ⟨n, hn⟩ := (h1.eventually (ge_mem_nhds hδ)).exists
    exact ⟨n, by rw [add_comm]; exact hn⟩
  classical
  set n := Nat.find hex with hn
  have hn1 : sc τ (k₁ + n) ≤ 1 - ‖a‖ := Nat.find_spec hex
  have hn2 : ∀ i < n, 1 - ‖a‖ < sc τ (k₁ + i) := fun i hi => not_le.1 (Nat.find_min hex hi)
  have s1 := steps n hn2
  set t := sc τ (k₁ + n) with ht
  have ht0 : 0 < t := sc_pos hτ _
  have ht4 : t ≤ 1 / 4 := hsc1 _
  have hNt : 0 ≤ 8 * N / τ := by positivity
  have hsum : ∑ i ∈ Finset.range (n + 1), wt i ≤ 1 := by
    rw [wt_sum]; have : (0 : ℝ) ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
    linarith
  have hsum0 : ∑ i ∈ Finset.range n, wt i ≤ 1 := by
    rw [wt_sum]; have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have d1 : dist (push a t) a ≤ t := by
    have := dist_push ha1 t 0; rwa [push_zero, sub_zero, abs_of_pos ht0] at this
  by_cases hcase : 1 - ‖a‖ < 2 * t
  · obtain ⟨ζ, hζ, hd⟩ := exists_near (hZ (k₁ + n)) (a := a) (by linarith) ha1
    have h3 := box_osc hf hi (ζ := ζ) (M := M * wt n) ht0 (mul_nonneg hM (wt_pos n).le) (z := push a t) (w := a)
      ((dist_triangle _ a _).trans (by linarith)) (by linarith)
      ((norm_push ha1 (by linarith)).trans (by linarith)) (by linarith) (by linarith)
      (hbox _ ζ hζ n (touch n ζ (by linarith) (by linarith)))
    have h4 := dist_triangle (f (push a (sc τ k₁))) (f (push a t)) (f a)
    rw [Finset.sum_range_succ] at hsum
    have h5 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 8 * M)
    linarith
  · -- then no step was made, and the scale is the first one
    have hn0 : n = 0 := by
      by_contra h
      have h1 := hn2 (n - 1) (by omega)
      have h2 : sc τ (k₁ + n) = sc τ (k₁ + (n - 1)) / 2 := by rw [← sc_succ]; congr 1; omega
      rw [← ht] at h2; linarith
    have hk0 : k₁ = 0 := by
      rcases hk' with h | h
      · exact h
      · exfalso
        rw [hn0, add_zero] at ht
        rw [← ht] at h; linarith
    have htτ : t = τ := by rw [ht, hn0, hk0]; simp [sc]
    have h3 := total_osc hf hi hτ hN (z := push a t) (w := a) ((norm_push ha1 (by linarith)).trans (by linarith)) (by linarith) htot
    have h4 := dist_triangle (f (push a (sc τ k₁))) (f (push a t)) (f a)
    have h5 := mul_le_mul_of_nonneg_left hsum0 (by positivity : 0 ≤ 8 * M)
    linarith

end CriticalFK.P213
