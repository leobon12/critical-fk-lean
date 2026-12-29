import CriticalFK.P34MaxWalk
import CriticalFK.P34Reduce

/-! The walk of a Lévy process along the times `k h`, and the identity of
`P34MaxWalk` for it. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace CriticalFK.P34
open P185

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : ℝ≥0 → Ω → ℝ}

/-- Maximum of `Y` along `0, h, …, n h`. -/
def gridMax (Y : ℝ≥0 → Ω → ℝ) (h : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  runMax n fun i : Fin n => Y ((i + 1 : ℕ) * h) ω - Y ((i : ℕ) * h) ω

omit [MeasurableSpace Ω] in
lemma gridMax_le_iff (h0 : ∀ ω, Y 0 ω = 0) (h : ℝ≥0) (n : ℕ) (ω : Ω) (b : ℝ) :
    gridMax Y h n ω ≤ b ↔ ∀ k ≤ n, Y (k * h) ω ≤ b := by
  have := runMax_le_iff n (fun k => Y (k * h) ω) b
  simp only [Nat.cast_zero, zero_mul, h0, sub_zero] at this
  exact this

omit [MeasurableSpace Ω] in
lemma le_gridMax (h0 : ∀ ω, Y 0 ω = 0) (h : ℝ≥0) {n k : ℕ} (hk : k ≤ n) (ω : Ω) :
    Y (k * h) ω ≤ gridMax Y h n ω :=
  (gridMax_le_iff h0 h n ω _).1 le_rfl k hk

omit [MeasurableSpace Ω] in
lemma gridMax_nonneg (h : ℝ≥0) (n : ℕ) (ω : Ω) : 0 ≤ gridMax Y h n ω := runMax_nonneg _ _

lemma measurable_incr (hm : ∀ t, Measurable (Y t)) (h : ℝ≥0) (n : ℕ) :
    Measurable fun ω (i : Fin n) => Y ((i + 1 : ℕ) * h) ω - Y ((i : ℕ) * h) ω :=
  Measurable.of_eval fun _ => (hm _).sub (hm _)

lemma measurable_gridMax (hm : ∀ t, Measurable (Y t)) (h : ℝ≥0) (n : ℕ) :
    Measurable (gridMax Y h n) :=
  (measurable_runMax n).comp (measurable_incr hm h n)

lemma incr_law (hm : ∀ t, Measurable (Y t)) (hY : MoT.Lev.IsLevy Y μ) (h : ℝ≥0) (n : ℕ) :
    μ.map (fun ω (i : Fin n) => Y ((i + 1 : ℕ) * h) ω - Y ((i : ℕ) * h) ω) =
      Measure.pi fun _ : Fin n => μ.map (Y h) := by
  have hmono : Monotone fun k : ℕ => (k : ℝ≥0) * h := fun i j hij => by dsimp only; gcongr
  have hi := (hY.indep.nat hmono).precomp (g := fun i : Fin n => (i : ℕ)) Fin.val_injective
  have hi' := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((hm _).sub (hm _)).aemeasurable)).1 hi
  refine Eq.trans hi' ?_
  congr 1
  funext i
  have h1 := (hY.stat ((i : ℕ) * h) (((i : ℕ) + 1 : ℕ) * h) (hmono (Nat.le_succ _))).map_eq
  have h2 : (((i : ℕ) + 1 : ℕ) : ℝ≥0) * h - (i : ℕ) * h = h := by
    push_cast; rw [add_mul, one_mul, add_tsub_cancel_left]
  rw [h2] at h1
  exact h1

lemma prob_map (hm : ∀ t, Measurable (Y t)) (h : ℝ≥0) : IsProbabilityMeasure (μ.map (Y h)) :=
  (Measure.isProbabilityMeasure_map_iff (hm h).aemeasurable).2 inferInstance

lemma walk_law (hm : ∀ t, Measurable (Y t)) (h0 : ∀ ω, Y 0 ω = 0) (hY : MoT.Lev.IsLevy Y μ)
    (h : ℝ≥0) (n : ℕ) : killed (μ.map (Y h)) univ n = μ.map (Y (n * h)) := by
  have := prob_map (μ := μ) hm h
  have hs : stay univ n = univ := by ext w; simp [stay]
  rw [killed_eq_map _ .univ (mem_univ _), hs, Measure.restrict_univ, ← incr_law hm hY,
    Measure.map_map (measurable_psum _ _) (measurable_incr hm h n)]
  congr 1
  funext ω
  simp only [Function.comp, psum_full]
  rw [Fin.sum_univ_eq_sum_range (fun i => Y ((i + 1 : ℕ) * h) ω - Y ((i : ℕ) * h) ω) n,
    Finset.sum_range_sub (fun i => Y ((i : ℕ) * h) ω)]
  simp [h0]

lemma max_law (hm : ∀ t, Measurable (Y t)) (hY : MoT.Lev.IsLevy Y μ) (h : ℝ≥0) (n : ℕ) :
    maxLaw (μ.map (Y h)) n = μ.map (gridMax Y h n) := by
  have := prob_map (μ := μ) hm h
  rw [maxLaw_eq_map, ← incr_law hm hY, Measure.map_map (measurable_runMax n)
    (measurable_incr hm h n)]
  rfl

/-- The identity along the grid. -/
theorem grid_laplace (hm : ∀ t, Measurable (Y t)) (h0 : ∀ ω, Y 0 ω = 0)
    (hY : MoT.Lev.IsLevy Y μ) (h : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    (1 - z) * ∑' n, (∫ ω, Real.exp (-a * gridMax Y h n ω) ∂μ) * z ^ n =
      Real.exp (-∑' k : ℕ, z ^ (k + 1) / (k + 1) *
        ∫ x, (1 - Real.exp (-a * max 0 x)) ∂μ.map (Y ((k + 1 : ℕ) * h))) := by
  have hp := prob_map (μ := μ) hm h
  have e1 (n : ℕ) : maxLap (μ.map (Y h)) a n = ∫ ω, Real.exp (-a * gridMax Y h n ω) ∂μ := by
    rw [maxLap, max_law hm hY, integral_map (measurable_gridMax hm h n).aemeasurable (by fun_prop)]
  have e2 (k : ℕ) : 1 - posLap (μ.map (Y h)) a k =
      ∫ x, (1 - Real.exp (-a * max 0 x)) ∂μ.map (Y (k * h)) := by
    have := prob_map (μ := μ) hm (k * h)
    rw [posLap, walk_law hm h0 hY, integral_sub (integrable_const _)]
    · simp
    · refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [le_max_left 0 x]
  have := max_laplace_geometric (μ.map (Y h)) ha hz hz1
  simp only [e1, e2] at this
  exact this

end CriticalFK.P34
