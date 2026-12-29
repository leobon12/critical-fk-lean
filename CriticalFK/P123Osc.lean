import CriticalFK.S06StatementsEstimates
import CriticalFK.P123Walk
import MoT.S06O2X
import MoT.SRO3

/-! P123: exponential moments and measurability of the window oscillation of the two-sided radial
deficit, uniformly in the window and for bounded drifts. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal
namespace CriticalFK.P123

/-- `sup_{s ≤ T} e^{q|w_s|}`. -/
def supExp (T : ℝ≥0) (q : ℝ) (w : HalfPath) : ℝ≥0∞ := ⨆ s : ℝ≥0, ENNReal.ofReal (Real.exp (q * |w (min s T)|))

theorem le_supExp {T : ℝ≥0} (q : ℝ) (w : HalfPath) {s : ℝ≥0} (hs : s ≤ T) :
    ENNReal.ofReal (Real.exp (q * |w s|)) ≤ supExp T q w := by
  have h := le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (q * |w (min s T)|))) s
  rwa [min_eq_left hs] at h

theorem measurable_supExp (T : ℝ≥0) (q : ℝ) : Measurable (supExp T q) :=
  (lowerSemicontinuous_iSup fun s =>
    (show Continuous fun w : HalfPath => ENNReal.ofReal (Real.exp (q * |w (min s T)|)) from
      ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous).measurable

theorem lintegral_supExp_ne_top (T : ℝ≥0) (a : ℝ) : ∫⁻ w, supExp T a w ∂wiener ≠ ⊤ := by
  set D : Set ℝ≥0 := range fun n => min (TopologicalSpace.denseSeq ℝ≥0 n) T
  have hD : D.Countable := countable_range _
  have hDT : ∀ t ∈ D, t ≤ T := by rintro _ ⟨n, rfl⟩; exact min_le_right _ _
  let S : ℝ → HalfPath → ℝ≥0∞ := fun γ w => ⨆ t ∈ D, ENNReal.ofReal (Real.exp (γ * w t - γ ^ 2 / 2 * t))
  have hS : ∀ γ, ∫⁻ w, S γ w ∂wiener < ⊤ := fun γ =>
    (QuantumZipper.E6.lintegral_iSup_expMart_le isWiener_wiener.toIsPreBrownianReal γ T hD hDT).trans_lt (by finiteness)
  have hSm : ∀ γ, Measurable (S γ) := fun γ => Measurable.biSup D hD fun t _ =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (((S04L1.measurable_eval t).const_mul γ).sub_const _))
  have hle : ∀ γ w t, t ∈ D → ENNReal.ofReal (Real.exp (γ * w t)) ≤ ENNReal.ofReal (Real.exp (γ ^ 2 / 2 * T)) * S γ w := fun γ w t ht => by
    have h1 : ENNReal.ofReal (Real.exp (γ * w t - γ ^ 2 / 2 * t)) ≤ S γ w :=
      le_iSup₂ (f := fun t (_ : t ∈ D) => ENNReal.ofReal (Real.exp (γ * w t - γ ^ 2 / 2 * t))) t ht
    refine le_trans ?_ (mul_le_mul_right h1 _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 : (t : ℝ) ≤ T := by exact_mod_cast hDT t ht
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ γ ^ 2 / 2 by positivity)]
  have key : ∀ w, supExp T a w ≤ ENNReal.ofReal (Real.exp (a ^ 2 / 2 * T)) * (S a w + S (-a) w) := by
    intro w
    refine iSup_le fun s => ?_
    have hcl : IsClosed {s : ℝ≥0 | ENNReal.ofReal (Real.exp (a * |w (min s T)|)) ≤
        ENNReal.ofReal (Real.exp (a ^ 2 / 2 * T)) * (S a w + S (-a) w)} :=
      isClosed_le (ENNReal.continuous_ofReal.comp (by fun_prop)) continuous_const
    refine hcl.closure_subset_iff.2 ?_ ((TopologicalSpace.denseRange_denseSeq ℝ≥0) s)
    rintro _ ⟨n, rfl⟩
    have htD : min (TopologicalSpace.denseSeq ℝ≥0 n) T ∈ D := ⟨n, rfl⟩
    simp only [mem_ofPred_eq]
    rw [mul_add]
    rcases abs_cases (w (min (TopologicalSpace.denseSeq ℝ≥0 n) T)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact (hle a w _ htD).trans le_self_add
    · have := hle (-a) w _ htD
      rw [neg_sq] at this
      rw [mul_neg, ← neg_mul]
      exact this.trans le_add_self
  refine ((lintegral_mono key).trans_lt ?_).ne
  rw [lintegral_const_mul _ (show Measurable fun w => S a w + S (-a) w from (hSm _).add (hSm _)), lintegral_add_left (hSm _)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hS _, hS _⟩)

/-- The bound of the increments of one half after the time `j`. -/
def halfSup (T : ℝ≥0) (q : ℝ) (j : ℕ) (b : Fin 3 → HalfPath) : ℝ≥0∞ :=
  ∏ i, supExp T q (S04L1.incr (j : ℝ≥0) (b i))

theorem measurable_halfSup (T : ℝ≥0) (q : ℝ) (j : ℕ) : Measurable (halfSup T q j) :=
  Finset.measurable_prod _ fun i _ =>
    (measurable_supExp T q).comp ((S04L1.measurable_incr _).comp (measurable_pi_apply i))

theorem lintegral_halfSup (T : ℝ≥0) (q : ℝ) (j : ℕ) :
    ∫⁻ b, halfSup T q j b ∂W3 = (∫⁻ w, supExp T q w ∂wiener) ^ 3 := by
  have mi : MeasurePreserving (S04L1.incr (j : ℝ≥0)) wiener wiener :=
    ⟨S04L1.measurable_incr _, by rw [S04L1.wiener_eq']; exact S04L1.map_incr _⟩
  have h := lintegral_three (f := fun _ w => supExp T q (S04L1.incr (j : ℝ≥0) w))
    fun _ => (measurable_supExp T q).comp (S04L1.measurable_incr _)
  refine h.trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mi.lintegral_comp (measurable_supExp T q)]

theorem sqrt_three_le (x y z x' y' z' : ℝ) :
    √(x ^ 2 + y ^ 2 + z ^ 2) ≤ √(x' ^ 2 + y' ^ 2 + z' ^ 2) + (|x - x'| + |y - y'| + |z - z'|) := by
  set r := √(x' ^ 2 + y' ^ 2 + z' ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r ^ 2 = x' ^ 2 + y' ^ 2 + z' ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : |x'| ≤ r := Real.abs_le_sqrt (by nlinarith [sq_nonneg y', sq_nonneg z'])
  have h2 : |y'| ≤ r := Real.abs_le_sqrt (by nlinarith [sq_nonneg x', sq_nonneg z'])
  have h3 : |z'| ≤ r := Real.abs_le_sqrt (by nlinarith [sq_nonneg y', sq_nonneg x'])
  have g : ∀ u u' : ℝ, |u'| ≤ r → u ^ 2 ≤ u' ^ 2 + 2 * r * |u - u'| + |u - u'| ^ 2 := fun u u' h => by
    have h4 : u' * (u - u') ≤ r * |u - u'| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    rw [sq_abs]; nlinarith
  have a1 := abs_nonneg (x - x'); have a2 := abs_nonneg (y - y'); have a3 := abs_nonneg (z - z')
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [g x x' h1, g y y' h2, g z z' h3, mul_nonneg a1 a2, mul_nonneg a1 a3, mul_nonneg a2 a3]

/-- The distance of the vector motion at time `s` from its position at time `j`. -/
def gapSum (a : ℝ) (b : Fin 3 → HalfPath) (j s : ℝ≥0) : ℝ :=
  |√2 * b 0 s + a * s - (√2 * b 0 j + a * j)| + |√2 * b 1 s - √2 * b 1 j| + |√2 * b 2 s - √2 * b 2 j|

theorem gapSum_nonneg (a : ℝ) (b : Fin 3 → HalfPath) (j s : ℝ≥0) : 0 ≤ gapSum a b j s := by
  unfold gapSum; positivity

theorem condPos_eq (a : ℝ) (b : Fin 3 → HalfPath) (s : ℝ≥0) :
    condPos 2 a b s = √((√2 * b 0 s + a * s) ^ 2 + (√2 * b 1 s) ^ 2 + (√2 * b 2 s) ^ 2) := by
  unfold condPos
  rw [mul_pow (√2) (b 1 s), mul_pow (√2) (b 2 s), Real.sq_sqrt zero_le_two]

theorem abs_condPos_le (a : ℝ) (b : Fin 3 → HalfPath) (j s : ℝ≥0) :
    |condPos 2 a b s - condPos 2 a b j| ≤ gapSum a b j s := by
  rw [condPos_eq, condPos_eq, abs_le]
  constructor
  · have := sqrt_three_le (√2 * b 0 j + a * j) (√2 * b 1 j) (√2 * b 2 j) (√2 * b 0 s + a * s) (√2 * b 1 s) (√2 * b 2 s)
    rw [abs_sub_comm (√2 * b 0 j + a * j), abs_sub_comm (√2 * b 1 j), abs_sub_comm (√2 * b 2 j)] at this
    unfold gapSum; linarith
  · have := sqrt_three_le (√2 * b 0 s + a * s) (√2 * b 1 s) (√2 * b 2 s) (√2 * b 0 j + a * j) (√2 * b 1 j) (√2 * b 2 j)
    unfold gapSum; linarith

/-- The exponential of the increment is bounded by the suprema of the coordinates. -/
theorem exp_gapSum_le {q a₀ a : ℝ} (hq : 0 ≤ q) (ha : a ∈ Icc 0 a₀) (T : ℝ≥0) (b : Fin 3 → HalfPath) (j : ℕ) {s : ℝ≥0}
    (h1 : (j : ℝ≥0) ≤ s) (h2 : s ≤ j + T) :
    ENNReal.ofReal (Real.exp (q * gapSum a b j s)) ≤
      ENNReal.ofReal (Real.exp (q * (a₀ * T))) * halfSup T (q * √2) j b := by
  obtain ⟨u, rfl⟩ := exists_add_of_le h1
  have hu : u ≤ T := le_of_add_le_add_left h2
  have hu' : (u : ℝ) ≤ T := by exact_mod_cast hu
  have hi : ∀ i, S04L1.incr (j : ℝ≥0) (b i) u = b i (j + u) - b i j := fun _ => rfl
  have e : ∀ i, |√2 * b i (j + u) - √2 * b i j| = √2 * |S04L1.incr (j : ℝ≥0) (b i) u| := fun i => by
    rw [hi, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have h0 : |√2 * b 0 (j + u) + a * ((j + u : ℝ≥0) : ℝ) - (√2 * b 0 j + a * ((j : ℝ≥0) : ℝ))| ≤
      √2 * |S04L1.incr (j : ℝ≥0) (b 0) u| + a₀ * T := by
    have e1 : √2 * b 0 (j + u) + a * ((j + u : ℝ≥0) : ℝ) - (√2 * b 0 j + a * ((j : ℝ≥0) : ℝ)) =
        (√2 * b 0 (j + u) - √2 * b 0 j) + a * u := by push_cast; ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add (e 0).le ?_)
    rw [abs_of_nonneg (mul_nonneg ha.1 u.coe_nonneg)]
    exact mul_le_mul ha.2 hu' u.coe_nonneg (ha.1.trans ha.2)
  have hsum : q * gapSum a b j (j + u) ≤ q * (a₀ * T) + (q * √2 * |S04L1.incr (j : ℝ≥0) (b 0) u| +
      (q * √2 * |S04L1.incr (j : ℝ≥0) (b 1) u| + q * √2 * |S04L1.incr (j : ℝ≥0) (b 2) u|)) := by
    unfold gapSum
    rw [e 1, e 2]
    nlinarith [mul_le_mul_of_nonneg_left h0 hq]
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hsum)).trans ?_
  rw [Real.exp_add, Real.exp_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le, halfSup, Fin.prod_univ_three,
    mul_assoc (supExp _ _ _)]
  gcongr <;> exact le_supExp _ _ hu

end CriticalFK.P123
