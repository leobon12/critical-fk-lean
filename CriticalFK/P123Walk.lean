import MoT.S04L5AA

/-! P123: moments of the occupation sum of a Markov chain with uniformly bounded potential, and the
three-dimensional Brownian motion with drift, uniformly in the drift. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal
namespace CriticalFK.P123

section Abstract
variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

/-- Occupation sum of `n` steps: `y` is the first step, `θ` the shift. -/
def occ (g : E → ℝ≥0∞) (y : E → Ω → E) (θ : Ω → Ω) : ℕ → E → Ω → ℝ≥0∞
  | 0, _, _ => 0
  | n + 1, x, ω => g (y x ω) + occ g y θ n (y x ω) (θ ω)

theorem measurable_occ {g : E → ℝ≥0∞} (hg : Measurable g) {y : E → Ω → E}
    (hy : Measurable fun p : E × Ω => y p.1 p.2) {θ : Ω → Ω} (hθ : Measurable θ) (n : ℕ) :
    Measurable fun p : E × Ω => occ g y θ n p.1 p.2 := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (hg.comp hy).add (ih.comp (hy.prodMk (hθ.comp measurable_snd)))

theorem add_pow_le (g T : ℝ≥0∞) (hg : g ≤ 1) (m : ℕ) :
    (1 + (g + T)) ^ (m + 1) ≤ (1 + T) ^ (m + 1) + ((m + 1 : ℕ) : ℝ≥0∞) * 2 ^ m * (g * (1 + T) ^ m) := by
  have key : ∀ m : ℕ, ∀ a b : ℝ≥0∞, (a + b) ^ (m + 1) ≤ b ^ (m + 1) + ((m + 1 : ℕ) : ℝ≥0∞) * (a * (a + b) ^ m) := by
    intro m a b
    induction m with
    | zero => simp [add_comm]
    | succ m ih =>
      calc (a + b) ^ (m + 1 + 1) = a * (a + b) ^ (m + 1) + b * (a + b) ^ (m + 1) := by ring
        _ ≤ a * (a + b) ^ (m + 1) + b * (b ^ (m + 1) + ((m + 1 : ℕ) : ℝ≥0∞) * (a * (a + b) ^ m)) := by gcongr
        _ = a * (a + b) ^ (m + 1) + b ^ (m + 1 + 1) + ((m + 1 : ℕ) : ℝ≥0∞) * (a * (b * (a + b) ^ m)) := by ring
        _ ≤ a * (a + b) ^ (m + 1) + b ^ (m + 1 + 1) + ((m + 1 : ℕ) : ℝ≥0∞) * (a * ((a + b) * (a + b) ^ m)) := by
            gcongr; exact le_add_self
        _ = _ := by push_cast; ring
  have h := key m g (1 + T)
  have e : 1 + (g + T) = g + (1 + T) := by ring
  rw [e]
  refine h.trans ?_
  have h2 : (g + (1 + T)) ^ m ≤ 2 ^ m * (1 + T) ^ m := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ zero_le ?_ m
    calc g + (1 + T) ≤ (1 + T) + (1 + T) := by gcongr; exact hg.trans le_self_add
      _ = 2 * (1 + T) := by ring
  calc (1 + T) ^ (m + 1) + ((m + 1 : ℕ) : ℝ≥0∞) * (g * (g + (1 + T)) ^ m)
      ≤ (1 + T) ^ (m + 1) + ((m + 1 : ℕ) : ℝ≥0∞) * (g * (2 ^ m * (1 + T) ^ m)) := by gcongr
    _ = _ := by ring

/-- The constants. -/
def occConst (K : ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => 1
  | m + 1 => 1 + ((m + 1 : ℕ) : ℝ≥0∞) * 2 ^ m * occConst K m * K

theorem occConst_lt {K : ℝ≥0∞} (hK : K ≠ ⊤) (m : ℕ) : occConst K m ≠ ⊤ := by
  induction m with
  | zero => exact ENNReal.one_ne_top
  | succ m ih =>
    unfold occConst
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)) ih) hK⟩

/-- **All moments of an occupation sum** from the uniform bound of its mean. -/
theorem occ_moment {P : Measure Ω} [IsProbabilityMeasure P] {g : E → ℝ≥0∞} (hg : Measurable g)
    (hg1 : ∀ x, g x ≤ 1) {y : E → Ω → E} (hy : Measurable fun p : E × Ω => y p.1 p.2) {θ : Ω → Ω}
    (hθ : Measurable θ)
    (hM : ∀ (x : E) (F : E × Ω → ℝ≥0∞), Measurable F →
      ∫⁻ ω, F (y x ω, θ ω) ∂P = ∫⁻ ω, ∫⁻ ω', F (y x ω, ω') ∂P ∂P)
    {K : ℝ≥0∞} (hK : ∀ n x, ∫⁻ ω, occ g y θ n x ω ∂P ≤ K) (m : ℕ) :
    ∀ n x, ∫⁻ ω, (1 + occ g y θ n x ω) ^ m ∂P ≤ occConst K m := by
  have hS := measurable_occ hg hy hθ
  have hSx : ∀ n x, Measurable fun ω => occ g y θ n x ω := fun n x => (hS n).comp measurable_prodMk_left
  induction m with
  | zero => intro n x; simp [occConst]
  | succ m ih =>
    set c : ℝ≥0∞ := ((m + 1 : ℕ) : ℝ≥0∞) * 2 ^ m * occConst K m with hc
    have key : ∀ n x, ∫⁻ ω, (1 + occ g y θ n x ω) ^ (m + 1) ∂P ≤ 1 + c * ∫⁻ ω, occ g y θ n x ω ∂P := by
      intro n
      induction n with
      | zero => intro x; simp [occ]
      | succ n ihn =>
        intro x
        have hyx : Measurable fun ω => y x ω := hy.comp measurable_prodMk_left
        have m1 : Measurable fun p : E × Ω => (1 + occ g y θ n p.1 p.2) ^ (m + 1) :=
          (measurable_const.add (hS n)).pow_const _
        have m2 : Measurable fun p : E × Ω => g p.1 * (1 + occ g y θ n p.1 p.2) ^ m :=
          (hg.comp measurable_fst).mul ((measurable_const.add (hS n)).pow_const _)
        have m3 : Measurable fun p : E × Ω => g p.1 + occ g y θ n p.1 p.2 := (hg.comp measurable_fst).add (hS n)
        have m4 : Measurable fun z : E => ∫⁻ ω', occ g y θ n z ω' ∂P := (hS n).lintegral_prod_right'
        have e3 : ∫⁻ ω, occ g y θ (n + 1) x ω ∂P = ∫⁻ ω, (g (y x ω) + ∫⁻ ω', occ g y θ n (y x ω) ω' ∂P) ∂P := by
          rw [show (fun ω => occ g y θ (n + 1) x ω) = fun ω => g (y x ω) + occ g y θ n (y x ω) (θ ω) from rfl,
            hM x (fun p => g p.1 + occ g y θ n p.1 p.2) m3]
          refine lintegral_congr fun ω => ?_
          simp only
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        calc ∫⁻ ω, (1 + occ g y θ (n + 1) x ω) ^ (m + 1) ∂P
            ≤ ∫⁻ ω, ((1 + occ g y θ n (y x ω) (θ ω)) ^ (m + 1) + ((m + 1 : ℕ) : ℝ≥0∞) * 2 ^ m *
                (g (y x ω) * (1 + occ g y θ n (y x ω) (θ ω)) ^ m)) ∂P :=
              lintegral_mono fun ω => add_pow_le _ _ (hg1 _) m
          _ = ∫⁻ ω, ((∫⁻ ω', (1 + occ g y θ n (y x ω) ω') ^ (m + 1) ∂P) + ((m + 1 : ℕ) : ℝ≥0∞) * 2 ^ m *
                (g (y x ω) * ∫⁻ ω', (1 + occ g y θ n (y x ω) ω') ^ m ∂P)) ∂P := by
              rw [hM x (fun p => (1 + occ g y θ n p.1 p.2) ^ (m + 1) + ((m + 1 : ℕ) : ℝ≥0∞) * 2 ^ m *
                (g p.1 * (1 + occ g y θ n p.1 p.2) ^ m)) (m1.add (m2.const_mul _))]
              refine lintegral_congr fun ω => ?_
              have n1 : Measurable fun ω' => (1 + occ g y θ n (y x ω) ω') ^ (m + 1) := m1.comp measurable_prodMk_left
              have n2 : Measurable fun ω' => (1 + occ g y θ n (y x ω) ω') ^ m :=
                (measurable_const.add (hSx n _)).pow_const _
              simp only
              rw [lintegral_add_left n1, lintegral_const_mul _ (n2.const_mul _), lintegral_const_mul _ n2]
          _ ≤ ∫⁻ ω, ((1 + c * ∫⁻ ω', occ g y θ n (y x ω) ω' ∂P) + ((m + 1 : ℕ) : ℝ≥0∞) * 2 ^ m *
                (g (y x ω) * occConst K m)) ∂P := by
              refine lintegral_mono fun ω => add_le_add (ihn _) ?_
              gcongr
              exact ih n _
          _ = ∫⁻ ω, (1 + c * (g (y x ω) + ∫⁻ ω', occ g y θ n (y x ω) ω' ∂P)) ∂P := by
              refine lintegral_congr fun ω => ?_
              rw [hc]; ring
          _ = 1 + c * ∫⁻ ω, occ g y θ (n + 1) x ω ∂P := by
              have m5 : Measurable fun ω => g (y x ω) + ∫⁻ ω', occ g y θ n (y x ω) ω' ∂P :=
                (hg.comp hyx).add (m4.comp hyx)
              rw [e3, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                lintegral_const_mul _ m5]
    intro n x
    refine (key n x).trans ?_
    show _ ≤ 1 + c * K
    gcongr
    exact hK n x

end Abstract

/-! ## Three-dimensional Brownian motion with drift -/

/-- The sample space of three Brownian motions. -/
abbrev W3 : Measure (Fin 3 → HalfPath) := Measure.pi fun _ : Fin 3 => wiener

/-- The motion with variance two and drift `a` in the first coordinate, started at `x`. -/
def pos (a : ℝ) (x : Fin 3 → ℝ) (b : Fin 3 → HalfPath) (j : ℕ) (i : Fin 3) : ℝ :=
  x i + √2 * b i (j : ℝ≥0) + (if i = 0 then a else 0) * j

def pot (κ : ℝ) (x : Fin 3 → ℝ) : ℝ≥0∞ := ∏ i, ENNReal.ofReal (Real.exp (-κ * |x i|))

def shift1 (b : Fin 3 → HalfPath) : Fin 3 → HalfPath := fun i => S04L1.incr 1 (b i)

theorem measurable_pot (κ : ℝ) : Measurable (pot κ) := by
  unfold pot
  refine Finset.measurable_prod _ fun i _ => ?_
  have : Measurable fun x : Fin 3 → ℝ => x i := measurable_pi_apply i
  fun_prop

theorem pot_le_one {κ : ℝ} (hκ : 0 ≤ κ) (x : Fin 3 → ℝ) : pot κ x ≤ 1 := by
  refine Finset.prod_le_one fun i _ => ?_
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)).trans ENNReal.ofReal_one.le
  nlinarith [mul_nonneg hκ (abs_nonneg (x i))]

theorem measurable_shift1 : Measurable shift1 :=
  measurable_pi_iff.2 fun i => (S04L1.measurable_incr 1).comp (measurable_pi_apply i)

theorem measurable_pos (a : ℝ) (j : ℕ) :
    Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → HalfPath) => pos a p.1 p.2 j := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → HalfPath) => p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have h2 : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → HalfPath) => p.2 i (j : ℝ≥0) :=
    (S04L1.measurable_eval _).comp ((measurable_pi_apply i).comp measurable_snd)
  exact (h1.add (h2.const_mul _)).add_const _

theorem mp_one : MeasurePreserving (fun w : HalfPath => (w 1, S04L1.incr 1 w)) wiener
    ((gaussianReal 0 1).prod wiener) := by
  have hm : Measurable fun w : HalfPath => (w 1, S04L1.incr 1 w) :=
    (S04L1.measurable_eval 1).prodMk (S04L1.measurable_incr 1)
  refine ⟨hm, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF hm, S04L1.wiener_eq', S04L1.lintegral_eval_incr 1 hF, lintegral_prod _ hF.aemeasurable]

theorem mp_three : MeasurePreserving (fun b : Fin 3 → HalfPath => ((fun i => b i 1), shift1 b)) W3
    ((Measure.pi fun _ : Fin 3 => gaussianReal 0 1).prod W3) :=
  (measurePreserving_arrowProdEquivProdArrow ℝ HalfPath (Fin 3) (fun _ => gaussianReal 0 1) fun _ => wiener).comp
    (measurePreserving_pi _ _ fun _ => mp_one)

/-- The Markov property at time one. -/
theorem markov (a : ℝ) (x : Fin 3 → ℝ) (F : (Fin 3 → ℝ) × (Fin 3 → HalfPath) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ b, F (pos a x b 1, shift1 b) ∂W3 = ∫⁻ b, ∫⁻ b', F (pos a x b 1, b') ∂W3 ∂W3 := by
  let e : (Fin 3 → ℝ) → Fin 3 → ℝ := fun z i => x i + √2 * z i + (if i = 0 then a else 0) * ((1 : ℕ) : ℝ)
  have he : Measurable e := measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).const_mul _ |>.const_add _).add_const _
  have hp : ∀ b, pos a x b 1 = e fun i => b i 1 := fun b => by
    funext i; simp [pos, e]
  have hG : Measurable fun q : (Fin 3 → ℝ) × (Fin 3 → HalfPath) => F (e q.1, q.2) :=
    hF.comp ((he.comp measurable_fst).prodMk measurable_snd)
  have h1 := mp_three.lintegral_comp hG
  have h2 := mp_three.lintegral_comp (f := fun q => ∫⁻ b', F (e q.1, b') ∂W3) (hG.lintegral_prod_right'.comp measurable_fst)
  simp only [hp]
  refine h1.trans (Eq.trans ?_ h2.symm)
  have hI : Measurable fun q : (Fin 3 → ℝ) × (Fin 3 → HalfPath) => ∫⁻ b', F (e q.1, b') ∂W3 :=
    hG.lintegral_prod_right'.comp measurable_fst
  rw [lintegral_prod _ hG.aemeasurable, lintegral_prod _ hI.aemeasurable]
  refine lintegral_congr fun z => ?_
  simp only [lintegral_const, measure_univ, mul_one]

theorem pos_shift (a : ℝ) (x : Fin 3 → ℝ) (b : Fin 3 → HalfPath) (j : ℕ) :
    pos a (pos a x b 1) (shift1 b) j = pos a x b (j + 1) := by
  funext i
  have h : S04L1.incr 1 (b i) (j : ℝ≥0) = b i (1 + j) - b i 1 := rfl
  have e : ((j + 1 : ℕ) : ℝ≥0) = 1 + (j : ℝ≥0) := by push_cast; ring
  simp only [pos, shift1, h, e, Nat.cast_one]
  push_cast
  ring

theorem occ_eq (κ a : ℝ) (n : ℕ) (x : Fin 3 → ℝ) (b : Fin 3 → HalfPath) :
    occ (pot κ) (fun x b => pos a x b 1) shift1 n x b = ∑ k ∈ Finset.range n, pot κ (pos a x b (k + 1)) := by
  induction n generalizing x b with
  | zero => rfl
  | succ n ih =>
    rw [occ, ih, Finset.sum_range_succ', add_comm]
    simp only [pos_shift, zero_add]

/-- The mean of a product over the three coordinates. -/
theorem lintegral_three {f : Fin 3 → HalfPath → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ b, ∏ i, f i (b i) ∂W3 = ∏ i, ∫⁻ w, f i w ∂wiener := by
  have h2 : Measurable fun q : HalfPath × HalfPath => f 1 q.1 * f 2 q.2 :=
    ((hf 1).comp measurable_fst).mul ((hf 2).comp measurable_snd)
  have hq : Measurable fun q : HalfPath × HalfPath × HalfPath => f 0 q.1 * (f 1 q.2.1 * f 2 q.2.2) :=
    ((hf 0).comp measurable_fst).mul (h2.comp measurable_snd)
  have h := S04B1.measurePreserving_three.lintegral_comp hq
  rw [lintegral_prod_mul (g := fun q : HalfPath × HalfPath => f 1 q.1 * f 2 q.2) (hf 0).aemeasurable
    h2.aemeasurable, lintegral_prod_mul (hf 1).aemeasurable (hf 2).aemeasurable] at h
  simp only [Fin.prod_univ_three, mul_assoc]
  exact h

/-- The mean at time `j`, uniformly in the drift and in the starting point. -/
theorem mean_pot {κ : ℝ} (hκ : 0 ≤ κ) (a : ℝ) (x : Fin 3 → ℝ) (j : ℕ) :
    ∫⁻ b, pot κ (pos a x b (j + 1)) ∂W3 ≤ ENNReal.ofReal ((1 + ((j + 1 : ℕ) : ℝ)) ^ (-(3 / 2) : ℝ)) *
      (1 + ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(κ * √2) * |x|))) ^ 3 := by
  set M : ℝ≥0∞ := 1 + ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(κ * √2) * |x|))
  have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  let f : Fin 3 → HalfPath → ℝ≥0∞ := fun i w =>
    ENNReal.ofReal (Real.exp (-κ * |x i + √2 * w ((j + 1 : ℕ) : ℝ≥0) + (if i = 0 then a else 0) * ((j + 1 : ℕ) : ℝ)|))
  have hf : ∀ i, Measurable (f i) := fun i => by
    have h : Measurable fun z : ℝ =>
        ENNReal.ofReal (Real.exp (-κ * |x i + √2 * z + (if i = 0 then a else 0) * ((j + 1 : ℕ) : ℝ)|)) := by
      fun_prop
    exact h.comp (S04L1.measurable_eval ((j + 1 : ℕ) : ℝ≥0))
  have h1 : ∫⁻ b, pot κ (pos a x b (j + 1)) ∂W3 = ∏ i, ∫⁻ w, f i w ∂wiener := lintegral_three hf
  have h2 : ∀ i, ∫⁻ w, f i w ∂wiener ≤ ENNReal.ofReal ((1 + ((j + 1 : ℕ) : ℝ)) ^ (-(1 / 2) : ℝ)) * M := fun i => by
    refine le_trans (le_of_eq ?_) (S04L5A.coordM_le (v := 2) two_pos hκ
      (x i / ((j + 1 : ℕ) : ℝ) + if i = 0 then a else 0) (j + 1))
    unfold S04L5A.coordM
    refine lintegral_congr fun w => ?_
    simp only [f]
    rw [add_mul, div_mul_cancel₀ _ hj, ← add_assoc, add_comm (√2 * _) (x i)]
  rw [h1]
  refine (Finset.prod_le_prod fun i _ => h2 i).trans (le_of_eq ?_)
  have h3 : (0 : ℝ) < 1 + ((j + 1 : ℕ) : ℝ) := by positivity
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← ENNReal.ofReal_pow (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul h3.le]
  norm_num

/-- The one-time decay of the radial motion, uniformly over all drifts. -/
theorem decay_time {d : ℝ} (hd : 0 < d) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (a : ℝ) (j : ℕ),
    ∫⁻ b, ENNReal.ofReal (Real.exp (-d * condPos 2 a b (j : ℝ≥0))) ∂W3 ≤
      ENNReal.ofReal ((1 + (j : ℝ)) ^ (-(3 / 2) : ℝ)) * M := by
  refine ⟨(1 + ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(d / 3 * √2) * |x|))) ^ 3,
    ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      (S04B1.integrable_exp_abs (b := d / 3 * √2) (by positivity)).lintegral_lt_top.ne⟩), fun a j => ?_⟩
  cases j with
  | zero =>
    refine (lintegral_mono (g := fun _ => 1) fun b => ?_).trans ?_
    · refine (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)).trans ENNReal.ofReal_one.le
      nlinarith [mul_nonneg hd.le (condPos_nonneg 2 a b ((0 : ℕ) : ℝ≥0))]
    · simp only [lintegral_const, measure_univ, mul_one, Nat.cast_zero, add_zero, Real.one_rpow,
        ENNReal.ofReal_one, one_mul]
      exact one_le_pow_of_one_le' le_self_add 3
  | succ j =>
    refine (lintegral_mono fun b => ?_).trans (mean_pot (κ := d / 3) (by positivity) a 0 j)
    refine (ENNReal.ofReal_le_ofReal (S04B1.exp_condPos_le hd.le two_pos b _)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le, pot, Fin.prod_univ_three]
    simp [pos, mul_assoc]

/-- The uniform bound of the mean occupation. -/
theorem mean_occ {κ : ℝ} (hκ : 0 < κ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (a : ℝ) (n : ℕ) (x : Fin 3 → ℝ),
    ∫⁻ b, occ (pot κ) (fun x b => pos a x b 1) shift1 n x b ∂W3 ≤ K := by
  set M : ℝ≥0∞ := (1 + ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(κ * √2) * |x|))) ^ 3 with hM
  have hMt : M ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    (S04B1.integrable_exp_abs (b := κ * √2) (by positivity)).lintegral_lt_top.ne⟩)
  have hs : Summable fun j : ℕ => (1 + ((j + 1 : ℕ) : ℝ)) ^ (-(3 / 2) : ℝ) := by
    have := (summable_nat_add_iff 2).2 (Real.summable_nat_rpow.2 (show (-(3 / 2) : ℝ) < -1 by norm_num))
    refine this.congr fun j => ?_
    push_cast; ring_nf
  refine ⟨ENNReal.ofReal (∑' j : ℕ, (1 + ((j + 1 : ℕ) : ℝ)) ^ (-(3 / 2) : ℝ)) * M,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMt, fun a n x => ?_⟩
  simp only [occ_eq]
  have hm : ∀ k : ℕ, Measurable fun b => pot κ (pos a x b (k + 1)) := fun k =>
    (measurable_pot κ).comp ((measurable_pos a (k + 1)).comp measurable_prodMk_left)
  rw [lintegral_finsetSum _ fun k _ => hm k]
  refine (Finset.sum_le_sum fun k _ => mean_pot hκ.le a x k).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul' ?_ le_rfl
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  exact ENNReal.ofReal_le_ofReal (hs.sum_le_tsum _ fun k _ => by positivity)

/-- **Occupation of the radial motion**: every moment is bounded uniformly over all drifts. -/
theorem occ_half {d : ℝ} (hd : 0 < d) (m : ℕ) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ a : ℝ,
    ∫⁻ b, (∑' j : ℕ, ENNReal.ofReal (Real.exp (-d * condPos 2 a b (j : ℝ≥0)))) ^ m ∂W3 ≤ A := by
  obtain ⟨K, hK, h⟩ := mean_occ (κ := d / 3) (by positivity)
  refine ⟨occConst K m, occConst_lt hK m, fun a => ?_⟩
  have hy : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → HalfPath) => pos a p.1 p.2 1 := measurable_pos a 1
  have h1 := fun n => occ_moment (P := W3) (y := fun x b => pos a x b 1) (measurable_pot (d / 3)) (pot_le_one (by positivity)) hy
    measurable_shift1 (markov a) (h a) m n 0
  have hS := fun n => (measurable_occ (y := fun x b => pos a x b 1) (measurable_pot (d / 3)) hy measurable_shift1 n).comp
    (measurable_prodMk_left (x := (0 : Fin 3 → ℝ)))
  have hle : ∀ (b : Fin 3 → HalfPath) (j : ℕ),
      ENNReal.ofReal (Real.exp (-d * condPos 2 a b (j : ℝ≥0))) ≤ pot (d / 3) (pos a 0 b j) := fun b j => by
    refine (ENNReal.ofReal_le_ofReal (S04B1.exp_condPos_le hd.le two_pos b j)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le, pot, Fin.prod_univ_three]
    simp [pos, mul_assoc]
  have hsum : ∀ b : Fin 3 → HalfPath, ∀ n : ℕ,
      ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (-d * condPos 2 a b (j : ℝ≥0))) ≤
        1 + occ (pot (d / 3)) (fun x b => pos a x b 1) shift1 n 0 b := fun b n => by
    rw [Finset.sum_range_succ', occ_eq, add_comm]
    refine add_le_add ((hle b 0).trans (pot_le_one (by positivity) _)) (Finset.sum_le_sum fun k _ => hle b (k + 1))
  have hlim : ∀ b : Fin 3 → HalfPath, Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (-d * condPos 2 a b (j : ℝ≥0)))) ^ m) atTop
      (𝓝 ((∑' j : ℕ, ENNReal.ofReal (Real.exp (-d * condPos 2 a b (j : ℝ≥0)))) ^ m)) := fun b =>
    ((ENNReal.continuous_pow m).tendsto _).comp
      ((ENNReal.tendsto_nat_tsum _).comp (tendsto_add_atTop_nat 1))
  have hmeas : ∀ n : ℕ, Measurable fun b : Fin 3 → HalfPath =>
      (∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (-d * condPos 2 a b (j : ℝ≥0)))) ^ m := fun n => by
    refine (Finset.measurable_sum _ fun j _ => ?_).pow_const _
    have := (measurable_condPos 2 a).comp (measurable_prodMk_right (y := (j : ℝ≥0)))
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (this.const_mul _))
  calc ∫⁻ b, (∑' j : ℕ, ENNReal.ofReal (Real.exp (-d * condPos 2 a b (j : ℝ≥0)))) ^ m ∂W3
      = ∫⁻ b, liminf (fun n : ℕ =>
          (∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (-d * condPos 2 a b (j : ℝ≥0)))) ^ m) atTop ∂W3 :=
        lintegral_congr fun b => (hlim b).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ b,
          (∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (-d * condPos 2 a b (j : ℝ≥0)))) ^ m ∂W3) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ occConst K m := by
        refine liminf_le_of_le (by isBoundedDefault) fun t ht => ?_
        obtain ⟨n, hn⟩ := ht.exists
        exact hn.trans ((lintegral_mono fun b => pow_le_pow_left₀ zero_le (hsum b n) m).trans (h1 n))

end CriticalFK.P123
