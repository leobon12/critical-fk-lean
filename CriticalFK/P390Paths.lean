import CriticalFK.S19StatementsSpine
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! P390: finite path sums of a nonnegative kernel, and their meaning for a
measure with the cylinder equations of `HasSpineCylinders`. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P390
open S19

/-- A list is empty or a head with a tail. -/
theorem tsum_list {α : Type*} (g : List α → ℝ≥0∞) :
    ∑' l, g l = g [] + ∑' i, ∑' l, g (i :: l) := by
  let e : Unit ⊕ (α × List α) ≃ List α :=
    { toFun := fun o => match o with
        | .inl _ => []
        | .inr x => x.1 :: x.2
      invFun := fun l => match l with
        | [] => .inl ()
        | i :: l => .inr (i, l)
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  rw [← e.tsum_eq g, ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.tsum_prod']
  simp [e]

/-- Sum over all paths with `n` steps from `p`, weighted by the kernel. -/
def pathSum (T : ℕ → ℕ → ℝ≥0∞) : ℕ → (List ℕ → ℝ≥0∞) → ℕ → ℝ≥0∞
  | 0, F, p => F [p]
  | n + 1, F, p => ∑' q, T p q * pathSum T n (fun l => F (p :: l)) q

theorem pathSum_congr (T : ℕ → ℕ → ℝ≥0∞) (n : ℕ) {F G : List ℕ → ℝ≥0∞} {p : ℕ}
    (h : ∀ l, F (p :: l) = G (p :: l)) : pathSum T n F p = pathSum T n G p := by
  cases n with
  | zero => exact h []
  | succ n =>
    have : (fun l => F (p :: l)) = fun l => G (p :: l) := funext h
    simp only [pathSum, this]

/-- Only paths with `n + 1` entries matter. -/
theorem pathSum_mono (T : ℕ → ℕ → ℝ≥0∞) (n : ℕ) {F G : List ℕ → ℝ≥0∞} {p : ℕ}
    (h : ∀ l, l.length = n + 1 → F l ≤ G l) : pathSum T n F p ≤ pathSum T n G p := by
  induction n generalizing F G p with
  | zero => exact h _ rfl
  | succ n ih =>
    refine ENNReal.tsum_le_tsum fun q => mul_le_mul_right ?_ _
    exact ih fun l hl => h _ (by simp [hl])

theorem pathSum_zero (T : ℕ → ℕ → ℝ≥0∞) (n : ℕ) (p : ℕ) :
    pathSum T n (fun _ => 0) p = 0 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [pathSum, ih]

theorem pathSum_mul (T : ℕ → ℕ → ℝ≥0∞) (n : ℕ) (F : List ℕ → ℝ≥0∞) (c : ℝ≥0∞) (p : ℕ) :
    pathSum T n (fun l => F l * c) p = pathSum T n F p * c := by
  induction n generalizing p F with
  | zero => rfl
  | succ n ih =>
    simp only [pathSum]
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun q => by rw [ih (fun l => F (p :: l)), mul_assoc]

theorem pathSum_add (T : ℕ → ℕ → ℝ≥0∞) (n : ℕ) (F G : List ℕ → ℝ≥0∞) (p : ℕ) :
    pathSum T n (fun l => F l + G l) p = pathSum T n F p + pathSum T n G p := by
  induction n generalizing p F G with
  | zero => rfl
  | succ n ih =>
    simp only [pathSum]
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun q => by
      rw [ih (fun l => F (p :: l)) (fun l => G (p :: l)), mul_add]

theorem pathSum_one {T : ℕ → ℕ → ℝ≥0∞} (hT : ∀ p, ∑' q, T p q = 1) (n : ℕ) (p : ℕ) :
    pathSum T n (fun _ => 1) p = 1 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [pathSum, ih, hT]

theorem pathSum_eq (T : ℕ → ℕ → ℝ≥0∞) (n : ℕ) (F : List ℕ → ℝ≥0∞) (p : ℕ) :
    pathSum T n F p =
      ∑' xs : List ℕ, if xs.length = n then pathMass T p xs * F (p :: xs) else 0 := by
  induction n generalizing p F with
  | zero => rw [tsum_list]; simp [pathSum, pathMass]
  | succ n ih =>
    rw [tsum_list]
    simp only [pathSum, List.length_nil, List.length_cons, add_left_inj, pathMass]
    rw [ite_eq_right (by omega), zero_add]
    refine tsum_congr fun q => ?_
    rw [ih, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun l => ?_
    split_ifs
    · rw [mul_assoc]
    · simp

/-- The first `n + 1` values of a path. -/
def pre (n : ℕ) (x : ℕ → ℕ) : List ℕ := (List.range (n + 1)).map x

theorem pre_eq_iff (n : ℕ) (x : ℕ → ℕ) (p : ℕ) (xs : List ℕ) (h : xs.length = n) :
    pre n x = p :: xs ↔ x 0 = p ∧ ∀ i : Fin xs.length, x (i.val + 1) = xs[i] := by
  subst h
  rw [pre, List.range_succ_eq_map, List.map_cons, List.cons.injEq, List.map_map]
  refine and_congr Iff.rfl ⟨fun H i => ?_, fun H => ?_⟩
  · have := congrArg (fun l => l[i.val]?) H
    simpa using this
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simpa using H ⟨i, h2⟩

theorem measurableSet_cyl (p : ℕ) (xs : List ℕ) :
    MeasurableSet {x : ℕ → ℕ | x 0 = p ∧ ∀ i : Fin xs.length, x (i.val + 1) = xs[i]} := by
  refine MeasurableSet.inter (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const) ?_
  change MeasurableSet {x : ℕ → ℕ | ∀ i : Fin xs.length, x (i.val + 1) = xs[i]}
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const

theorem measurable_pre (n : ℕ) (F : List ℕ → ℝ≥0∞) : Measurable fun x => F (pre n x) := by
  let _ : MeasurableSpace (List ℕ) := ⊤
  have : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ => trivial⟩
  have h : (fun x : ℕ → ℕ => F (pre n x)) =
      (fun y : Fin (n + 1) → ℕ => F (List.ofFn y)) ∘ fun x (i : Fin (n + 1)) => x i := by
    funext x
    simp only [pre, Function.comp]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [-List.ofFn_succ]
  rw [h]
  exact (measurable_of_countable _).comp
    (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ))

/-- Expectation of a function of the first `n + 1` states. -/
theorem lintegral_pre {T : ℕ → ℕ → ℝ≥0∞} {p : ℕ} {μ : Measure (ℕ → ℕ)}
    [IsProbabilityMeasure μ] (h : HasSpineCylinders T p μ) (n : ℕ) (F : List ℕ → ℝ≥0∞) :
    ∫⁻ x, F (pre n x) ∂ μ = pathSum T n F p := by
  have h0 : ∀ᵐ x ∂ μ, x 0 = p := by
    have hm : MeasurableSet {x : ℕ → ℕ | x 0 = p} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    exact (prob_compl_eq_zero_iff hm).2 h.1
  rw [pathSum_eq]
  have key : ∀ᵐ x ∂ μ, F (pre n x) = ∑' xs : List ℕ, if xs.length = n then
      ({x : ℕ → ℕ | x 0 = p ∧ ∀ i : Fin xs.length, x (i.val + 1) = xs[i]}).indicator
        (fun _ => F (p :: xs)) x else 0 := by
    filter_upwards [h0] with x hx
    have hp : pre n x = p :: (pre n x).tail := by
      rw [pre, List.range_succ_eq_map]; simp [hx]
    have hl : (pre n x).tail.length = n := by simp [pre]
    rw [tsum_eq_single (pre n x).tail]
    · rw [ite_eq_left hl, indicator_of_mem, ← hp]
      exact (pre_eq_iff n x p _ hl).1 hp
    · intro xs hxs
      split_ifs with hn
      · refine indicator_of_notMem (fun hx' => hxs ?_) _
        rw [(pre_eq_iff n x p xs hn).2 hx']; rfl
      · rfl
  rw [lintegral_congr_ae key, lintegral_tsum]
  · refine tsum_congr fun xs => ?_
    split_ifs
    · rw [lintegral_indicator_const (measurableSet_cyl p xs), h.2 xs, mul_comm]
    · simp
  · intro xs
    split_ifs
    · exact (measurable_const.indicator (measurableSet_cyl p xs)).aemeasurable
    · exact aemeasurable_const

/-- After the cemetery nothing is seen. -/
theorem pathSum_cemetery {T : ℕ → ℕ → ℝ≥0∞} (hT : ∀ q, T 0 q = if q = 0 then 1 else 0)
    (n : ℕ) (F : List ℕ → ℝ≥0∞) : pathSum T n F 0 = F (List.replicate (n + 1) 0) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [pathSum, hT]
    rw [tsum_eq_single 0 (by intro q hq; simp [hq]), ite_eq_left rfl, one_mul, ih]
    rfl

/-- A completed (killed, or killed and upper-stopped) chain and the kernel
itself have the same sums over paths which do not end in the cemetery. -/
theorem pathSum_gate {T K₀ : ℕ → ℕ → ℝ≥0∞} (G : ℕ → Prop)
    (h0 : ∀ q, T 0 q = if q = 0 then 1 else 0)
    (hT : ∀ p q, p ≠ 0 → q ≠ 0 → T p q = if G q then K₀ p q else 0)
    (hK : ∀ p, K₀ p 0 = 0) (n : ℕ) (F : List ℕ → ℝ≥0∞)
    (hF : ∀ l, F (l ++ [0]) = 0) (p : ℕ) (hp : p ≠ 0) (hG : G p) :
    pathSum T n F p = pathSum K₀ n (fun l => if ∀ q ∈ l, G q then F l else 0) p := by
  induction n generalizing F p with
  | zero => simp [pathSum, hG]
  | succ n ih =>
    simp only [pathSum]
    refine tsum_congr fun q => ?_
    by_cases hq : q = 0
    · subst hq
      rw [pathSum_cemetery h0, hK, zero_mul, List.replicate_succ', ← List.cons_append, hF,
        mul_zero]
    · rw [hT p q hp hq]
      split_ifs with hg
      · rw [ih (fun l => F (p :: l)) (fun l => by rw [← List.cons_append]; exact hF _) q hq hg]
        simp [hG]
      · rw [zero_mul, pathSum_congr K₀ n (G := fun _ => 0), pathSum_zero, mul_zero]
        intro l
        rw [ite_eq_right]
        exact fun h => hg (h q (by simp))

end CriticalFK.P390
