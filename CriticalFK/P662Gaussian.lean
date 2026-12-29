import CriticalFK.F04SubordinateIncrements
import CriticalFK.P662Clock

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P662
open F04.Subordination

lemma independent_abs_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hi : IndepFun X Y P) [NullSingletonClass (P.map X)] :
    ∀ᵐ ω ∂ P, |X ω| ≠ |Y ω| := by
  have h : ∀ᵐ p ∂(P.map Y).prod (P.map X), |p.2| ≠ |p.1| := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd.abs measurable_fst.abs).compl).2
    exact .of_forall fun y => by
      have ha : ∀ᵐ x ∂ P.map X, x ∉ ({y, -y} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).countable.measure_zero _)
      filter_upwards [ha] with x hx h
      rcases abs_eq_abs.mp h with h | h
      · exact hx (by simp [h])
      · exact hx (by simp [h])
  rw [← hi.symm.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable] at h
  exact ae_of_ae_map (hY.prodMk hX).aemeasurable h

lemma brownian_atomless {a b : ℝ≥0} (hab : a < b) :
    NullSingletonClass (MoT.Lev.wiener.map (fun w : BrownianPath => w b - w a)) := by
  change NullSingletonClass (MoT.Lev.wiener.map ((fun w : BrownianPath => w b) - (fun w => w a)))
  rw [(MoT.S04L1.isPreBrownianReal_wiener.hasLaw_sub b a).map_eq]
  exact nullSingletonClass_gaussianReal (by simpa using (ne_of_gt hab))

lemma brownian_avoid {a b : ℝ≥0} (hab : a < b) {A : Set ℝ} (hA : A.Countable) :
    ∀ᵐ w : BrownianPath ∂ MoT.Lev.wiener, w b - w a ∉ A := by
  letI := brownian_atomless hab
  exact ae_of_ae_map (f := fun w : BrownianPath => w b - w a) (by fun_prop)
    (measure_eq_zero_iff_ae_notMem.1 (hA.measure_zero _))

lemma brownian_disjoint {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    IndepFun (fun w : BrownianPath => w b - w a) (fun w : BrownianPath => w d - w c)
      MoT.Lev.wiener := by
  let t : Fin 4 → ℝ≥0 := ![a, b, c, d]
  have ht : Monotone t := by
    apply Fin.monotone_iff_le_succ.2
    intro i
    fin_cases i <;> simp [t, hab, hbc, hcd]
  exact (MoT.S04L1.isPreBrownianReal_wiener.hasIndepIncrements 3 t ht).indepFun
    (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide)

lemma brownian_disjoint_abs {a b c d : ℝ≥0} (hab : a < b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∀ᵐ w : BrownianPath ∂ MoT.Lev.wiener, |w b - w a| ≠ |w d - w c| := by
  letI := brownian_atomless hab
  exact independent_abs_ne (by fun_prop) (by fun_prop) (brownian_disjoint hab.le hbc hcd)

lemma clock_jump_countable {x : ℝ≥0 → ℝ≥0} (hx : Monotone x) :
    {t | Function.leftLim x t < x t}.Countable := by
  apply hx.countable_not_continuousAt.mono
  intro t ht hc
  exact ht.ne (hc.continuousWithinAt.leftLim_eq)

lemma compose_left {x : ℝ≥0 → ℝ≥0} (hx : Monotone x) (w : BrownianPath)
    {t : ℝ≥0} (ht : 0 < t) (r : ℝ) :
    Function.leftLim (fun s => r * w (x s)) t = r * w (Function.leftLim x t) := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  exact leftLim_eq_of_tendsto ((w.continuous.tendsto _).comp (hx.tendsto_leftLim t) |>.const_mul r)

/-- For a fixed clock, all its Brownian increments are nonzero, avoid any
countable set, and have distinct absolute sizes. -/
lemma brownian_clock {x : ℝ≥0 → ℝ≥0} (hx : Monotone x) {r : ℝ} (hr : r ≠ 0)
    {A : Set ℝ} (hA : A.Countable) :
    ∀ᵐ w : BrownianPath ∂ MoT.Lev.wiener,
      (∀ t, Function.leftLim x t < x t →
        r * (w (x t) - w (Function.leftLim x t)) ≠ 0 ∧
        |r * (w (x t) - w (Function.leftLim x t))| ∉ A) ∧
      Set.InjOn (fun t => |r * (w (x t) - w (Function.leftLim x t))|)
        {t | Function.leftLim x t < x t} := by
  let J := {t | Function.leftLim x t < x t}
  have hJ : J.Countable := clock_jump_countable hx
  have hB : {y : ℝ | |r * y| ∈ A}.Countable := by
    have hs : {y : ℝ | |r * y| ∈ A} ⊆ (fun a => a / r) '' A ∪ (fun a => -a / r) '' A := by
      intro y hy
      rcases le_total 0 (r * y) with h | h
      · left; refine ⟨|r * y|, hy, ?_⟩; dsimp; rw [abs_of_nonneg h, mul_div_cancel_left₀ _ hr]
      · right; refine ⟨|r * y|, hy, ?_⟩; dsimp; rw [abs_of_nonpos h, neg_neg, mul_div_cancel_left₀ _ hr]
    exact ((hA.image _).union (hA.image _)).mono hs
  have h1 : ∀ᵐ w : BrownianPath ∂ MoT.Lev.wiener, ∀ t ∈ J,
      r * (w (x t) - w (Function.leftLim x t)) ≠ 0 ∧
        |r * (w (x t) - w (Function.leftLim x t))| ∉ A := by
    apply (ae_ball_iff hJ).2
    intro t ht
    filter_upwards [brownian_avoid ht (hB.insert 0)] with w hw
    exact ⟨mul_ne_zero hr (fun he => hw (Or.inl he)), fun he => hw (Or.inr he)⟩
  have h2 : ∀ᵐ w : BrownianPath ∂ MoT.Lev.wiener, ∀ s ∈ J, ∀ t ∈ J,
      s < t → |w (x s) - w (Function.leftLim x s)| ≠
        |w (x t) - w (Function.leftLim x t)| := by
    apply (ae_ball_iff hJ).2
    intro s hs
    apply (ae_ball_iff hJ).2
    intro t ht
    by_cases hst : s < t
    · exact (brownian_disjoint_abs hs (hx.le_leftLim hst) ht.le).mono fun w hw _ => hw
    · exact .of_forall fun _ => False.elim ∘ hst
  filter_upwards [h1, h2] with w hw1 hw2
  refine ⟨hw1, fun s hs t ht he => ?_⟩
  have he' : |w (x s) - w (Function.leftLim x s)| = |w (x t) - w (Function.leftLim x t)| := by
    simp only [abs_mul] at he
    exact mul_left_cancel₀ (abs_ne_zero.mpr hr) he
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim (hw2 s hs t ht h he')
  · exact h
  · exact False.elim (hw2 t ht s hs h he'.symm)

end CriticalFK.P662
