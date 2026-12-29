import CriticalFK.P94Sup
import CriticalFK.P56Covariance
import CriticalFK.P56Splitting
import CriticalFK.P45Brownian
import CriticalFK.P58Additive

/-! The killed additive mass has a mean which grows only linearly in the level of the ceiling. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P94
open S31 P58

lemma diskRegular_diag_le {z x : ℂ} {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.ball z r) :
    diskRegular z r x x ≤ 2 * r := by
  have hn : ‖x - z‖ ≤ r := (mem_ball_iff_norm.1 hx).le
  have h1 : ‖(r : ℂ) ^ 2 - (x - z) * star (x - z)‖ ≤ 2 * r * r := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hr.le]
    nlinarith [norm_nonneg (x - z)]
  unfold diskRegular
  refine (Real.log_le_self (by positivity)).trans ?_
  rwa [div_le_iff₀ hr]

/-- Exponential moments of the coarse circle averages, uniform on the compact. -/
lemma start_moment {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ} (ha : Admissible z r K a)
    {x : ℂ} (hx : x ∈ K) :
    Integrable (fun h : Fld (S01.diskWindow z r) => Real.exp (3 * |circle h x a|))
      (S01.diskLaw z r) ∧
    (∫ h : Fld (S01.diskWindow z r), Real.exp (3 * |circle h x a|) ∂S01.diskLaw z r) ≤
      2 * Real.exp (3 ^ 2 * (a + 2 * r) / 2) := by
  let _ := diskLaw_probability z r
  obtain ⟨hG, h0, hv, -⟩ := P56.A1_ExactCovariance_of z r K a ha
  have hg := hG.hasGaussianLaw_eval (⟨x, hx⟩, ⟨a, self_mem_Ici⟩)
  refine gaussian_exp_abs hg (h0 x hx a le_rfl).1 ?_ 3
  have h := hv x hx a le_rfl a le_rfl
  rw [covariance_self hg.aemeasurable, min_self] at h
  exact h.le.trans (by linarith [diskRegular_diag_le ha.1 (ha.2.2.1 hx)])

lemma start_factor {a b δ β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (hR : 0 < b + 2 * a - β) :
    Real.exp ((2 - δ) * β - (2 - δ) ^ 2 * a / 2) * (1 + (b + 2 * a - β)) ≤
      (1 + b) * (1 + 2 * a) * Real.exp (3 * |β|) := by
  have h1 : (2 - δ) * β - (2 - δ) ^ 2 * a / 2 ≤ 2 * |β| := by
    have h2 : (2 - δ) * β ≤ (2 - δ) * |β| :=
      mul_le_mul_of_nonneg_left (le_abs_self β) (by linarith [hδ.2])
    have h3 : 0 ≤ (2 - δ) ^ 2 * a / 2 := by positivity
    nlinarith [abs_nonneg β, hδ.1]
  have h2 : 1 + (b + 2 * a - β) ≤ (1 + b) * (1 + 2 * a) * Real.exp |β| := by
    have h3 := Real.add_one_le_exp |β|
    have h4 : 1 ≤ (1 + b) * (1 + 2 * a) := by nlinarith [mul_nonneg hb ha]
    have h5 : (1 + b) * (1 + 2 * a) * (|β| + 1) ≤ (1 + b) * (1 + 2 * a) * Real.exp |β| :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith [neg_abs_le β, abs_nonneg β, mul_nonneg hb ha,
      mul_le_mul_of_nonneg_right h4 (abs_nonneg β)]
  calc
    _ ≤ Real.exp (2 * |β|) * ((1 + b) * (1 + 2 * a) * Real.exp |β|) :=
      mul_le_mul (Real.exp_le_exp.2 h1) h2 (by linarith) (Real.exp_pos _).le
    _ = _ := by
      rw [show 3 * |β| = 2 * |β| + |β| by ring, Real.exp_add]
      ring

def startConst (a r : ℝ) : ℝ := (1 + 2 * a) * (2 * Real.exp (3 ^ 2 * (a + 2 * r) / 2))

lemma startConst_pos {a : ℝ} (ha : 0 ≤ a) (r : ℝ) : 0 < startConst a r := by
  unfold startConst; positivity

/-- One point: the starting value costs only a factor `1 + b`. -/
lemma killed_point_mean {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ} (ha : Admissible z r K a)
    {b T δ A : ℝ} (hb : 0 ≤ b) (haT : a ≤ T) (hδ : δ ∈ Icc (0 : ℝ) 1) (hA0 : 0 ≤ A)
    (hmean : ∀ R > 0, (∫ _ in killedEvent false δ a a T R, (1 : ℝ) ∂brownLaw) ≤ A * (1 + R))
    {x : ℂ} (hx : x ∈ K) :
    (∫ h, fieldKilled false b a a (2 - δ) T (fun _ => 1) h x ∂S01.diskLaw z r) ≤
      startConst a r * (1 + b) * A := by
  let _ := diskLaw_probability z r
  have ha0 : 0 ≤ a := by linarith [ha.2.2.2.1]
  obtain ⟨hm, _, _, hp⟩ := (P56.A2_BrownianSplitting_of z r K a ha a le_rfl).1 x hx
  have mX : AEMeasurable (fun h : Fld (S01.diskWindow z r) => circle h x a) (S01.diskLaw z r) :=
    (P57.measurable_circle (U := S01.diskWindow z r) x a).aemeasurable
  let ν := (S01.diskLaw z r).map (fun h => circle h x a)
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff mX).mpr inferInstance
  have mq : Measurable (fun _ : ℝ => (1 : ℝ)) := measurable_const
  have hi : Integrable (killedRaw false b a a (2 - δ) T (fun _ => 1)) (ν.prod brownLaw) :=
    integrable_killedRaw (ν.prod brownLaw) measurable_id.aemeasurable hb (ha0.trans haT) haT hδ
      zero_le_one mq (fun R hR => ⟨zero_le_one, by linarith⟩) false a
  obtain ⟨hs, hsb⟩ := start_moment ha hx
  have me : AEStronglyMeasurable (fun β : ℝ => Real.exp (3 * |β|)) ν := by fun_prop
  have hs' : Integrable (fun β : ℝ => Real.exp (3 * |β|)) ν :=
    (integrable_map_measure me mX).2 hs
  calc
    _ = ∫ h, killedRaw false b a a (2 - δ) T (fun _ => 1) (circle h x a, circlePath x a h)
        ∂S01.diskLaw z r :=
      integral_congr_ae (hp.mono fun h hh => fieldKilled_raw haT le_rfl false _ _ h x hh)
    _ = ∫ p, killedRaw false b a a (2 - δ) T (fun _ => 1) p ∂ν.prod brownLaw := by
      dsimp only [ν]
      rw [← starting_future_law P56.A2_BrownianSplitting_of ha hx]
      exact (integral_map (mX.prodMk hm)
        (measurable_killedRaw false b a a (2 - δ) T mq).aestronglyMeasurable).symm
    _ = ∫ β, (∫ w, killedRaw false b a a (2 - δ) T (fun _ => 1) (β, w) ∂brownLaw) ∂ν :=
      integral_prod _ hi
    _ ≤ ∫ β, (1 + b) * (1 + 2 * a) * A * Real.exp (3 * |β|) ∂ν := by
      apply integral_mono hi.integral_prod_left (hs'.const_mul _)
      intro β
      dsimp only
      rw [killedRaw_integral haT le_rfl false b (2 - δ) β mq, show 2 - (2 - δ) = δ by ring]
      by_cases hR : 0 < b + 2 * a - β
      · calc
          _ ≤ Real.exp ((2 - δ) * β - (2 - δ) ^ 2 * a / 2) * (A * (1 + (b + 2 * a - β))) :=
            mul_le_mul_of_nonneg_left (hmean _ hR) (Real.exp_pos _).le
          _ = (Real.exp ((2 - δ) * β - (2 - δ) ^ 2 * a / 2) * (1 + (b + 2 * a - β))) * A := by
            ring
          _ ≤ ((1 + b) * (1 + 2 * a) * Real.exp (3 * |β|)) * A :=
            mul_le_mul_of_nonneg_right (start_factor ha0 hb hδ hR) hA0
          _ = _ := by ring
      · rw [Measure.restrict_eq_zero.mpr (killedEvent_null haT (le_of_not_gt hR) false δ a),
          integral_zero_measure, mul_zero]
        positivity
    _ = (1 + b) * (1 + 2 * a) * A *
        ∫ h : Fld (S01.diskWindow z r), Real.exp (3 * |circle h x a|) ∂S01.diskLaw z r := by
      rw [integral_const_mul, integral_map mX me]
    _ ≤ (1 + b) * (1 + 2 * a) * A * (2 * Real.exp (3 ^ 2 * (a + 2 * r) / 2)) :=
      mul_le_mul_of_nonneg_left hsb (by positivity)
    _ = _ := by unfold startConst; ring

/-- The additive mass killed at the ceiling. -/
def killedAdd {U : Window} (b a δ T : ℝ) (f : ℂ → ℝ) (h : Fld U) : ℝ :=
  mass f (fun h x => if aliveEvent b a T h x then exponential (2 - δ) T h x else 0) h

/-- Uniform linear bound in the level. -/
theorem killedAdd_mean {z : ℂ} {r : ℝ} {K : Set ℂ} {a : ℝ} (ha : Admissible z r K a)
    {f : C(ℂ, ℝ)} (hf : NonnegTest K f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ b ≥ 0, ∀ T > a, ∀ δ ∈ Icc (0 : ℝ) 1,
      Integrable (killedAdd (U := S01.diskWindow z r) b a δ T f) (S01.diskLaw z r) ∧
      (∫ h, killedAdd b a δ T f h ∂S01.diskLaw z r) ≤
        D * (1 + b) * (δ + 1 / Real.sqrt (T - a)) := by
  let _ := diskLaw_probability z r
  obtain ⟨C, hC, hsurv⟩ := P45.B4_Survival_of.2
  have ha0 : 0 ≤ a := by linarith [ha.2.2.2.1]
  have hf0 : 0 ≤ ∫ x, f x := integral_nonneg hf.2
  refine ⟨startConst a r * C * ∫ x, f x,
    mul_nonneg (mul_nonneg (startConst_pos ha0 r).le hC.le) hf0, ?_⟩
  intro b hb T hT δ hδ
  have ht : 0 < T - a := sub_pos.2 hT
  let g := δ + 1 / Real.sqrt (T - a)
  have hg : 0 ≤ g := add_nonneg hδ.1 (by positivity)
  have hmean (R : ℝ) (hR : R > 0) :
      (∫ _ in killedEvent false δ a a T R, (1 : ℝ) ∂brownLaw) ≤ (C * g) * (1 + R) := by
    change (∫ _ in brownAlive δ a T R, (1 : ℝ) ∂brownLaw) ≤ _
    rw [brownAlive_translate, integral_const]
    simp only [smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ]
    refine (hsurv δ hδ (T - a) ht R hR).trans ?_
    calc
      C * R * g ≤ C * (1 + R) * g := by gcongr; linarith
      _ = _ := by ring
  have he : killedAdd (U := S01.diskWindow z r) b a δ T f =
      mass f (fieldKilled false b a a (2 - δ) T (fun _ => 1)) := by
    funext h
    simp only [killedAdd, S31.mass, fieldKilled, Bool.false_eq_true, false_implies, and_true, mul_one]
  have hi := fieldKilled_spatial_integrable ha hb hT.le le_rfl hδ zero_le_one false
    (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ)))
    (fun R hR => ⟨zero_le_one, by linarith⟩) hf
  rw [he]
  refine ⟨hi.integral_prod_left, ?_⟩
  change (∫ h, (∫ x, f x * fieldKilled false b a a (2 - δ) T (fun _ => 1) h x)
    ∂S01.diskLaw z r) ≤ _
  rw [integral_integral_swap hi]
  calc
    _ ≤ ∫ x, f x * (startConst a r * (1 + b) * (C * g)) := by
      apply integral_mono hi.integral_prod_right ((test_integrable ha.2.1 hf).mul_const _)
      intro x
      dsimp only
      rw [integral_const_mul]
      by_cases hx : x ∈ K
      · exact mul_le_mul_of_nonneg_left
          (killed_point_mean ha hb hT.le hδ (mul_nonneg hC.le hg) hmean hx) (hf.2 x)
      · simp [test_eq_zero hf hx]
    _ = _ := by rw [integral_mul_const]; ring

end CriticalFK.P94
