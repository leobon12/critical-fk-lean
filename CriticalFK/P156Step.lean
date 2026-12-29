import CriticalFK.P156Corner
import CriticalFK.P156Jumps
import CriticalFK.S07DefsCauchy

/-! Test functions of a jump of one coordinate, and one step of the grid sums. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04 S07

variable {P : Measure CadlagPath} {z : ℝ × ℝ} {a : Side} {ε C : ℝ}
  {F G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}

/-- Put the first coordinate on side `a`. -/
def sw (a : Side) (ξ : ℝ × ℝ) : ℝ × ℝ := match a with | .left => ξ | .right => ξ.swap

lemma continuous_sw (a : Side) : Continuous (sw a) := by
  cases a
  · exact continuous_id
  · exact continuous_swap

lemma coordinate_sw (a : Side) (ξ : ℝ × ℝ) : coordinate a (sw a ξ) = ξ.1 := by cases a <;> rfl

lemma sw_int (a : Side) (δ : ℝ≥0) (f : ℝ × ℝ → ℝ) : ∫ ξ, f (sw a ξ) ∂mu2 δ = ∫ ξ, f ξ ∂mu2 δ := by
  cases a
  · rfl
  · exact integral_prod_swap f

/-- A test function `F` of the values before and after a jump on side `a`, and
`G`, which is `F` over the square of the sum after the jump. -/
structure Test (a : Side) (ε C : ℝ) (F G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) : Prop where
  pos : 0 < ε
  cF : Continuous F
  cG : Continuous G
  F0 : ∀ x y, 0 ≤ F (x, y) ∧ F (x, y) ≤ C
  G0 : ∀ x y, 0 ≤ G (x, y) ∧ G (x, y) ≤ C
  eq : ∀ x y, F (x, y) = G (x, y) * (y.1 + y.2) ^ 2
  near : ∀ x y, |coordinate a (y - x)| < ε → G (x, y) = 0
  supp : ∀ x y, y ∉ positiveQuadrant → G (x, y) = 0

/-- Mean of one step. -/
def st (G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (δ : ℝ≥0) (x : ℝ × ℝ) : ℝ := ∫ ξ, G (x, x + ξ) ∂mu2 δ

/-- Integral against the jump density of one coordinate. -/
def KG (a : Side) (G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ u, G (x, x + sw a (u, 0)) / (2 * u ^ 2)

/-- Constant of one step. -/
def Kc (ε C : ℝ) : ℝ := C / min 1 (ε ^ 2)

lemma Test.C0 (h : Test a ε C F G) : 0 ≤ C := (h.G0 0 0).1.trans (h.G0 0 0).2

lemma Test.Kc0 (h : Test a ε C F G) : 0 ≤ Kc ε C := by
  have := h.C0; have := h.pos; unfold Kc; positivity

lemma ind_le {ε : ℝ} (h : 0 < ε) (u : ℝ) : (if |u| < ε then 0 else 1) ≤ min 1 (u ^ 2) / min 1 (ε ^ 2) := by
  have h1 : 0 < min 1 (ε ^ 2) := by positivity
  split_ifs with hu
  · positivity
  · rw [le_div_iff₀ h1, one_mul]
    exact min_le_min_left _ (by rw [← sq_abs u]; exact pow_le_pow_left₀ h.le (not_lt.1 hu) 2)

lemma Test.quad (h : Test a ε C F G) (x ξ : ℝ × ℝ) :
    |G (x, x + sw a ξ)| ≤ Kc ε C * min 1 (ξ.1 ^ 2) := by
  rw [abs_of_nonneg (h.G0 _ _).1]
  have h1 := ind_le h.pos ξ.1
  have h2 : G (x, x + sw a ξ) ≤ C * (if |ξ.1| < ε then 0 else 1) := by
    split_ifs with hu
    · rw [h.near _ _ (by rwa [add_sub_cancel_left, coordinate_sw]), mul_zero]
    · rw [mul_one]; exact (h.G0 _ _).2
  refine h2.trans ((mul_le_mul_of_nonneg_left h1 h.C0).trans (le_of_eq ?_))
  unfold Kc; ring

lemma st_eq (G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (a : Side) (δ : ℝ≥0) (x : ℝ × ℝ) :
    st G δ x = ∫ ξ, G (x, x + sw a ξ) ∂mu2 δ := (sw_int a δ fun ξ => G (x, x + ξ)).symm

lemma Test.st_nonneg (h : Test a ε C F G) (δ : ℝ≥0) (x : ℝ × ℝ) : 0 ≤ st G δ x :=
  integral_nonneg fun _ => (h.G0 _ _).1

lemma int_quad {δ : ℝ≥0} (hδ : 0 < δ) : ∫ ξ : ℝ × ℝ, min 1 (ξ.1 ^ 2) ∂mu2 δ ≤ δ * K0 := by
  rw [integral_fun_fst (fun u : ℝ => min 1 (u ^ 2))]
  simpa using quad_bound hδ

lemma intble_quad (δ : ℝ≥0) : Integrable (fun ξ : ℝ × ℝ => min 1 (ξ.1 ^ 2)) (mu2 δ) :=
  .of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 (.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]; exact min_le_left _ _)

lemma Test.intble (h : Test a ε C F G) (δ : ℝ≥0) (x : ℝ × ℝ) :
    Integrable (fun ξ => G (x, x + ξ)) (mu2 δ) :=
  .of_bound (h.cG.comp (by fun_prop : Continuous fun ξ : ℝ × ℝ => (x, x + ξ))).measurable.aestronglyMeasurable C
    (.of_forall fun ξ => by rw [Real.norm_of_nonneg (h.G0 _ _).1]; exact (h.G0 _ _).2)

lemma Test.st_le (h : Test a ε C F G) {δ : ℝ≥0} (hδ : 0 < δ) (x : ℝ × ℝ) :
    st G δ x ≤ δ * (Kc ε C * K0) := by
  rw [st_eq G a]
  have h2 : ∫ ξ, G (x, x + sw a ξ) ∂mu2 δ ≤ ∫ ξ : ℝ × ℝ, Kc ε C * min 1 (ξ.1 ^ 2) ∂mu2 δ := by
    refine integral_mono_of_nonneg (.of_forall fun _ => (h.G0 _ _).1)
      ((intble_quad δ).const_mul _) (.of_forall fun ξ => (le_abs_self _).trans (h.quad x ξ))
  rw [integral_const_mul] at h2
  have := mul_le_mul_of_nonneg_left (int_quad hδ) h.Kc0
  linarith

lemma Test.st_limit (h : Test a ε C F G) {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n)
    (hδ0 : Tendsto δ atTop (𝓝 0)) {y : ℕ → ℝ × ℝ} {x : ℝ × ℝ} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => st G (δ n) (y n) / δ n) atTop (𝓝 (KG a G x)) := by
  simp only [st_eq G a]
  refine half_limit hδ hδ0 (ψ := fun n ξ => G (y n, y n + sw a ξ)) (fun n => ?_)
    (fun n u v => h.quad (y n) (u, v)) (.of_forall fun u v => ?_)
  · have := continuous_sw a
    exact (h.cG.comp (by fun_prop : Continuous fun ξ : ℝ × ℝ => (y n, y n + sw a ξ))).measurable
  · have hv : Tendsto (fun n => ((u, δ n * v) : ℝ × ℝ)) atTop (𝓝 (u, 0)) := by
      refine tendsto_const_nhds.prodMk_nhds ?_
      simpa using (NNReal.tendsto_coe.2 hδ0).mul_const v
    exact (h.cG.tendsto _).comp (hy.prodMk_nhds (hy.add (((continuous_sw a).tendsto _).comp hv)))

lemma Test.measurable_st (h : Test a ε C F G) (δ : ℝ≥0) : Measurable (st G δ) :=
  (StronglyMeasurable.integral_prod_right' (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => G (p.1, p.1 + p.2))
    (h.cG.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      (p.1, p.1 + p.2))).measurable.stronglyMeasurable).measurable

lemma Test.measurable_KG (h : Test a ε C F G) : Measurable (KG a G) := by
  have := continuous_sw a
  have h1 : Measurable fun p : (ℝ × ℝ) × ℝ => G (p.1, p.1 + sw a (p.2, 0)) :=
    (h.cG.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ =>
      (p.1, p.1 + sw a (p.2, 0)))).measurable
  exact (StronglyMeasurable.integral_prod_right'
    (h1.div (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => 2 * p.2 ^ 2)).stronglyMeasurable).measurable

/-! ### The survival event read from the past -/

def AlPast (z : ℝ × ℝ) (t : ℝ≥0) : Set (Iic t → ℝ × ℝ) :=
  {y | ∃ j : ℕ, ∀ n, z + y ⟨min (Dn n) t, mem_Iic.2 (min_le_right _ _)⟩ ∈ Bx (1 / ((j : ℝ) + 1))}

lemma measurableSet_AlPast (z : ℝ × ℝ) (t : ℝ≥0) : MeasurableSet (AlPast z t) := by
  simp only [AlPast, ofPred_exists, ofPred_forall]
  refine .iUnion fun j => .iInter fun n => ?_
  have : Measurable fun y : Iic t → ℝ × ℝ =>
      z + y ⟨min (Dn n) t, mem_Iic.2 (min_le_right _ _)⟩ :=
    measurable_const.add (measurable_pi_apply
      (⟨min (Dn n) t, mem_Iic.2 (min_le_right _ _)⟩ : Iic t))
  exact this (isClosed_Bx _).measurableSet

lemma past_Al (z : ℝ × ℝ) (t : ℝ≥0) (w : CadlagPath) : past t w ∈ AlPast z t ↔ (w, t) ∈ Al z :=
  exists_congr fun _ => (stays_iff (isClosed_Bx _) z w t).symm

/-- One step after a fixed time, on survival up to that time. -/
theorem al_step (hP : IsCauchyPairLaw P) (z : ℝ × ℝ) (t δ : ℝ≥0)
    {H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ w, (if (w, t) ∈ Al z then H (z + w.val t, z + w.val (t + δ)) else 0) ∂P =
      ∫⁻ w, (if (w, t) ∈ Al z then ∫⁻ ξ, H (z + w.val t, z + w.val t + ξ) ∂mu2 δ else 0) ∂P := by
  have m0 : Measurable fun x : (Iic t → ℝ × ℝ) × (ℝ × ℝ) => z + x.1 ⟨t, mem_Iic.2 le_rfl⟩ :=
    measurable_const.add ((measurable_pi_apply (⟨t, mem_Iic.2 le_rfl⟩ : Iic t)).comp measurable_fst)
  have hF : Measurable fun x : (Iic t → ℝ × ℝ) × (ℝ × ℝ) => if x.1 ∈ AlPast z t then
      H (z + x.1 ⟨t, mem_Iic.2 le_rfl⟩, z + x.1 ⟨t, mem_Iic.2 le_rfl⟩ + x.2) else 0 :=
    Measurable.ite (measurable_fst (measurableSet_AlPast z t))
      (hH.comp (m0.prodMk (m0.add measurable_snd))) measurable_const
  refine Eq.trans (lintegral_congr fun w => ?_) ((step_lint hP t δ hF).trans
    (lintegral_congr fun w => ?_))
  · simp only [past_Al]
    refine if_congr Iff.rfl ?_ rfl
    have : z + w.val (t + δ) = z + w.val t + (w.val (t + δ) - w.val t) := by abel
    rw [this]; rfl
  · simp only [past_Al]
    split_ifs
    · rfl
    · simp

end CriticalFK.P156
