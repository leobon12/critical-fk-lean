import CriticalFK.P1155Cuts

/-! P1155: gluing small translates of the pieces of a function. The energy is
bounded by a constant which does not depend on the partition of unity. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace CriticalFK.P1155

/-- The pieces of `G`, each moved by `s v j`. -/
def glue {ι : Type} (t : Finset ι) (χ : ι → ℂ → ℝ) (v : ι → ℂ) (s : ℝ) (G : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∑ j ∈ t, χ j (z - s • v j) * G (z - s • v j)

theorem dir_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (e : ℂ) :
    ContDiff ℝ ∞ fun z => fderiv ℝ f z e :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem dir_comp {f : ℂ → ℝ} (hc : HasCompactSupport f) (e : ℂ) :
    HasCompactSupport fun z => fderiv ℝ f z e := hc.fderiv_apply (𝕜 := ℝ) e

theorem norm_sq_dir (f : ℂ → ℝ) (z : ℂ) :
    ‖fderiv ℝ f z‖ ^ 2 = fderiv ℝ f z 1 ^ 2 + fderiv ℝ f z Complex.I ^ 2 := by
  rw [QuantumZipper.K3.norm_fderiv_sq_eq_gradInner]
  unfold QuantumZipper.K3.gradInner; ring

theorem shift_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℂ) : ContDiff ℝ ∞ fun z => f (z - a) :=
  hf.comp (contDiff_id.sub contDiff_const)

theorem shift_comp {f : ℂ → ℝ} (hc : HasCompactSupport f) (a : ℂ) :
    HasCompactSupport fun z => f (z - a) := by
  have := hc.comp_homeomorph (Homeomorph.addRight (-a))
  simpa [sub_eq_add_neg, Function.comp_def] using this

theorem glue_smooth {ι : Type} {t : Finset ι} {χ : ι → ℂ → ℝ} {v : ι → ℂ} {s : ℝ} {G : ℂ → ℝ}
    (hχ : ∀ j, ContDiff ℝ ∞ (χ j)) (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (glue t χ v s G) :=
  ContDiff.sum fun j _ => shift_smooth ((hχ j).mul hG) (s • v j)

theorem glue_comp {ι : Type} {t : Finset ι} {χ : ι → ℂ → ℝ} {v : ι → ℂ} {s : ℝ} {G : ℂ → ℝ}
    (hc : HasCompactSupport G) : HasCompactSupport (glue t χ v s G) := by
  classical
  unfold glue
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (shift_comp (f := fun z => χ j z * G z) hc.mul_left (s • v j)).add ih

/-- The derivative of the glued function: moved gradients and commutators. -/
theorem glue_dir {ι : Type} {t : Finset ι} {χ : ι → ℂ → ℝ} {v : ι → ℂ} {s : ℝ} {G : ℂ → ℝ}
    (hχ : ∀ j, ContDiff ℝ ∞ (χ j)) (hG : ContDiff ℝ ∞ G)
    (h1 : ∀ z, G z ≠ 0 → ∀ᶠ y in 𝓝 z, ∑ j ∈ t, χ j y = 1) (z e : ℂ) :
    fderiv ℝ (glue t χ v s G) z e =
      (∑ j ∈ t, χ j (z - s • v j) * fderiv ℝ G (z - s • v j) e) +
      ∑ j ∈ t, ((fderiv ℝ (χ j) (z - s • v j) e * G (z - s • v j)) - fderiv ℝ (χ j) z e * G z) := by
  have hd : ∀ j, HasFDerivAt (fun z => χ j (z - s • v j) * G (z - s • v j))
      (χ j (z - s • v j) • fderiv ℝ G (z - s • v j) + G (z - s • v j) • fderiv ℝ (χ j) (z - s • v j)) z := by
    intro j
    have a : HasFDerivAt (fun z : ℂ => z - s • v j) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).sub_const _
    have b := (((hχ j).differentiable (by simp) (z - s • v j)).hasFDerivAt).comp z a
    have c := ((hG.differentiable (by simp) (z - s • v j)).hasFDerivAt).comp z a
    simpa only [ContinuousLinearMap.comp_id] using! b.mul c
  have h2 : fderiv ℝ (glue t χ v s G) z = ∑ j ∈ t, (χ j (z - s • v j) • fderiv ℝ G (z - s • v j) +
      G (z - s • v j) • fderiv ℝ (χ j) (z - s • v j)) :=
    (HasFDerivAt.fun_sum fun j _ => hd j).fderiv
  have h3 : ∑ j ∈ t, fderiv ℝ (χ j) z e * G z = 0 := by
    by_cases hz : G z = 0
    · simp [hz]
    · have h4 : fderiv ℝ (fun y => ∑ j ∈ t, χ j y) z = 0 := by
        have : (fun y => ∑ j ∈ t, χ j y) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := h1 z hz
        rw [this.fderiv_eq]; simp
      rw [fderiv_fun_sum fun j _ => (hχ j).differentiable (by simp) z] at h4
      rw [← Finset.sum_mul, ← sum_apply, h4]; simp
  rw [h2, Finset.sum_sub_distrib, h3, sub_zero, sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem weighted_sq {ι : Type} (t : Finset ι) (c a : ι → ℝ) (h0 : ∀ j ∈ t, 0 ≤ c j)
    (h2 : ∑ j ∈ t, c j ≤ 2) : (∑ j ∈ t, c j * a j) ^ 2 ≤ 2 * ∑ j ∈ t, c j * a j ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq t (fun j => √(c j)) (fun j => √(c j) * a j)
  have e1 : ∑ j ∈ t, √(c j) * (√(c j) * a j) = ∑ j ∈ t, c j * a j :=
    Finset.sum_congr rfl fun j hj => by rw [← mul_assoc, Real.mul_self_sqrt (h0 j hj)]
  have e2 : ∑ j ∈ t, √(c j) ^ 2 = ∑ j ∈ t, c j :=
    Finset.sum_congr rfl fun j hj => Real.sq_sqrt (h0 j hj)
  have e3 : ∑ j ∈ t, (√(c j) * a j) ^ 2 = ∑ j ∈ t, c j * a j ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [mul_pow, Real.sq_sqrt (h0 j hj)]
  rw [e1, e2, e3] at h
  exact h.trans (mul_le_mul_of_nonneg_right h2
    (Finset.sum_nonneg fun j hj => mul_nonneg (h0 j hj) (sq_nonneg _)))

/-- A product with a function bounded together with its gradient. -/
theorem en_bdd {a G : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    {B A : ℝ} (h1 : ∀ z, |a z| ≤ B) (h2 : ∀ z, ‖fderiv ℝ a z‖ ≤ B)
    (hE : En G ≤ A) (hL : ∫ z, G z ^ 2 ≤ A) : En (fun z => a z * G z) ≤ 4 * B ^ 2 * A := by
  refine (en_mul ha hG hc).trans ?_
  have i1 : ∫ z, a z ^ 2 * ‖fderiv ℝ G z‖ ^ 2 ≤ B ^ 2 * A := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hE (sq_nonneg B))
    unfold En
    rw [← integral_const_mul]
    exact integral_mono (int_mul_en' ha hG hc) ((int_en hG hc).const_mul _) fun z =>
      mul_le_mul_of_nonneg_right ((sq_abs (a z)).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (h1 z) 2)) (sq_nonneg _)
  have i2 : ∫ z, G z ^ 2 * ‖fderiv ℝ a z‖ ^ 2 ≤ B ^ 2 * A := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hL (sq_nonneg B))
    rw [← integral_const_mul]
    refine integral_mono (int_mul_en hG hc ha) ((int_sq hG.continuous hc).const_mul _) fun z => ?_
    show G z ^ 2 * ‖fderiv ℝ a z‖ ^ 2 ≤ B ^ 2 * G z ^ 2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h2 z) 2) (sq_nonneg _)
  linarith

/-- Moved pieces differ little in mean square. -/
theorem sum_shift {ι : Type} (t : Finset ι) (v : ι → ℂ) (s : ℝ) (H : ι → ℂ → ℝ)
    (h1 : ∀ j, ContDiff ℝ ∞ (H j)) (h2 : ∀ j, HasCompactSupport (H j)) {T : ℝ}
    (hT : ∑ j ∈ t, ‖v j‖ ^ 2 * En (H j) ≤ T) :
    ∫ z, (∑ j ∈ t, (H j (z - s • v j) - H j z)) ^ 2 ≤ s ^ 2 * (t.card * T) := by
  have i1 : ∀ j, Integrable fun z => (H j (z - s • v j) - H j z) ^ 2 := fun j =>
    int_sq ((shift_smooth (h1 j) _).sub (h1 j)).continuous ((shift_comp (h2 j) _).sub (h2 j))
  have i2 : Integrable fun z => (t.card : ℝ) * ∑ j ∈ t, (H j (z - s • v j) - H j z) ^ 2 :=
    (integrable_finsetSum t fun j _ => i1 j).const_mul _
  calc ∫ z, (∑ j ∈ t, (H j (z - s • v j) - H j z)) ^ 2
      ≤ ∫ z, (t.card : ℝ) * ∑ j ∈ t, (H j (z - s • v j) - H j z) ^ 2 :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) i2
          (ae_of_all _ fun z => sq_sum_le_card_mul_sum_sq)
    _ = (t.card : ℝ) * ∑ j ∈ t, ∫ z, (H j (z - s • v j) - H j z) ^ 2 := by
        rw [integral_const_mul, integral_finsetSum t fun j _ => i1 j]
    _ ≤ (t.card : ℝ) * ∑ j ∈ t, s ^ 2 * (‖v j‖ ^ 2 * En (H j)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
        refine (sq_shift (h1 j) (h2 j) (s • v j)).trans_eq ?_
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left hT (mul_nonneg (Nat.cast_nonneg (α := ℝ) t.card) (sq_nonneg s))
        nlinarith

end CriticalFK.P1155
