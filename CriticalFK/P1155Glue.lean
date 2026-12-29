import CriticalFK.P1155Shift

/-! P1155: the uniform energy bound for the glued translates. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace CriticalFK.P1155

theorem sum_comp {ι : Type} (t : Finset ι) (H : ι → ℂ → ℝ) (h : ∀ j, HasCompactSupport (H j)) :
    HasCompactSupport fun z => ∑ j ∈ t, H j z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | insert j t hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

variable {ι : Type} {t : Finset ι} {χ : ι → ℂ → ℝ} {v : ι → ℂ}

theorem glue_dir_int (hχ : ∀ j, ContDiff ℝ ∞ (χ j)) (hχc : ∀ j, HasCompactSupport (χ j))
    (h0 : ∀ j z, 0 ≤ χ j z) (hle : ∀ z, ∑ j ∈ t, χ j z ≤ 1) {s T : ℝ}
    (h2 : ∀ z, ∑ j ∈ t, χ j (z - s • v j) ≤ 2) {G : ℂ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (h1 : ∀ z, G z ≠ 0 → ∀ᶠ y in 𝓝 z, ∑ j ∈ t, χ j y = 1) (e : ℂ)
    (hT : ∑ j ∈ t, ‖v j‖ ^ 2 * En (fun z => fderiv ℝ (χ j) z e * G z) ≤ T) :
    ∫ z, fderiv ℝ (glue t χ v s G) z e ^ 2 ≤
      4 * (∫ z, fderiv ℝ G z e ^ 2) + 2 * (s ^ 2 * (t.card * T)) := by
  set H : ι → ℂ → ℝ := fun j z => fderiv ℝ (χ j) z e * G z with hHdef
  have hH : ∀ j, ContDiff ℝ ∞ (H j) := fun j => (dir_smooth (hχ j) e).mul hG
  have hHc : ∀ j, HasCompactSupport (H j) := fun j => hGc.mul_left
  have dG := dir_smooth hG e
  have dGc := dir_comp hGc e
  let X : ι → ℂ → ℝ := fun j z => χ j z * fderiv ℝ G z e ^ 2
  have iX : ∀ j, Integrable (X j) := fun j =>
    ((hχ j).mul (dG.pow 2)).continuous.integrable_of_hasCompactSupport (hχc j).mul_right
  have iXs : ∀ j, Integrable fun z => X j (z - s • v j) := fun j => (iX j).comp_sub_right _
  have iY : Integrable fun z => (∑ j ∈ t, (H j (z - s • v j) - H j z)) ^ 2 :=
    int_sq (ContDiff.sum fun j _ => (shift_smooth (hH j) _).sub (hH j)).continuous
      (sum_comp t _ fun j => (shift_comp (hHc j) _).sub (hHc j))
  have iS : Integrable fun z => ∑ j ∈ t, X j (z - s • v j) := integrable_finsetSum t fun j _ => iXs j
  have pt : ∀ z, fderiv ℝ (glue t χ v s G) z e ^ 2 ≤
      4 * (∑ j ∈ t, X j (z - s • v j)) + 2 * (∑ j ∈ t, (H j (z - s • v j) - H j z)) ^ 2 := by
    intro z
    rw [glue_dir hχ hG h1]
    have a := weighted_sq t (fun j => χ j (z - s • v j)) (fun j => fderiv ℝ G (z - s • v j) e)
      (fun j _ => h0 j _) (h2 z)
    have b := add_sq_le (a := ∑ j ∈ t, χ j (z - s • v j) * fderiv ℝ G (z - s • v j) e)
      (b := ∑ j ∈ t, (H j (z - s • v j) - H j z))
    show (_ + ∑ j ∈ t, (H j (z - s • v j) - H j z)) ^ 2 ≤ _
    have a' : (∑ j ∈ t, χ j (z - s • v j) * fderiv ℝ G (z - s • v j) e) ^ 2 ≤
      2 * ∑ j ∈ t, X j (z - s • v j) := a
    linarith
  have hS : ∫ z, ∑ j ∈ t, X j (z - s • v j) ≤ ∫ z, fderiv ℝ G z e ^ 2 := by
    rw [integral_finsetSum t fun j _ => iXs j]
    simp only [integral_sub_right_eq_self (X _)]
    rw [← integral_finsetSum t fun j _ => iX j]
    refine integral_mono (integrable_finsetSum t fun j _ => iX j) (int_sq dG.continuous dGc) fun z => ?_
    show ∑ j ∈ t, χ j z * fderiv ℝ G z e ^ 2 ≤ _
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (hle z)
  have hY := sum_shift t v s H hH hHc hT
  calc _ ≤ ∫ z, (4 * (∑ j ∈ t, X j (z - s • v j)) + 2 * (∑ j ∈ t, (H j (z - s • v j) - H j z)) ^ 2) :=
        integral_mono (int_sq (dir_smooth (glue_smooth hχ hG) e).continuous (dir_comp (glue_comp hGc) e))
          ((iS.const_mul 4).add (iY.const_mul 2)) pt
    _ = 4 * (∫ z, ∑ j ∈ t, X j (z - s • v j)) + 2 * ∫ z, (∑ j ∈ t, (H j (z - s • v j) - H j z)) ^ 2 := by
        rw [integral_add (iS.const_mul 4) (iY.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith

theorem en_split {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    En f = (∫ z, fderiv ℝ f z 1 ^ 2) + ∫ z, fderiv ℝ f z Complex.I ^ 2 := by
  rw [← integral_add (int_sq (dir_smooth hf 1).continuous (dir_comp hc 1))
    (int_sq (dir_smooth hf Complex.I).continuous (dir_comp hc Complex.I))]
  exact integral_congr_ae (ae_of_all _ (norm_sq_dir f))

/-- All bounds for one cutoff. -/
theorem exists_bounds {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ z, |a z| ≤ B) ∧ (∀ z, ‖fderiv ℝ a z‖ ≤ B) ∧
      ∀ e : ℂ, (e = 1 ∨ e = Complex.I) → (∀ z, |fderiv ℝ a z e| ≤ B) ∧
        ∀ z, ‖fderiv ℝ (fun z => fderiv ℝ a z e) z‖ ≤ B := by
  obtain ⟨b1, h1⟩ := hc.exists_bound_of_continuous ha.continuous
  obtain ⟨b2, h2⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (ha.continuous_fderiv (by simp))
  have k : ∀ e : ℂ, ∃ b, ∀ z, ‖fderiv ℝ (fun z => fderiv ℝ a z e) z‖ ≤ b := fun e =>
    ((dir_comp hc e).fderiv ℝ).exists_bound_of_continuous ((dir_smooth ha e).continuous_fderiv (by simp))
  obtain ⟨b3, h3⟩ := k 1
  obtain ⟨b4, h4⟩ := k Complex.I
  have m1 := le_abs_self b1
  have m2 := le_abs_self b2
  have m3 := le_abs_self b3
  have m4 := le_abs_self b4
  have p1 := abs_nonneg b1
  have p2 := abs_nonneg b2
  have p3 := abs_nonneg b3
  have p4 := abs_nonneg b4
  refine ⟨|b1| + |b2| + |b3| + |b4|, by positivity, fun z => ?_, fun z => ?_, fun e he => ⟨fun z => ?_, fun z => ?_⟩⟩
  · have := h1 z; rw [Real.norm_eq_abs] at this; linarith
  · have := h2 z; linarith
  · have h5 : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
    have := (fderiv ℝ a z).le_opNorm e
    rw [h5, mul_one, Real.norm_eq_abs] at this
    linarith [h2 z]
  · rcases he with rfl | rfl
    · linarith [h3 z]
    · linarith [h4 z]

/-- **Glued translates**: the energy bound does not depend on the partition. -/
theorem glue_energy (hχ : ∀ j, ContDiff ℝ ∞ (χ j)) (hχc : ∀ j, HasCompactSupport (χ j))
    (h0 : ∀ j z, 0 ≤ χ j z) (hle : ∀ z, ∑ j ∈ t, χ j z ≤ 1) {A ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ G : ℂ → ℝ, ContDiff ℝ ∞ G → HasCompactSupport G →
      (∀ z, G z ≠ 0 → ∀ᶠ y in 𝓝 z, ∑ j ∈ t, χ j y = 1) → En G ≤ A → ∫ z, G z ^ 2 ≤ A →
      En (glue t χ v s G) ≤ 4 * A + 1 ∧ ∫ z, (glue t χ v s G z - G z) ^ 2 ≤ ε := by
  choose B hB0 b1 b2 b3 using fun j => exists_bounds (hχ j) (hχc j)
  set T : ℝ := ∑ j ∈ t, ‖v j‖ ^ 2 * (4 * B j ^ 2 * A) with hTd
  set Q : ℝ := ∑ j ∈ t, B j * ‖v j‖ with hQ
  have c0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have c1 : Tendsto (fun s : ℝ => s * Q) (𝓝[>] 0) (𝓝 0) := by simpa using c0.mul_const Q
  have c2 : Tendsto (fun s : ℝ => s ^ 2 * (t.card * T)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (c0.pow 2).mul_const (t.card * T)
  filter_upwards [c1.eventually_lt_const one_pos, c2.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num),
    c2.eventually_lt_const hε, self_mem_nhdsWithin] with s h3 h4 h5 hs G hG hGc h1 hE hL
  have hs : 0 < s := hs
  have h2 : ∀ z, ∑ j ∈ t, χ j (z - s • v j) ≤ 2 := by
    intro z
    have k : ∀ j ∈ t, χ j (z - s • v j) ≤ χ j z + s * (B j * ‖v j‖) := by
      intro j _
      have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := χ j) (C := B j)
        (fun x _ => (hχ j).differentiable (by simp) x) (fun x _ => b2 j x) (mem_univ z)
        (mem_univ (z - s • v j))
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs] at this
      linarith [le_abs_self (χ j (z - s • v j) - χ j z)]
    refine (Finset.sum_le_sum k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hle z]
  have hT : ∀ e : ℂ, (e = 1 ∨ e = Complex.I) →
      ∑ j ∈ t, ‖v j‖ ^ 2 * En (fun z => fderiv ℝ (χ j) z e * G z) ≤ T := fun e he =>
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (en_bdd (dir_smooth (hχ j) e) hG hGc (b3 j e he).1 (b3 j e he).2 hE hL) (sq_nonneg _)
  constructor
  · have k1 := glue_dir_int hχ hχc h0 hle h2 hG hGc h1 1 (hT 1 (Or.inl rfl))
    have k2 := glue_dir_int hχ hχc h0 hle h2 hG hGc h1 Complex.I (hT _ (Or.inr rfl))
    rw [en_split (glue_smooth hχ hG) (glue_comp hGc)]
    rw [en_split hG hGc] at hE
    linarith
  · have k : ∀ z, glue t χ v s G z - G z =
        ∑ j ∈ t, (χ j (z - s • v j) * G (z - s • v j) - χ j z * G z) := by
      intro z
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      by_cases hz : G z = 0
      · simp [glue, hz]
      · rw [(h1 z hz).self_of_nhds, one_mul]; rfl
    simp only [k]
    refine (sum_shift t v s (fun j z => χ j z * G z) (fun j => (hχ j).mul hG)
      (fun j => hGc.mul_left) (T := T) ?_).trans h5.le
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (en_bdd (hχ j) hG hGc (b1 j) (b2 j) hE hL) (sq_nonneg _)

end CriticalFK.P1155
