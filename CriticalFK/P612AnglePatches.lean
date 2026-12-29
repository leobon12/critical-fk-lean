import CriticalFK.P612SlabOverlap

/-! P612: the overlap patches cover the circle except for its two cuts. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical Real
namespace CriticalFK.P612
open S49 P603

theorem map_restrict_image_patch {A B : Set ℝ} {f : ℝ → ℂ} {μ : Measure ℝ}
    (hf : Measurable f) (hi : InjOn f A) (hA : μ Aᶜ = 0)
    (hB : MeasurableSet B) (hBA : B ⊆ A) :
    (μ.map f).restrict (f '' B) = (μ.restrict B).map f := by
  have hIm : MeasurableSet (f '' B) := hB.image_of_measurable_injOn hf (hi.mono hBA)
  ext C hC
  rw [Measure.restrict_apply hC, Measure.map_apply hf (hC.inter hIm),
    Measure.map_apply hf hC, Measure.restrict_apply (hf hC)]
  apply measure_congr
  apply Filter.eventuallyEqSet_iff.2
  filter_upwards [show ∀ᵐ x ∂μ, x ∈ A from by rw [ae_iff]; exact hA] with x hx
  change (f x ∈ C ∧ f x ∈ f '' B) ↔ f x ∈ C ∧ x ∈ B
  refine and_congr_right fun _ => ⟨?_, fun hb => mem_image_of_mem f hb⟩
  rintro ⟨y, hy, he⟩
  exact hi (hBA hy) hx he ▸ hy

def angleShift (c : ℝ) (n : ℤ) : ℝ := c + n * (2 * π)

theorem E_angleShift (c : ℝ) (n : ℤ) : E (angleShift c n) = E c := by
  unfold angleShift E
  push_cast
  rw [mul_add, Complex.exp_add]
  have he : Complex.I * (n * (2 * (π : ℂ))) = n * (2 * π * Complex.I) := by ring
  rw [he, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

theorem E_eq_integer {x y : ℝ} (he : E x = E y) :
    ∃ n : ℤ, x = y + n * (2 * π) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  refine ⟨n, ?_⟩
  have hc : (x : ℂ) = y + n * (2 * π) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hn]
    ring
  exact_mod_cast hc

def anglePatch (c : ℝ) (n : ℤ) : Set ℂ :=
  (fun x : ℝ => E x) '' overlapAngles (angleShift c n)

theorem angle_patches_cover (c : ℝ) {z : ℂ} (hz : z ∈ S04.boundaryCircle)
    (hz1 : z ≠ -1) (hz2 : E c * z ≠ -1) : z ∈ ⋃ n : ℤ, anglePatch c n := by
  obtain ⟨x, hx, rfl⟩ := (show z ∈ (fun x : ℝ => E x) '' Jc by
    rw [P625.angle_image]; exact ⟨hz, hz1⟩)
  obtain ⟨y, hy, hey⟩ := (show E c * E x ∈ (fun x : ℝ => E x) '' Jc by
    rw [P625.angle_image]
    exact ⟨by show ‖E c * E x‖ = 1; rw [norm_mul, norm_Er, norm_Er, one_mul], hz2⟩)
  have he : E y = E ((x + c : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, E_add]
    exact hey
  obtain ⟨n, hn⟩ := E_eq_integer he
  apply mem_iUnion.2
  refine ⟨n, x, ⟨hx, ?_⟩, rfl⟩
  change x + angleShift c n ∈ Jc
  have hxy : x + angleShift c n = y := by rw [hn, angleShift]; ring
  rwa [hxy]

theorem angle_inj : InjOn (fun x : ℝ => E x) Jc := by
  intro x hx y hy he
  exact Complex.ofReal_injective (E_inj (by simpa using abs_lt.2 hx)
    (by simpa using abs_lt.2 hy) he)

theorem angle_inj_shift (c : ℝ) :
    InjOn (fun x : ℝ => E x) ((fun x : ℝ => x + c) ⁻¹' Jc) := by
  intro x hx y hy he
  apply add_right_cancel (b := c)
  apply angle_inj hx hy
  simp only [Complex.ofReal_add, E_add, he]

end CriticalFK.P612
