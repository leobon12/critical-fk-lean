import CriticalFK.S01DefsPullback

noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem homogeneous_scale (u v t : ℂ) (ht : t ≠ 0) :
    homogeneous (t * u) (t * v) = homogeneous u v := by
  by_cases hv : v = 0
  · simp [homogeneous, hv]
  · simp [homogeneous, hv, ht, mul_div_mul_left _ _ ht]

theorem fractional_homogeneous (a b c d u v : ℂ) (huv : u ≠ 0 ∨ v ≠ 0) :
    fractional a b c d (homogeneous u v) =
      homogeneous (a * u + b * v) (c * u + d * v) := by
  by_cases hv : v = 0
  · subst v
    have hu := huv.resolve_right (not_not.mpr rfl)
    simpa [homogeneous, fractional, pole, mul_comm] using
      (homogeneous_scale a c u hu).symm
  · have hn : a * (u / v) + b = (a * u + b * v) / v := by field_simp
    have hd : c * (u / v) + d = (c * u + d * v) / v := by field_simp
    simp only [homogeneous, ite_eq_right hv, fractional, pt]
    change homogeneous (a * (u / v) + b) (c * (u / v) + d) =
      homogeneous (a * u + b * v) (c * u + d * v)
    rw [hn, hd]
    simpa only [div_eq_mul_inv, mul_comm] using
      homogeneous_scale (a * u + b * v) (c * u + d * v) v⁻¹ (inv_ne_zero hv)

theorem matrix_pair_ne (a b c d u v : ℂ) (hd : a * d - b * c ≠ 0)
    (huv : u ≠ 0 ∨ v ≠ 0) : a * u + b * v ≠ 0 ∨ c * u + d * v ≠ 0 := by
  by_contra h
  push Not at h
  have hu : (a * d - b * c) * u = 0 := by linear_combination d * h.1 - b * h.2
  have hv : (a * d - b * c) * v = 0 := by linear_combination a * h.2 - c * h.1
  exact huv.elim (fun h => h ((mul_eq_zero.mp hu).resolve_left hd))
    (fun h => h ((mul_eq_zero.mp hv).resolve_left hd))

theorem inversion_homogeneous (u v : ℂ) (huv : u ≠ 0 ∨ v ≠ 0) :
    inversion (homogeneous u v) = homogeneous v u := by
  simpa only [inversion, zero_mul, one_mul, zero_add, add_zero] using
    fractional_homogeneous 0 1 1 0 u v huv

theorem homogeneous_ne_pole (u v : ℂ) : homogeneous u v ≠ pole ↔ v ≠ 0 := by
  by_cases hv : v = 0 <;> simp [homogeneous, hv, pt, pole]

theorem chartCoordinate_homogeneous (j : Bool) (u v : ℂ)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    chartCoordinate j (homogeneous u v) = if j then v / u else u / v := by
  cases j
  · by_cases hv : v = 0 <;> simp [chartCoordinate, homogeneous, hv, pt, pole]
  · simp only [chartCoordinate, ite_true, inversion_homogeneous u v huv]
    by_cases hu : u = 0 <;> simp [homogeneous, hu, pt, pole]

theorem fractional_inverse (a b c d : ℂ) (hd : a * d - b * c ≠ 0) (x : Sphere) :
    fractional d (-b) (-c) a (fractional a b c d x) = x := by
  have hh (u v : ℂ) (huv : u ≠ 0 ∨ v ≠ 0) :
      fractional d (-b) (-c) a (fractional a b c d (homogeneous u v)) =
        homogeneous u v := by
    rw [fractional_homogeneous _ _ _ _ _ _ huv,
      fractional_homogeneous _ _ _ _ _ _ (matrix_pair_ne _ _ _ _ _ _ hd huv)]
    have hu : d * (a * u + b * v) + -b * (c * u + d * v) = (a * d - b * c) * u := by ring
    have hv : -c * (a * u + b * v) + a * (c * u + d * v) = (a * d - b * c) * v := by ring
    rw [hu, hv, homogeneous_scale _ _ _ hd]
  induction x using OnePoint.rec with
  | infty => simpa [homogeneous, pole] using hh 1 0 (Or.inl one_ne_zero)
  | coe z => simpa [homogeneous, pt] using hh z 1 (Or.inr one_ne_zero)

theorem isMobius_symm (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) : IsMobius f.symm := by
  obtain ⟨a, b, c, d, hd, he⟩ := hf
  refine ⟨d, -b, -c, a, ?_, ?_⟩
  · convert hd using 1; ring
  · intro x
    have hh := fractional_inverse a b c d hd (f.symm x)
    rw [← he, f.apply_symm_apply] at hh
    exact hh.symm

end CriticalFK.P48
