import CriticalFK.P1319Defs

/-! P1319: the quantitative estimates needed to assemble the approach. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1319
open S10 P801 P1180 P1246

theorem height_bound {A : Window} {g : PlaneField} {v : ℂ → ℝ} {e σ M : ℝ}
    (hv : Harmonic (points A) v)
    (hg : ∀ φ : PlaneTest, tsupport φ ⊆ points A → g φ = ∫ z, v z * φ z)
    (ν : PlaneTest) (hs : tsupport ν ⊆ points A) (hn : ∀ z, 0 ≤ ν z)
    (hq : ∀ z, ν z ≠ 0 → 0 ≤ σ * (e - v z) ∧ σ * (e - v z) ≤ M) :
    0 ≤ σ * (e * mass ν - g ν) ∧ σ * (e * mass ν - g ν) ≤ M * mass ν := by
  have hi : Integrable (ν : ℂ → ℝ) :=
    ν.continuous.integrable_of_hasCompactSupport ν.hasCompactSupport
  have hvν := Lib.N30_2Ker.integrable_mul_test hv ν hs
  have hqν : Integrable (fun z => σ * (e - v z) * ν z) := by
    convert ((hi.const_mul e).sub hvν).const_mul σ using 1
    ext z
    dsimp
    ring
  have heq : σ * (e * mass ν - g ν) = ∫ z, σ * (e - v z) * ν z := by
    rw [hg ν hs, mass, ← integral_const_mul, ← integral_sub (hi.const_mul e) hvν,
      ← integral_const_mul]
    congr 1
    ext z
    ring
  rw [heq]
  constructor
  · apply integral_nonneg
    intro z
    change 0 ≤ σ * (e - v z) * ν z
    by_cases hz : ν z = 0
    · rw [hz, mul_zero]
    · exact mul_nonneg (hq z hz).1 (hn z)
  · rw [mass, ← integral_const_mul]
    apply integral_mono hqν (hi.const_mul M)
    intro z
    change σ * (e - v z) * ν z ≤ M * ν z
    by_cases hz : ν z = 0
    · rw [hz, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hq z hz).2 (hn z)

theorem Profiles.height_scale_zero {d : ℝ} (P : Profiles d) (C : ℝ) :
    Tendsto (fun n => 4 * C * (P.a n / P.t n)) atTop (𝓝 0) := by
  have h := P.ratio_zero.mul P.t_zero
  simp only [mul_zero] at h
  have heq : (fun n => P.a n / P.t n ^ 2 * P.t n) = fun n => P.a n / P.t n := by
    funext n
    field_simp [(P.t_pos n).ne']
  rw [heq] at h
  simpa using h.const_mul (4 * C)

/-- The radial energy estimate in the larger side controls the annulus. -/
theorem annulus_energy_bound {W W₂ : S10.Wall} {s s₂ : Side} (hW₂ : W₂.Valid)
    {ν : PlaneTest} {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (hn : ∀ z, 0 ≤ ν z) (hm : mass ν ≤ 2 / t)
    (he : greenCov (points (sideWindow W₂ s₂)) ν ν ≤ 2 * a * mass ν ^ 2) :
    0 ≤ greenCov (points (sideWindow W s ⊓ sideWindow W₂ s₂)) ν ν ∧
      greenCov (points (sideWindow W s ⊓ sideWindow W₂ s₂)) ν ν ≤ 8 * (a / t ^ 2) := by
  have hmono := Lib.N30_5FinMkCov.green_mono (P206.side_admissible hW₂ s₂)
    (inf_le_right : sideWindow W s ⊓ sideWindow W₂ s₂ ≤ sideWindow W₂ s₂) ν
  refine ⟨hmono.1, hmono.2.trans (he.trans ?_)⟩
  have hm0 : 0 ≤ mass ν := integral_nonneg hn
  calc
    2 * a * mass ν ^ 2 ≤ 2 * a * (2 / t) ^ 2 := by gcongr
    _ = 8 * (a / t ^ 2) := by ring

#print axioms height_bound
#print axioms annulus_energy_bound
end CriticalFK.P1319
