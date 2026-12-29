import CriticalFK.P495SideRoot

/-! P495: a single modulus for all boundary roots and cyclically neighbouring slots. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P495
open S48 S04

theorem uniformContinuous_of_int_periodic {Y : Type*} [PseudoMetricSpace Y]
    {f : ℝ → Y} (hf : Continuous f) (hp : ∀ t (m : ℤ), f (t + m) = f t) :
    UniformContinuous f := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn : UniformContinuousOn f (Icc (-1 : ℝ) 2)) ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun {x y} hxy => ?_⟩
  have hxy' : |x - y| < 1 := by simpa only [Real.dist_eq] using hxy.trans_le (min_le_right _ _)
  have hx0 := Int.fract_nonneg x
  have hx1 := Int.fract_lt_one x
  have he := Int.fract_add_floor x
  have hx : x - (⌊x⌋ : ℝ) ∈ Icc (-1 : ℝ) 2 := by constructor <;> linarith
  have hy : y - (⌊x⌋ : ℝ) ∈ Icc (-1 : ℝ) 2 := by
    obtain ⟨h1, h2⟩ := abs_lt.mp hxy'
    constructor <;> linarith
  have hh := hd (x := x - (⌊x⌋ : ℝ)) hx (y := y - (⌊x⌋ : ℝ)) hy
    (by simpa only [dist_sub_right] using hxy.trans_le (min_le_left _ _))
  have hxp : f (x - (⌊x⌋ : ℝ)) = f x := by simpa only [Int.cast_neg, sub_eq_add_neg] using hp x (-⌊x⌋)
  have hyp : f (y - (⌊x⌋ : ℝ)) = f y := by simpa only [Int.cast_neg, sub_eq_add_neg] using hp y (-⌊x⌋)
  rwa [hxp, hyp] at hh

theorem regular_label_uniform {y : LoopDisk} (hy : RegularDisk y) :
    UniformContinuous (fun t => (OnePoint.some (y.label t) : ST3.Sphere)) := by
  apply uniformContinuous_of_int_periodic
  · exact OnePoint.continuous_coe.comp (P91.label_cont zero_lt_one hy.2.1
      (mem_sphere_zero_iff_norm.mp hy.1))
  · intro t m
    exact congrArg OnePoint.some (P114.label_int _ _ t m)

theorem reroot_label_modulus {y : LoopDisk} (hy : RegularDisk y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t u v, |u - v| < δ →
      dist (OnePoint.some ((rerootDisk y t).label u) : ST3.Sphere)
        (OnePoint.some ((rerootDisk y t).label v)) < ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp (regular_label_uniform hy) ε hε
  refine ⟨δ, hδ, fun t u v huv => ?_⟩
  rw [rerootDisk_label hy, rerootDisk_label hy]
  exact hd (by simpa only [Real.dist_eq, add_sub_add_left_eq_sub] using huv)

theorem label_fraction_mod (ν : MeasureTheory.Measure ℂ) (z : ℂ) {k : ℕ} (hk : 0 < k) (a : ℕ) :
    boundaryLabel ν z ((a % k : ℕ) / (k : ℝ)) = boundaryLabel ν z (a / (k : ℝ)) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have he : (a : ℝ) / k = (a % k : ℕ) / (k : ℝ) + (a / k : ℕ) := by
    have ha : (a : ℝ) = (a % k : ℕ) + k * (a / k : ℕ) := by
      exact_mod_cast (Nat.mod_add_div a k).symm
    apply (div_eq_iff hk').mpr
    rw [add_mul, div_mul_cancel₀ _ hk']
    nlinarith
  rw [he]
  exact (P114.label_int ν z _ (a / k : ℕ)).symm

#print axioms uniformContinuous_of_int_periodic
#print axioms reroot_label_modulus
#print axioms label_fraction_mod
end CriticalFK.P495
