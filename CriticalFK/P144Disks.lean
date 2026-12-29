import CriticalFK.P144Radii
import Mathlib.Analysis.SpecificLimits.Basic

/-! Verification of all three clauses of `TangentConfiguration`. -/

noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Classical
namespace CriticalFK.P144
open S07

theorem center_re {v : CornerPath} {A : AuxiliaryModel v} {n : ℕ}
    {j : ℝ≥0 × Side} (hn : jumpEnumeration v n = some j) :
    (tangentCenter v A n).re = (diameterPoint v j.1).re := by
  simp only [tangentCenter, hn]
  split_ifs <;> simp

theorem center_im {v : CornerPath} {A : AuxiliaryModel v} {n : ℕ}
    {j : ℝ≥0 × Side} (hn : jumpEnumeration v n = some j) (hr : 0 ≤ A.radius n) :
    |(tangentCenter v A n).im| = A.radius n := by
  simp only [tangentCenter, hn, diameterPoint]
  split_ifs <;> simp [abs_of_nonneg hr]

theorem tangent_ball_real {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hc : |c.im| = r) :
    closedBall c r ∩ {z : ℂ | z.im = 0} = {(c.re : ℂ)} := by
  ext z
  constructor
  · rintro ⟨hz, him⟩
    have hd : ‖z - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hi2 : c.im ^ 2 = r ^ 2 := by rw [← hc, sq_abs]
    have hsq := Complex.sq_norm (z - c)
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, him] at hsq
    have hre : z.re = c.re := by nlinarith [norm_nonneg (z - c), sq_nonneg (z.re - c.re)]
    exact Complex.ext (by simpa using hre) (by simpa using him)
  · intro hz
    obtain rfl := mem_singleton_iff.mp hz
    refine ⟨?_, by simp⟩
    have he : ((c.re : ℂ) - c) = (-c.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simp only [mem_closedBall, dist_eq_norm, he, norm_mul, norm_neg, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, hc, le_refl]

theorem centers_separated {c d : ℂ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hc : |c.im| = r) (hd : |d.im| = s)
    (hgap : 4 * r * s < (c.re - d.re) ^ 2) : r + s < dist c d := by
  have hprod : c.im * d.im ≤ r * s := by
    calc
      c.im * d.im ≤ |c.im * d.im| := le_abs_self _
      _ = r * s := by rw [abs_mul, hc, hd]
  have hc2 : c.im ^ 2 = r ^ 2 := by rw [← hc, sq_abs]
  have hd2 : d.im ^ 2 = s ^ 2 := by rw [← hd, sq_abs]
  have hsq := Complex.sq_norm (c - d)
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (c - d)]

theorem radius_lt_one {v : CornerPath} {r : ℕ → ℝ} (h : RadiusBounds v r)
    {n : ℕ} {j : ℝ≥0 × Side} (hn : jumpEnumeration v n = some j) : r n < 1 :=
  (h n j hn).2.1.trans_le (pow_le_one₀ (by norm_num) (by norm_num))

theorem disk_subset_unit {v : CornerPath} {A : AuxiliaryModel v}
    (h : RadiusBounds v A.radius) {n : ℕ} {j : ℝ≥0 × Side}
    (hn : jumpEnumeration v n = some j) : tangentDisk v A n ⊆ ball (0 : ℂ) 1 := by
  intro z hz
  have hr := h n j hn
  have hd : ‖z - tangentCenter v A n‖ ≤ A.radius n := by
    simpa [tangentDisk, hn, mem_closedBall, dist_eq_norm] using hz
  have hc : ‖tangentCenter v A n‖ ≤ |(diameterPoint v j.1).re| + A.radius n := by
    simpa only [center_re hn, center_im hn hr.1.le] using
      Complex.norm_le_abs_re_add_abs_im (tangentCenter v A n)
  have hz' : ‖z‖ ≤ ‖z - tangentCenter v A n‖ + ‖tangentCenter v A n‖ :=
    by simpa only [add_comm] using norm_le_insert' z (tangentCenter v A n)
  simp only [mem_ball, dist_zero_right]
  linarith [hr.2.2.1]

theorem disk_diameter_intersection {v : CornerPath} (hv : CornerRegular v)
    {A : AuxiliaryModel v} (h : RadiusBounds v A.radius)
    {n : ℕ} {j : ℝ≥0 × Side} (hn : jumpEnumeration v n = some j) :
    tangentDisk v A n ∩ (diameterPoint v '' Icc 0 v.1.toNNReal) =
      {diameterPoint v j.1} := by
  have hr := (h n j hn).1.le
  have hj := (P142.isJumpEnumeration.2 v).1 j |>.mpr ⟨n, hn⟩
  have hreal := tangent_ball_real hr (center_im hn hr)
  have hcre : ((tangentCenter v A n).re : ℂ) = diameterPoint v j.1 := by
    apply Complex.ext
    · simpa using center_re hn
    · simp [diameterPoint]
  rw [hcre] at hreal
  simp only [tangentDisk, hn, Option.isSome_some, ↓reduceIte]
  apply Subset.antisymm
  · intro z hz
    apply (congrArg (fun s : Set ℂ => z ∈ s) hreal).mp
    refine ⟨hz.1, ?_⟩
    obtain ⟨t, _, rfl⟩ := hz.2
    simp [diameterPoint]
  · rintro z rfl
    have hh : diameterPoint v j.1 ∈ closedBall (tangentCenter v A n) (A.radius n) ∩
        {z : ℂ | z.im = 0} := hreal ▸ mem_singleton _
    exact ⟨hh.1, ⟨j.1, ⟨bot_le, ((P142.lt_life hv).mp hj.2.1).le⟩, rfl⟩⟩

theorem disks_disjoint {v : CornerPath} {A : AuxiliaryModel v}
    (h : RadiusBounds v A.radius) {n m : ℕ} (hne : n ≠ m) :
    Disjoint (tangentDisk v A n) (tangentDisk v A m) := by
  wlog hlt : m < n generalizing n m
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne)).symm
  cases hn : jumpEnumeration v n with
  | none => simp [tangentDisk, hn]
  | some j =>
    cases hm : jumpEnumeration v m with
    | none => simp [tangentDisk, hm]
    | some k =>
      have hr := h n j hn
      have hs := h m k hm
      have hs1 := radius_lt_one h hm
      have hgap := hr.2.2.2 m k hlt hm
      have hsep : A.radius n + A.radius m <
          dist (tangentCenter v A n) (tangentCenter v A m) := by
        apply centers_separated hr.1.le hs.1.le (center_im hn hr.1.le) (center_im hm hs.1.le)
        rw [center_re hn, center_re hm]
        nlinarith
      rw [disjoint_left]
      intro z hz hz'
      have hz1 : dist z (tangentCenter v A n) ≤ A.radius n := by
        simpa [tangentDisk, hn] using hz
      have hz2 : dist z (tangentCenter v A m) ≤ A.radius m := by
        simpa [tangentDisk, hm] using hz'
      have hh := dist_triangle_left (tangentCenter v A n) (tangentCenter v A m) z
      linarith

theorem radii_null {v : CornerPath} {r : ℕ → ℝ} (h : RadiusBounds v r) :
    ∀ ε > 0, {n | ε ≤ r n ∧ (jumpEnumeration v n).isSome}.Finite := by
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  apply (finite_Iio N).subset
  intro n hn
  by_contra he
  have hp := hN n (not_lt.mp he)
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hn.2
  have := (h n j hj).2.1
  linarith [hn.1]

theorem tangentConfiguration_of_bounds {v : CornerPath} (hv : CornerRegular v)
    {A : AuxiliaryModel v} (h : RadiusBounds v A.radius) : TangentConfiguration v A :=
  ⟨fun n j hn => ⟨(h n j hn).1, disk_subset_unit h hn,
      disk_diameter_intersection hv h hn⟩,
    fun _ _ hne => disks_disjoint h hne, radii_null h⟩

/-- The disk configuration can be chosen before either side chart. -/
theorem exists_tangentConfiguration {v : CornerPath} (hv : CornerRegular v) :
    ∃ A : AuxiliaryModel v, TangentConfiguration v A := by
  obtain ⟨r, hr⟩ := exists_radii hv
  let A : AuxiliaryModel v := ⟨r, fun _ _ => OnePoint.infty, fun _ => OnePoint.infty⟩
  exact ⟨A, tangentConfiguration_of_bounds hv hr⟩

end CriticalFK.P144
