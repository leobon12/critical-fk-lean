import CriticalFK.P76PartitionMass
import CriticalFK.P73Proofs
import CriticalFK.P71Disks
import CriticalFK.F14VolumeExact
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars

/-! P384: the recursive codes of F14 and the actual occurrence disks of S03 have
the same number of elements at every perimeter and volume (loops weighted by 2).
Both series solve the same subcritical recursion, with parameter (x/X)^2. -/
noncomputable section
open Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P384
open F14

/-- Uniqueness of a power series with finite nonnegative sums on an interval. -/
theorem coeff_unique {a b : ℕ → ℝ≥0∞} {R : ℝ} (hR : 0 < R)
    (hfin : ∀ x ∈ Ioo 0 R, ∑' n, a n * ENNReal.ofReal x ^ n ≠ ∞)
    (he : ∀ x ∈ Ioo 0 R, ∑' n, a n * ENNReal.ofReal x ^ n = ∑' n, b n * ENNReal.ofReal x ^ n) :
    a = b := by
  have hfin' : ∀ x ∈ Ioo 0 R, ∑' n, b n * ENNReal.ofReal x ^ n ≠ ∞ := fun x hx => he x hx ▸ hfin x hx
  have fin : ∀ {c : ℕ → ℝ≥0∞}, (∀ x ∈ Ioo 0 R, ∑' n, c n * ENNReal.ofReal x ^ n ≠ ∞) →
      ∀ n, c n ≠ ∞ := by
    intro c hc n h
    have h1 := ENNReal.ne_top_of_tsum_ne_top (hc (R / 2) ⟨by linarith, by linarith⟩) n
    rw [h, ENNReal.top_mul (pow_ne_zero _ (ENNReal.ofReal_pos.2 (by linarith)).ne')] at h1
    exact h1 rfl
  have ha := fin hfin
  have hb := fin hfin'
  have real : ∀ {c : ℕ → ℝ≥0∞}, (∀ x ∈ Ioo 0 R, ∑' n, c n * ENNReal.ofReal x ^ n ≠ ∞) →
      ∀ x ∈ Ioo 0 R, (Summable fun n => (c n).toReal * x ^ n) ∧
        ∑' n, (c n).toReal * x ^ n = (∑' n, c n * ENNReal.ofReal x ^ n).toReal := by
    intro c hc x hx
    have ht : ∀ n, (c n).toReal * x ^ n = (c n * ENNReal.ofReal x ^ n).toReal := by
      intro n; rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx.1.le]
    simp only [ht]
    exact ⟨ENNReal.summable_toReal (hc x hx),
      (ENNReal.tsum_toReal_eq fun n => ENNReal.ne_top_of_tsum_ne_top (hc x hx) n).symm⟩
  let c : ℕ → ℝ := fun n => (a n).toReal - (b n).toReal
  let P := FormalMultilinearSeries.ofScalars ℝ c
  have hr : ENNReal.ofReal (R / 2) ≤ P.radius := by
    refine P.le_radius_of_summable (r := (R / 2).toNNReal) ?_
    have hx : R / 2 ∈ Ioo 0 R := ⟨by linarith, by linarith⟩
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((real hfin _ hx).1.add (real hfin' _ hx).1)
    rw [Real.coe_toNNReal _ hx.1.le, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx.1.le _)
    refine (FormalMultilinearSeries.ofScalars_norm ℝ c n).le.trans ?_
    rw [Real.norm_eq_abs, abs_le]
    have h1 := ENNReal.toReal_nonneg (a := a n)
    have h2 := ENNReal.toReal_nonneg (a := b n)
    constructor <;> simp only [c] <;> linarith
  have hpos : 0 < P.radius := lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by linarith)) hr
  have hs := (P.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt
  have hz : P.sum =ᶠ[𝓝 0] 0 := by
    refine (hs.analyticAt.frequently_zero_iff_eventually_zero).1 ?_
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), P.sum x = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hR] with x hx
      have h2 : P.sum x = ∑' n, c n * x ^ n := by
        rw [FormalMultilinearSeries.sum]
        exact tsum_congr fun n => by simp [P, mul_comm]
      rw [h2]
      simp only [c, sub_mul]
      rw [(real hfin _ hx).1.tsum_sub (real hfin' _ hx).1, (real hfin _ hx).2,
        (real hfin' _ hx).2, he x hx, sub_self]
    exact (h1.frequently).filter_mono (nhdsWithin_mono _ fun x (hx : 0 < x) => hx.ne')
  have hP : P = 0 := (hs.congr hz).eq_zero
  funext n
  have h3 : c n = 0 := by
    have h4 : ‖P n‖ = 0 := by rw [hP]; exact norm_zero
    rwa [show ‖P n‖ = ‖c n‖ from FormalMultilinearSeries.ofScalars_norm ℝ c n, norm_eq_zero] at h4
  exact (ENNReal.toReal_eq_toReal_iff' (ha n) (hb n)).1 (sub_eq_zero.1 h3)

theorem critX : criticalX = S03.X := by
  unfold criticalX S03.X
  rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

theorem critC : criticalC = S03.cStar := by
  have h := P75.cStar_mul_X
  have hX := P75.X_pos
  unfold criticalC
  rw [critX, div_eq_iff (by positivity)]
  linarith

/-- Number of well-formed codes with given perimeter and volume. -/
def codeCount (p N : ℕ) : ℝ≥0∞ :=
  ∑' d : DiskCode, if d.WellFormed ∧ d.perimeter = p ∧ d.volume = N then 1 else 0

theorem code_test (p : ℕ) (H : ℕ → ℝ≥0∞) :
    ∑' d : DiskCode, (if d.WellFormed ∧ d.perimeter = p then H d.volume else 0) =
      ∑' N, codeCount p N * H N := by
  have h := tsum_pushforward (fun d : DiskCode => if d.WellFormed ∧ d.perimeter = p
    then (1 : ℝ≥0∞) else 0) DiskCode.volume H
  have e1 : ∀ d : DiskCode, (if d.WellFormed ∧ d.perimeter = p then H d.volume else 0) =
      (if d.WellFormed ∧ d.perimeter = p then (1 : ℝ≥0∞) else 0) * H d.volume := by
    intro d; split_ifs <;> simp
  simp only [e1]
  rw [← h]
  refine tsum_congr fun N => ?_
  congr 1
  refine tsum_congr fun d => ?_
  by_cases h1 : d.volume = N <;> by_cases h2 : d.WellFormed <;>
    by_cases h3 : d.perimeter = p <;> simp [h1, h2, h3]

theorem disk_test (p : ℕ) (x : ℝ) (H : ℕ → ℝ≥0∞) :
    ∑' D : S03.Disk p, S03.diskWeight x D * H (S03.diskVolume D) =
      ∑' N, S03.diskCoefficient p N * (ENNReal.ofReal x ^ N * H N) := by
  have h := tsum_pushforward (fun D : S03.Disk p => (2 : ℝ≥0∞) ^ S03.diskLoops D)
    S03.diskVolume (fun N => ENNReal.ofReal x ^ N * H N)
  simp only [S03.diskWeight, mul_assoc]
  rw [← h]
  exact tsum_congr fun N => by congr

/-- The series of the codes below the critical point. -/
theorem code_series (p : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 S03.X) :
    S03.diskPartition p x = ∑' N, codeCount p N * ENNReal.ofReal x ^ N := by
  have hE := P73.E3_3_of
  have hX := P75.X_pos
  have hc := P75.cStar_pos
  have h1 := congrFun (P76.normalizedPartition_eq_parameterCoeff (P75.U3_criticalDisk_of hE) hE
    hx.1.le hx.2) p
  rw [← activityCoeff_eq_parameterCoeff (P76.activity_parameter_lt_one hx.1.le hx.2),
    P76.normalizedPartition] at h1
  set u := ENNReal.ofReal (2 * x) with hu
  have hu0 : u ^ p ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 (by linarith [hx.1])).ne'
  have hut : u ^ p ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  refine (ENNReal.mul_right_inj hu0 hut).1 (h1.trans ?_)
  rw [← code_test p (fun N => ENNReal.ofReal x ^ N), ← ENNReal.tsum_mul_left, activityCoeff,
    codeAggregate]
  refine tsum_congr fun d => ?_
  by_cases hp : d.perimeter = p
  swap
  · simp [hp]
  by_cases hd : d.WellFormed
  swap
  · simp [hd, codeActivity, normalizedCodeWeight_eq, F14.diskWeight]
  rw [ite_eq_left hp, ite_eq_left ⟨hd, hp⟩, codeActivity, normalizedCodeWeight_eq, F14.diskWeight,
    ite_eq_left hd, hp]
  have hn := disk_nodes_volume d hd
  have hci : criticalC⁻¹ = 2 * S03.X := by
    unfold criticalC; rw [critX]; field_simp
  have ht : 8 * u ^ 2 = ENNReal.ofReal (x / S03.X) ^ 2 := by
    rw [hu, ← ENNReal.ofReal_pow (by linarith [hx.1]),
      ← ENNReal.ofReal_pow (div_nonneg hx.1.le hX.le), ← ENNReal.ofReal_ofNat 8,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    have := P70.units_constants.2.2.1
    rw [div_pow, this]; ring
  rw [ht, ← pow_mul, show 2 * d.nodes = p + d.volume by omega, pow_add, critX, hci,
    show ENNReal.ofReal (x / S03.X) ^ p * ENNReal.ofReal (x / S03.X) ^ d.volume *
      (ENNReal.ofReal (2 * S03.X) ^ p * ENNReal.ofReal S03.X ^ d.volume) =
      (ENNReal.ofReal (x / S03.X) * ENNReal.ofReal (2 * S03.X)) ^ p *
      (ENNReal.ofReal (x / S03.X) * ENNReal.ofReal S03.X) ^ d.volume by
        rw [mul_pow, mul_pow]; ring,
    ← ENNReal.ofReal_mul (div_nonneg hx.1.le hX.le),
    ← ENNReal.ofReal_mul (div_nonneg hx.1.le hX.le)]
  congr 3
  · field_simp
  · exact div_mul_cancel₀ _ hX.ne'

/-- The codes count the actual disks, volume by volume. -/
theorem count_eq (p N : ℕ) : S03.diskCoefficient p N = codeCount p N := by
  refine congrFun (coeff_unique P75.X_pos (fun x hx => ?_) fun x hx => ?_) N
  · rw [← P71.partition_expansion]
    exact P75.diskPartition_ne_top_of_recursion P73.E3_3_of hx.1 hx.2.le p
  · rw [← P71.partition_expansion]
    exact code_series p hx

/-- Every volume functional agrees at the critical weights. -/
theorem weight_test (p : ℕ) (H : ℕ → ℝ≥0∞) :
    ∑' D : S03.Disk p, S03.diskWeight S03.X D * H (S03.diskVolume D) =
      ∑' d : DiskCode, (if d.perimeter = p then F14.diskWeight d else 0) * H d.volume := by
  rw [disk_test]
  simp only [count_eq]
  rw [← code_test p (fun N => ENNReal.ofReal S03.X ^ N * H N)]
  refine tsum_congr fun d => ?_
  by_cases hd : d.WellFormed <;> by_cases hp : d.perimeter = p <;>
    simp [hd, hp, F14.diskWeight, critX]

theorem partition_eq (p : ℕ) : S03.diskPartition p S03.X = partition p := by
  simpa [S03.diskPartition, partition] using weight_test p (fun _ => 1)

theorem f_eq (p : ℕ) : S03.f p = criticalF p := by
  rw [S03.f, criticalF, S03.F, partition_eq, critC, zpow_neg, zpow_natCast, inv_pow]

theorem lintegral_critical (p : ℕ) (g : S03.Disk p → ℝ≥0∞) (x : ℝ) :
    ∫⁻ D, g D ∂ S03.boltzmannDisk p x =
      (S03.diskPartition p x)⁻¹ * ∑' D, S03.diskWeight x D * g D := by
  rw [S03.boltzmannDisk, MeasureTheory.lintegral_smul_measure,
    MeasureTheory.lintegral_sum_measure, smul_eq_mul]
  congr 1
  exact tsum_congr fun D => by
    rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac]; rfl

end CriticalFK.P384
