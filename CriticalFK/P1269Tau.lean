import CriticalFK.P653OneCell
import CriticalFK.P653SmallBall

/-! P1269: the mean occupation cost of one cell is at least a constant times `θ (1-θ)`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1269
open S07 F04 P653

/-- On the calm event the shifted path stays well inside the quadrant. -/
lemma calm_mem_Al {θ m : ℝ} (hm : 0 < m) (h1 : m ≤ θ) (h2 : m ≤ 1 - θ) {t s : ℝ≥0}
    {w : CadlagPath} (hw : w ∈ calm (m / 4) t) (hs : s ≤ t) :
    (w, s) ∈ P156.Al (θ, 1 - θ) := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < m / 4 by positivity)
  refine ⟨j, fun r hr => ?_⟩
  have h := hw r (hr.trans hs)
  have a1 := abs_le.1 ((norm_fst_le _).trans h)
  have a2 := abs_le.1 ((norm_snd_le _).trans h)
  constructor
  · change _ ≤ θ + (w.val r).1
    linarith
  · change _ ≤ (1 - θ) + (w.val r).2
    linarith

/-- The integrand is at least `2/9` while the perimeter stays in `[1/2, 3/2]`. -/
lemma density_bound {p S : ℝ} (h1 : 1 < p) (h2 : p < 2) (hS : 1 / 2 ≤ S) (hS' : S ≤ 3 / 2) :
    2 / 9 ≤ 1 / S ^ 2 * S ^ (p - 1) := by
  have hS0 : 0 < S := by linarith
  have e1 : 1 / 2 ≤ S ^ (p - 1) := by
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (1 / 2 : ℝ) ^ (p - 1) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hS (by linarith)
  have e2 : 4 / 9 ≤ 1 / S ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  calc (2 / 9 : ℝ) = 4 / 9 * (1 / 2) := by norm_num
    _ ≤ _ := mul_le_mul e2 e1 (by norm_num) (by positivity)

/-- The occupation cost is at least linear in the distance of the target to the ends. -/
theorem tau_lower (h : L5_1) {p : ℝ} (h1 : 1 < p) (h2 : p < 2) :
    ∃ k : ℝ, 0 < k ∧ ∀ θ ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (k * (θ * (1 - θ))) ≤ tau p θ := by
  obtain ⟨t₀, ht, hcalm⟩ := uniform_calm_half h.1
  have ht' : (0 : ℝ) < t₀ := ht
  refine ⟨t₀ / 9, by positivity, fun θ hθ => ?_⟩
  obtain ⟨m, hm, m1, m2, m3⟩ : ∃ m : ℝ≥0, (0 : ℝ) < m ∧ (m : ℝ) ≤ θ ∧ (m : ℝ) ≤ 1 - θ ∧
      θ * (1 - θ) ≤ m := by
    have h0 : 0 < min θ (1 - θ) := lt_min hθ.1 (sub_pos.2 hθ.2)
    refine ⟨⟨min θ (1 - θ), h0.le⟩, h0, min_le_left _ _, min_le_right _ _, le_min ?_ ?_⟩
    · nlinarith [hθ.1, hθ.2, mul_pos hθ.1 hθ.1]
    · nlinarith [hθ.1, hθ.2, mul_pos (sub_pos.2 hθ.2) (sub_pos.2 hθ.2)]
  have hz := split_positive hθ
  have hI := P156.integrated_mean h.1 hz (h.2 _ hz).1 p 1 ENNReal.one_ne_top
  rw [one_mul, show (θ, 1 - θ).1 + (θ, 1 - θ).2 = (1 : ℝ) by ring, one_pow, ENNReal.ofReal_one,
    one_mul] at hI
  change _ ≤ ∫⁻ v, integratedPower p v ∂cornerLaw (θ, 1 - θ)
  rw [hI]
  set A := calm ((m : ℝ) / 4) (m * t₀) with hA
  set C := ENNReal.ofReal (2 / 9 * (m * t₀)) with hC
  have hin : ∀ w, A.indicator (fun _ => C) w ≤
      ∫⁻ s in Ioi (0 : ℝ), (if (w, s.toNNReal) ∈ P156.Al (θ, 1 - θ) then
        ENNReal.ofReal (1 / (((θ, 1 - θ) + w.val s.toNNReal).1 +
          ((θ, 1 - θ) + w.val s.toNNReal).2) ^ 2) *
          (1 * ENNReal.ofReal ((((θ, 1 - θ) + w.val s.toNNReal).1 +
            ((θ, 1 - θ) + w.val s.toNNReal).2) ^ (p - 1))) else 0) := by
    intro w
    by_cases hw : w ∈ A
    swap
    · rw [indicator_of_notMem hw]; exact zero_le
    rw [indicator_of_mem hw]
    calc C = ∫⁻ _ in Ioc (0 : ℝ) (m * t₀), ENNReal.ofReal (2 / 9) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ∫⁻ s in Ioc (0 : ℝ) (m * t₀), _ := setLIntegral_mono' measurableSet_Ioc ?_
      _ ≤ _ := lintegral_mono_set Ioc_subset_Ioi_self
    intro s hs
    have hs' : s.toNNReal ≤ m * t₀ := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]; exact_mod_cast hs.2
    rw [ite_eq_left (calm_mem_Al hm m1 m2 hw hs'), one_mul, ← ENNReal.ofReal_mul (by positivity)]
    have hn := hw _ hs'
    have a1 := abs_le.1 ((norm_fst_le _).trans hn)
    have a2 := abs_le.1 ((norm_snd_le _).trans hn)
    refine ENNReal.ofReal_le_ofReal (density_bound h1 h2 ?_ ?_)
    · change 1 / 2 ≤ (θ + (w.val s.toNNReal).1) + ((1 - θ) + (w.val s.toNNReal).2)
      linarith
    · change (θ + (w.val s.toNNReal).1) + ((1 - θ) + (w.val s.toNNReal).2) ≤ 3 / 2
      linarith
  refine le_trans ?_ (lintegral_mono hin)
  rw [lintegral_indicator_const (measurableSet_calm _ _)]
  calc ENNReal.ofReal (t₀ / 9 * (θ * (1 - θ))) ≤ ENNReal.ofReal (2 / 9 * (m * t₀) * (1 / 2)) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
    _ = C * (1 / 2) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    _ ≤ _ := by gcongr; exact (hcalm m hm).le

end CriticalFK.P1269
#print axioms CriticalFK.P1269.tau_lower
