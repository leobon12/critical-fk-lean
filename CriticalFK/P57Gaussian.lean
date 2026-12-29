import CriticalFK.P57Conditional

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57
open S31

lemma diskRegular_upper {z x : ℂ} {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.ball z r) :
    diskRegular z r x x ≤ 2 * r := by
  have hx' : ‖x - z‖ ≤ r := by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hx).le
  have hnorm : ‖(r : ℂ) ^ 2 - (x - z) * star (x - z)‖ ≤ 2 * r ^ 2 := by
    have hh := norm_sub_le ((r : ℂ) ^ 2) ((x - z) * star (x - z))
    simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      norm_mul, norm_star] at hh
    nlinarith [norm_nonneg (x - z)]
  exact (Real.log_le_self (div_nonneg (norm_nonneg _) hr.le)).trans
    ((div_le_iff₀ hr).2 (by nlinarith))

lemma circle_exp_moment (hA : S31.A1_ExactCovariance)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ : ℝ} (ha : Admissible z r K t₀)
    {n : ℝ} (hn : t₀ ≤ n) {x : ℂ} (hx : x ∈ K) (t : ℝ) :
    Integrable (fun h => Real.exp (t * circle h x n)) (S01.diskLaw z r) ∧
      (∫ h, Real.exp (t * circle h x n) ∂S01.diskLaw z r) =
        Real.exp (t ^ 2 * (n + diskRegular z r x x) / 2) := by
  obtain ⟨hg, hm, hc, _⟩ := hA z r K t₀ ha
  have hG := hg.hasGaussianLaw_eval ((⟨x, hx⟩ : K), (⟨n, hn⟩ : Ici t₀))
  haveI := hG.isProbabilityMeasure
  have hv : Var[fun h => circle h x n; S01.diskLaw z r] = n + diskRegular z r x x := by
    rw [← covariance_self (hm x hx n hn).2.aemeasurable]
    simpa only [min_self] using hc x hx n hn n hn
  have hl : HasLaw (fun h => circle h x n)
      (gaussianReal 0 (n + diskRegular z r x x).toNNReal) (S01.diskLaw z r) :=
    ⟨hG.aemeasurable, by rw [hG.map_eq_gaussianReal, (hm x hx n hn).1, hv]⟩
  have hv0 : 0 ≤ n + diskRegular z r x x := hv ▸ variance_nonneg _ _
  have he := mgf_gaussianReal hl t
  rw [Real.coe_toNNReal _ hv0] at he
  refine ⟨?_, ?_⟩
  · rw [← mgf_pos_iff, he]
    positivity
  · rw [← mgf, he]
    congr 1
    ring

lemma max_exp_bound {s : ℝ} (hs : 0 < s) (R : ℝ) : max 0 R ≤ s * Real.exp (R / s) := by
  by_cases hR : 0 ≤ R
  · rw [max_eq_right hR]
    have he : R / s ≤ Real.exp (R / s) := le_trans (by linarith) (Real.add_one_le_exp _)
    simpa only [mul_comm] using (div_le_iff₀ hs).mp he
  · rw [max_eq_left (le_of_not_ge hR)]
    positivity

lemma tilted_weight_envelope {b n δ β : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hsmall : δ * Real.sqrt n ≤ 1) :
    Real.exp ((2 - δ) * β - (2 - δ) ^ 2 * n / 2) *
      weight δ (max 0 (b + 2 * n - β)) ≤
      (2 * Real.sqrt n * Real.exp ((b + 2 * n) / Real.sqrt n - (2 - δ) ^ 2 * n / 2)) *
        Real.exp ((2 - δ - 1 / Real.sqrt n) * β) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hw := (weight_bounds hδ.1 (le_max_left 0 (b + 2 * n - β))).2
  have he := max_exp_bound hs (b + 2 * n - β)
  calc
    _ ≤ Real.exp ((2 - δ) * β - (2 - δ) ^ 2 * n / 2) *
        (2 * Real.sqrt n * Real.exp ((b + 2 * n - β) / Real.sqrt n)) :=
      mul_le_mul_of_nonneg_left (hw.trans (by linarith)) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm (Real.exp _) (2 * Real.sqrt n), mul_assoc (2 * Real.sqrt n),
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

lemma small_exponent_bound {b n δ G g : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hs : δ * Real.sqrt n ≤ 1)
    (hG : 0 ≤ G) (hg : g ≤ G) :
    (b + 2 * n) / Real.sqrt n - (2 - δ) ^ 2 * n / 2 +
      (2 - δ - 1 / Real.sqrt n) ^ 2 * (n + g) / 2 ≤ b + 2 + 2 * G := by
  have hn0 : 0 ≤ n := by linarith
  have hr : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hr1 : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn
  have hr2 := Real.sq_sqrt hn0
  have hi : 1 / Real.sqrt n ≤ 1 := (div_le_one hr).2 hr1
  have ht : (2 - δ - 1 / Real.sqrt n) ∈ Icc (0 : ℝ) 2 :=
    ⟨by linarith [hδ.2], by have := one_div_pos.mpr hr; linarith [hδ.1]⟩
  have ht2 : (2 - δ - 1 / Real.sqrt n) ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
  have hbg : (2 - δ - 1 / Real.sqrt n) ^ 2 * g ≤ 4 * G :=
    (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ht2 hG)
  have hbr : b / Real.sqrt n ≤ b := (div_le_iff₀ hr).2 (by nlinarith)
  have he : (b + 2 * n) / Real.sqrt n - (2 - δ) ^ 2 * n / 2 +
      (2 - δ - 1 / Real.sqrt n) ^ 2 * n / 2 = b / Real.sqrt n + δ * Real.sqrt n + 1 / 2 := by
    field_simp
    nlinarith [hr2]
  nlinarith

end CriticalFK.P57
