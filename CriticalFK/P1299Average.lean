import CriticalFK.P1299Limit

/-! Averaging the shifts over a large ball against one small bump. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace CriticalFK.P1299

theorem unit_mul {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hb'

/-- One on [1/K,K], zero outside of [1/(2K),2K]. -/
def step (K u : ℝ) : ℝ := max 0 (min 1 (min (2 * K * u - 1) (2 - u / K)))

theorem step_nonneg (K u : ℝ) : 0 ≤ step K u := le_max_left _ _
theorem step_le (K u : ℝ) : step K u ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem step_continuous (K : ℝ) : Continuous (step K) := by unfold step; fun_prop

theorem step_one {K u : ℝ} (hK : 0 < K) (h1 : K⁻¹ ≤ u) (h2 : u ≤ K) : step K u = 1 := by
  have a : 1 ≤ K * u := by
    have := mul_le_mul_of_nonneg_left h1 hK.le
    rwa [mul_inv_cancel₀ hK.ne'] at this
  have b : u / K ≤ 1 := (div_le_one hK).2 h2
  unfold step
  rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

theorem step_support {K u : ℝ} (hK : 0 < K) (h : step K u ≠ 0) : (2 * K)⁻¹ ≤ u ∧ u ≤ 2 * K := by
  have h1 : 0 < min 1 (min (2 * K * u - 1) (2 - u / K)) := by
    by_contra hn
    exact h (max_eq_left (not_lt.1 hn))
  have a : 0 < 2 * K * u - 1 := h1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have b : 0 < 2 - u / K := h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  constructor
  · rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  · have : u / K < 2 := by linarith
    exact ((div_lt_iff₀ hK).1 this).le

variable {ι : Type} [Fintype ι] {X : Type}

def cutoff (s : X → ι → ℝ) (K : ℝ) (x : X) : ℝ := ∏ i, step K (s x i)

theorem cutoff_nonneg (s : X → ι → ℝ) (K : ℝ) (x : X) : 0 ≤ cutoff s K x :=
  Finset.prod_nonneg fun _ _ => step_nonneg _ _
theorem cutoff_le (s : X → ι → ℝ) (K : ℝ) (x : X) : cutoff s K x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => step_nonneg _ _) fun _ _ => step_le _ _
theorem cutoff_support {s : X → ι → ℝ} {K : ℝ} (hK : 0 < K) {x : X} (h : cutoff s K x ≠ 0)
    (i : ι) : (2 * K)⁻¹ ≤ s x i ∧ s x i ≤ 2 * K :=
  step_support hK (Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i))

/-- A fixed bump in the fibre. -/
def bump (z : ι → ℝ) : ℝ := max 0 (1 - ‖z‖)

theorem bump_nonneg (z : ι → ℝ) : 0 ≤ bump z := le_max_left _ _
theorem bump_le (z : ι → ℝ) : bump z ≤ 1 := max_le zero_le_one (by linarith [norm_nonneg z])
theorem bump_continuous : Continuous (bump (ι := ι)) := by unfold bump; fun_prop
theorem bump_support {z : ι → ℝ} (h : bump z ≠ 0) : ‖z‖ ≤ 1 := by
  by_contra hn
  exact h (max_eq_left (by linarith [not_le.1 hn]))
theorem bump_support' {z : ι → ℝ} (h : bump z ≠ 0) (i : ι) : |z i| ≤ 1 := by
  have := (norm_le_pi_norm z i).trans (bump_support h)
  rwa [Real.norm_eq_abs] at this

theorem bump_integrable : Integrable (bump (ι := ι)) := by
  refine bump_continuous.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ι → ℝ) 1) ?_
  intro z hz
  simpa using bump_support hz

variable (ι) in
def bumpMass : ℝ := ∫ z : ι → ℝ, bump z

theorem bumpMass_pos : 0 < bumpMass ι := by
  refine bump_continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero ?_ bump_nonneg
    (x := 0) (by simp [bump])
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ι → ℝ) 1) ?_
  intro z hz
  simpa using bump_support hz

/-- The share of the bumps with centre in the ball. -/
def share (R : ℝ) (z : ι → ℝ) : ℝ := ∫ h in Metric.closedBall (0 : ι → ℝ) R, bump (z - h)

theorem share_le (R : ℝ) (z : ι → ℝ) : share R z ≤ bumpMass ι := by
  have hi : Integrable fun h => bump (z - h) := bump_integrable.comp_sub_left z
  calc share R z ≤ ∫ h, bump (z - h) :=
        setIntegral_le_integral hi (.of_forall fun h => bump_nonneg _)
    _ = bumpMass ι := integral_sub_left_eq_self _ _ z

theorem share_nonneg (R : ℝ) (z : ι → ℝ) : 0 ≤ share R z :=
  integral_nonneg fun _ => bump_nonneg _

theorem share_eq {R K : ℝ} (hR : K + 1 ≤ R) {z : ι → ℝ} (hz : ‖z‖ ≤ K) :
    share R z = bumpMass ι := by
  have h1 : share R z = ∫ h, bump (z - h) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh => ?_
    by_contra hn
    refine hh (mem_closedBall_zero_iff.2 ?_)
    calc ‖h‖ = ‖z - (z - h)‖ := by simp
      _ ≤ ‖z‖ + ‖z - h‖ := norm_sub_le _ _
      _ ≤ R := by linarith [bump_support hn]
  rw [h1]
  exact integral_sub_left_eq_self _ _ z

/-- The difference which vanishes for every shift h. -/
def gapAt (s : X → ι → ℝ) (K : ℝ) (g : X × (ι → ℝ) → ℝ) (h : ι → ℝ) (p : X × (ι → ℝ)) : ℝ :=
  cutoff s K p.1 * (g (p.1, p.2 + h) * bump p.2 * ratio (s p.1) h p.2) -
    cutoff s K p.1 * (g p * bump (p.2 - h))

def bound (ι : Type) [Fintype ι] (K R : ℝ) : ℝ :=
  Real.exp (∑ _i : ι, 2 * K * (2 * K) * R) + 1

theorem gapAt_bound {s : X → ι → ℝ} {K R : ℝ} (hK : 1 ≤ K) {g : X × (ι → ℝ) → ℝ}
    (hg : ∀ p, |g p| ≤ 1) {h : ι → ℝ} (hh : ‖h‖ ≤ R) (p : X × (ι → ℝ)) :
    |gapAt s K g h p| ≤ bound ι K R := by
  have hK0 : 0 < K := by linarith
  have hc0 := cutoff_nonneg s K p.1
  have hc1 := cutoff_le s K p.1
  have h1 : |cutoff s K p.1 * (g (p.1, p.2 + h) * bump p.2 * ratio (s p.1) h p.2)| ≤
      Real.exp (∑ _i : ι, 2 * K * (2 * K) * R) := by
    by_cases hz : cutoff s K p.1 = 0
    · rw [hz, zero_mul, abs_zero]; positivity
    by_cases hb : bump p.2 = 0
    · rw [hb, mul_zero, zero_mul, mul_zero, abs_zero]; positivity
    have hr : ratio (s p.1) h p.2 ≤ Real.exp (∑ _i : ι, 2 * K * (2 * K) * R) := by
      refine (ratio_le (K := 2 * K) (by positivity) (fun i => (cutoff_support hK0 hz i).1)
        fun i => (bump_support' hb i).trans (by linarith)).trans ?_
      refine Real.exp_le_exp.2 (Finset.sum_le_sum fun i _ => ?_)
      have := (norm_le_pi_norm h i).trans hh
      rw [Real.norm_eq_abs] at this
      exact mul_le_mul_of_nonneg_left this (by positivity)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg (bump_nonneg _),
      abs_of_pos (ratio_pos _ _ _)]
    have h2 : |g (p.1, p.2 + h)| * bump p.2 ≤ 1 :=
      unit_mul (hg _) (bump_nonneg _) (bump_le _)
    have h3 : 0 ≤ |g (p.1, p.2 + h)| * bump p.2 := mul_nonneg (abs_nonneg _) (bump_nonneg _)
    calc _ ≤ 1 * (1 * Real.exp (∑ _i : ι, 2 * K * (2 * K) * R)) :=
          mul_le_mul hc1 (mul_le_mul h2 hr (ratio_pos _ _ _).le zero_le_one)
            (mul_nonneg h3 (ratio_pos _ _ _).le) zero_le_one
      _ = _ := by ring
  have h2 : |cutoff s K p.1 * (g p * bump (p.2 - h))| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg (bump_nonneg _)]
    exact unit_mul hc1 (mul_nonneg (abs_nonneg _) (bump_nonneg _))
      (unit_mul (hg _) (bump_nonneg _) (bump_le _))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Averaged over all shifts the first term only sees the Gaussian mean, which is 0 here. -/
theorem gapAt_average {s : X → ι → ℝ} {K R τ : ℝ} (hK : 1 ≤ K) {g : X × (ι → ℝ) → ℝ}
    (hg : ∀ p, |g p| ≤ 1) {x : X} (hgc : Continuous fun z => g (x, z))
    (hg0 : (∀ i, 0 < s x i) → ∫ z, g (x, z) * dens (s x) z = 0)
    (hτ : ∀ s : ι → ℝ, (∀ i, 0 < s i) → (∀ i, s i ≤ 2 * K) →
      ∫ z in (Metric.closedBall (0 : ι → ℝ) (R - 1))ᶜ, dens s z ≤ τ) (hτ0 : 0 ≤ τ)
    (z : ι → ℝ) :
    |(∫ h in Metric.closedBall (0 : ι → ℝ) R, gapAt s K g h (x, z)) +
      cutoff s K x * (g (x, z) * share R z)| ≤ Real.exp (Fintype.card ι * (2 * K)) * τ := by
  have hK0 : 0 < K := by linarith
  have hE : 0 ≤ Real.exp (Fintype.card ι * (2 * K)) * τ := by positivity
  by_cases hz : cutoff s K x = 0
  · simp only [gapAt, hz, zero_mul, sub_zero, integral_zero, add_zero, abs_zero]; exact hE
  have hs := cutoff_support hK0 hz
  have hsp : ∀ i, 0 < s x i := fun i => (inv_pos.2 (by positivity)).trans_le (hs i).1
  let G : (ι → ℝ) → ℝ := fun y => g (x, y) * dens (s x) y
  have hG : Integrable G := by
    refine (dens_integrable hsp).mono' (hgc.mul (dens_continuous _)).aestronglyMeasurable
      (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dens_pos _ _)]
    exact mul_le_of_le_one_left (dens_pos _ _).le (hg _)
  have hGz : Integrable fun h => G (z + h) := hG.comp_add_left z
  let a : ℝ := cutoff s K x * bump z / dens (s x) z
  have e1 : ∀ h, gapAt s K g h (x, z) = a * G (z + h) -
      cutoff s K x * g (x, z) * bump (z - h) := by
    intro h
    simp only [gapAt, ratio_eq, a, G]
    ring
  have hb : Integrable fun h => bump (z - h) := bump_integrable.comp_sub_left z
  have e2 : ∫ h in Metric.closedBall (0 : ι → ℝ) R, gapAt s K g h (x, z) =
      a * (∫ h in Metric.closedBall (0 : ι → ℝ) R, G (z + h)) -
        cutoff s K x * g (x, z) * share R z := by
    simp only [e1]
    rw [integral_sub (hGz.integrableOn.const_mul a) (hb.integrableOn.const_mul _),
      integral_const_mul, integral_const_mul]
    rfl
  have e3 : (∫ h in Metric.closedBall (0 : ι → ℝ) R, G (z + h)) =
      -∫ h in (Metric.closedBall (0 : ι → ℝ) R)ᶜ, G (z + h) := by
    have h1 := integral_add_compl (Metric.isClosed_closedBall (x := (0 : ι → ℝ)) (ε := R)).measurableSet hGz
    have h2 : ∫ h, G (z + h) = 0 := (integral_add_left_eq_self G z).trans (hg0 hsp)
    linarith
  rw [e2, e3]
  have e4 : a * -(∫ h in (Metric.closedBall (0 : ι → ℝ) R)ᶜ, G (z + h)) -
      cutoff s K x * g (x, z) * share R z + cutoff s K x * (g (x, z) * share R z) =
      -(a * ∫ h in (Metric.closedBall (0 : ι → ℝ) R)ᶜ, G (z + h)) := by ring
  rw [e4, abs_neg, abs_mul]
  by_cases hbz : bump z = 0
  · simp only [a, hbz, mul_zero, zero_div, abs_zero, zero_mul]; exact hE
  have hz1 : ‖z‖ ≤ 1 := bump_support hbz
  have ha : |a| ≤ Real.exp (Fintype.card ι * (2 * K)) := by
    have h1 := dens_ge (K := 2 * K) (by positivity) (fun i => (hs i).1) (bump_support' hbz)
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (cutoff_nonneg _ _ _) (bump_nonneg _))
      (dens_pos _ _).le), div_le_iff₀ (dens_pos _ _)]
    have h2 : cutoff s K x * bump z ≤ 1 :=
      unit_mul (cutoff_le _ _ _) (bump_nonneg _) (bump_le _)
    refine h2.trans ?_
    calc (1:ℝ) = Real.exp (Fintype.card ι * (2 * K)) * Real.exp (-(Fintype.card ι * (2 * K))) := by
          rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  refine mul_le_mul ha ?_ (abs_nonneg _) (Real.exp_pos _).le
  have hd : Integrable fun h => dens (s x) (z + h) := (dens_integrable hsp).comp_add_left z
  calc |∫ h in (Metric.closedBall (0 : ι → ℝ) R)ᶜ, G (z + h)|
      ≤ ∫ h in (Metric.closedBall (0 : ι → ℝ) R)ᶜ, dens (s x) (z + h) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hd.integrableOn (.of_forall fun h => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dens_pos _ _)]
        exact mul_le_of_le_one_left (dens_pos _ _).le (hg _)
    _ = ∫ h, (Metric.closedBall (0 : ι → ℝ) R)ᶜ.indicator (fun h => dens (s x) (z + h)) h :=
        (integral_indicator Metric.isClosed_closedBall.measurableSet.compl).symm
    _ ≤ ∫ h, (Metric.closedBall (0 : ι → ℝ) (R - 1))ᶜ.indicator (dens (s x)) (z + h) := by
        have hm := (Metric.isClosed_closedBall (x := (0 : ι → ℝ)) (ε := R - 1)).measurableSet.compl
        refine integral_mono (hd.indicator Metric.isClosed_closedBall.measurableSet.compl)
          (((dens_integrable hsp).indicator hm).comp_add_left z) fun h => ?_
        by_cases hh : h ∈ (Metric.closedBall (0 : ι → ℝ) R)ᶜ
        · have h2 : z + h ∈ (Metric.closedBall (0 : ι → ℝ) (R - 1))ᶜ := by
            intro hn
            refine hh (mem_closedBall_zero_iff.2 ?_)
            have h3 := mem_closedBall_zero_iff.1 hn
            calc ‖h‖ = ‖(z + h) - z‖ := by simp
              _ ≤ ‖z + h‖ + ‖z‖ := norm_sub_le _ _
              _ ≤ R := by linarith
          simp only [indicator_of_mem hh, indicator_of_mem h2, le_refl]
        · simp only [indicator_of_notMem hh]
          exact indicator_nonneg (fun _ _ => (dens_pos _ _).le) _
    _ = ∫ h, (Metric.closedBall (0 : ι → ℝ) (R - 1))ᶜ.indicator (dens (s x)) h :=
        integral_add_left_eq_self _ z
    _ = ∫ h in (Metric.closedBall (0 : ι → ℝ) (R - 1))ᶜ, dens (s x) h :=
        integral_indicator Metric.isClosed_closedBall.measurableSet.compl
    _ ≤ τ := hτ _ hsp fun i => (hs i).2

#print axioms gapAt_average
end CriticalFK.P1299
