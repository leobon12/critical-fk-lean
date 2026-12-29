import CriticalFK.P156Step

/-! Bounded continuous test functions which increase to the power of a jump of
one coordinate and one sign, inside the open quadrant. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04 S07

/-- Truncation to `[0,1]`. -/
def cl (x : ℝ) : ℝ := max 0 (min 1 x)

lemma cl_nonneg (x : ℝ) : 0 ≤ cl x := le_max_left _ _
lemma cl_le (x : ℝ) : cl x ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma cl_mono : Monotone cl := fun _ _ h => max_le_max_left _ (min_le_min_left _ h)
lemma cl_zero {x : ℝ} (h : x ≤ 0) : cl x = 0 := max_eq_left ((min_le_right _ _).trans h)
lemma cl_one {x : ℝ} (h : 1 ≤ x) : cl x = 1 := by unfold cl; rw [min_eq_left h]; exact max_eq_right zero_le_one
lemma continuous_cl : Continuous cl := by unfold cl; fun_prop

/-- Ramp: zero up to `1/m`, one after `2/m`. -/
def ra1 (m : ℕ) (x : ℝ) : ℝ := cl ((m + 1) * x - 1)

lemma ra1_mono (x : ℝ) : Monotone fun m => ra1 m x := fun i j hij => by
  have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
  rcases le_total x 0 with h | h
  · have : ra1 i x = 0 := cl_zero (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    simp only [this]; exact cl_nonneg _
  · exact cl_mono (by nlinarith)

lemma ra1_zero {m : ℕ} {x : ℝ} (h : x ≤ 1 / ((m : ℝ) + 1)) : ra1 m x = 0 := cl_zero (by
  have hm : (0 : ℝ) < m + 1 := by positivity
  rw [le_div_iff₀ hm] at h; linarith)

lemma ra1_zero' {m : ℕ} {x : ℝ} (h : x ≤ 0) : ra1 m x = 0 := ra1_zero (h.trans (by positivity))

lemma ra1_ev {x : ℝ} (h : 0 < x) : ∀ᶠ m in atTop, ra1 m x = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / x)
  filter_upwards [eventually_ge_atTop n] with m hm
  refine cl_one ?_
  have : 2 / x ≤ m := hn.trans (Nat.cast_le.2 hm)
  rw [div_le_iff₀ h] at this; nlinarith

lemma continuous_ra1 (m : ℕ) : Continuous (ra1 m) := continuous_cl.comp (by fun_prop)

/-- The truncated power. -/
def pw (p : ℝ) (m : ℕ) (x : ℝ) : ℝ := (max 0 (min x (m + 1))) ^ p

variable {p : ℝ}

lemma pw_nonneg (p : ℝ) (m : ℕ) (x : ℝ) : 0 ≤ pw p m x := Real.rpow_nonneg (le_max_left _ _) _

lemma pw_mono (hp : 0 < p) (x : ℝ) : Monotone fun m => pw p m x := fun i j hij =>
  Real.rpow_le_rpow (le_max_left _ _) (max_le_max_left _ (min_le_min_left _
    (add_le_add_left (Nat.cast_le.2 hij) 1))) hp.le

lemma pw_le (hp : 0 < p) (m : ℕ) (x : ℝ) : pw p m x ≤ ((m : ℝ) + 1) ^ p :=
  Real.rpow_le_rpow (le_max_left _ _) (max_le (by positivity) (min_le_right _ _)) hp.le

lemma pw_ev {x : ℝ} (h : 0 < x) : ∀ᶠ m in atTop, pw p m x = x ^ p := by
  obtain ⟨n, hn⟩ := exists_nat_ge x
  filter_upwards [eventually_ge_atTop n] with m hm
  have : x ≤ m + 1 := (hn.trans (Nat.cast_le.2 hm)).trans (by linarith)
  unfold pw; rw [min_eq_left this, max_eq_right h.le]

lemma continuous_pw (hp : 0 < p) (m : ℕ) : Continuous (pw p m) :=
  (by fun_prop : Continuous fun x : ℝ => max 0 (min x ((m : ℝ) + 1))).rpow_const fun _ => .inr hp.le

/-- Both coordinates away from the axes. -/
def ch (m : ℕ) (y : ℝ × ℝ) : ℝ := ra1 m y.1 * ra1 m y.2

lemma ch_nonneg (m : ℕ) (y : ℝ × ℝ) : 0 ≤ ch m y := mul_nonneg (cl_nonneg _) (cl_nonneg _)
lemma ch_le (m : ℕ) (y : ℝ × ℝ) : ch m y ≤ 1 := mul_le_one₀ (cl_le _) (cl_nonneg _) (cl_le _)
lemma ch_mono (y : ℝ × ℝ) : Monotone fun m => ch m y := fun _ _ h =>
  mul_le_mul (ra1_mono _ h) (ra1_mono _ h) (cl_nonneg _) (cl_nonneg _)
lemma ch_out {m : ℕ} {y : ℝ × ℝ} (h : y ∉ positiveQuadrant) : ch m y = 0 := by
  rcases not_and_or.1 h with h | h
  · exact mul_eq_zero_of_left (ra1_zero' (not_lt.1 h)) _
  · exact mul_eq_zero_of_right _ (ra1_zero' (not_lt.1 h))
lemma ch_ev {y : ℝ × ℝ} (h : y ∈ positiveQuadrant) : ∀ᶠ m in atTop, ch m y = 1 := by
  filter_upwards [ra1_ev h.1, ra1_ev h.2] with m h1 h2
  rw [ch, h1, h2, one_mul]
lemma continuous_ch (m : ℕ) : Continuous (ch m) :=
  ((continuous_ra1 m).comp continuous_fst).mul ((continuous_ra1 m).comp continuous_snd)

/-- The test functions; `σ` is the sign. -/
def Fm (a : Side) (σ p : ℝ) (m : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ch m x.1 * ch m x.2 * (ra1 m (σ * coordinate a (x.2 - x.1)) * pw p m (σ * coordinate a (x.2 - x.1)))

def Gm (a : Side) (σ p : ℝ) (m : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Fm a σ p m x / (max (x.2.1 + x.2.2) (1 / ((m : ℝ) + 1))) ^ 2

/-- Their limit. -/
def fo (a : Side) (σ p : ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if x.1 ∈ positiveQuadrant ∧ x.2 ∈ positiveQuadrant ∧ 0 < σ * coordinate a (x.2 - x.1) then
    (σ * coordinate a (x.2 - x.1)) ^ p else 0

variable {a : Side} {σ : ℝ}

lemma Fm_nonneg (m : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) : 0 ≤ Fm a σ p m x :=
  mul_nonneg (mul_nonneg (ch_nonneg _ _) (ch_nonneg _ _)) (mul_nonneg (cl_nonneg _) (pw_nonneg _ _ _))

lemma Fm_le (hp : 0 < p) (m : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) : Fm a σ p m x ≤ ((m : ℝ) + 1) ^ p := by
  have h1 : ch m x.1 * ch m x.2 ≤ 1 := mul_le_one₀ (ch_le _ _) (ch_nonneg _ _) (ch_le _ _)
  have h2 := mul_le_mul (cl_le ((m + 1) * (σ * coordinate a (x.2 - x.1)) - 1))
    (pw_le hp m (σ * coordinate a (x.2 - x.1))) (pw_nonneg _ _ _) zero_le_one
  have h3 := mul_le_mul h1 h2 (mul_nonneg (cl_nonneg _) (pw_nonneg _ _ _)) zero_le_one
  simpa [Fm, ra1] using h3

lemma Fm_mono (hp : 0 < p) (x : (ℝ × ℝ) × (ℝ × ℝ)) : Monotone fun m => Fm a σ p m x := fun _ _ h =>
  mul_le_mul (mul_le_mul (ch_mono _ h) (ch_mono _ h) (ch_nonneg _ _) (ch_nonneg _ _))
    (mul_le_mul (ra1_mono _ h) (pw_mono hp _ h) (pw_nonneg _ _ _) (cl_nonneg _))
    (mul_nonneg (cl_nonneg _) (pw_nonneg _ _ _)) (mul_nonneg (ch_nonneg _ _) (ch_nonneg _ _))

lemma Fm_tendsto (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    Tendsto (fun m => Fm a σ p m x) atTop (𝓝 (fo a σ p x)) := by
  unfold fo
  split_ifs with h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [ch_ev h.1, ch_ev h.2.1, ra1_ev h.2.2, pw_ev (p := p) h.2.2] with m h1 h2 h3 h4
    rw [Fm, h1, h2, h3, h4]; ring
  · refine tendsto_const_nhds.congr fun m => ?_
    unfold Fm
    by_cases h1 : x.1 ∈ positiveQuadrant
    · by_cases h2 : x.2 ∈ positiveQuadrant
      · rw [ra1_zero' (not_lt.1 fun h3 => h ⟨h1, h2, h3⟩)]; ring
      · rw [ch_out h2]; ring
    · rw [ch_out h1]; ring

lemma Gm_eq (m : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    Gm a σ p m x = Fm a σ p m x / (x.2.1 + x.2.2) ^ 2 := by
  by_cases h : ch m x.2 = 0
  · have : Fm a σ p m x = 0 := by unfold Fm; rw [h]; ring
    rw [Gm, this, zero_div, zero_div]
  · have hq : x.2 ∈ positiveQuadrant := by by_contra hq; exact h (ch_out hq)
    have h1 : 1 / ((m : ℝ) + 1) ≤ x.2.1 := by
      by_contra hc
      exact h (mul_eq_zero_of_left (ra1_zero (not_le.1 hc).le) _)
    rw [Gm, max_eq_left (by linarith [hq.2])]

lemma continuous_Fm (hp : 0 < p) (m : ℕ) : Continuous (Fm a σ p m) := by
  have h1 := continuous_ch m
  have h2 := continuous_ra1 m
  have h3 := continuous_pw hp m
  have h4 : Continuous (coordinate a) := by cases a <;> [exact continuous_fst; exact continuous_snd]
  unfold Fm; fun_prop

lemma continuous_Gm (hp : 0 < p) (m : ℕ) : Continuous (Gm a σ p m) := by
  refine (continuous_Fm hp m).div (by fun_prop) fun x => ?_
  have : 0 < max (x.2.1 + x.2.2) (1 / ((m : ℝ) + 1)) := lt_max_of_lt_right (by positivity)
  positivity

/-- The family satisfies the requirements of the compensation formula. -/
theorem test_family (hp : 0 < p) (hσ : |σ| = 1) (a : Side) (m : ℕ) :
    Test a (1 / ((m : ℝ) + 1)) (((m : ℝ) + 1) ^ p * (m + 1) ^ 2) (Fm a σ p m) (Gm a σ p m) := by
  have hm : (1 : ℝ) ≤ m + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hmp : 0 < ((m : ℝ) + 1) ^ p := by positivity
  refine ⟨by positivity, continuous_Fm hp m, continuous_Gm hp m, fun x y => ⟨Fm_nonneg _ _,
    (Fm_le hp m _).trans (le_mul_of_one_le_right hmp.le (one_le_pow₀ hm))⟩, fun x y => ⟨?_, ?_⟩,
    fun x y => ?_, fun x y h => ?_, fun x y h => ?_⟩
  · exact div_nonneg (Fm_nonneg _ _) (sq_nonneg _)
  · have h1 : 1 / ((m : ℝ) + 1) ≤ max (y.1 + y.2) (1 / ((m : ℝ) + 1)) := le_max_right _ _
    have h0 : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have h2 := pow_le_pow_left₀ h0.le h1 2
    change Fm a σ p m (x, y) / (max (y.1 + y.2) (1 / ((m : ℝ) + 1))) ^ 2 ≤ _
    rw [div_le_iff₀ (by positivity)]
    refine (Fm_le hp m _).trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right hmp.le ?_
    calc (1 : ℝ) = (m + 1) ^ 2 * (1 / ((m : ℝ) + 1)) ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  · rw [Gm_eq]
    by_cases hy : y ∈ positiveQuadrant
    · have : 0 < y.1 + y.2 := add_pos hy.1 hy.2
      change _ = _ / (y.1 + y.2) ^ 2 * _
      field_simp
    · have : Fm a σ p m (x, y) = 0 := by unfold Fm; rw [ch_out hy]; ring
      rw [this]; ring
  · have : ra1 m (σ * coordinate a (y - x)) = 0 := ra1_zero (by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hσ, one_mul]; exact h.le)
    have : Fm a σ p m (x, y) = 0 := by unfold Fm; rw [this]; ring
    rw [Gm, this, zero_div]
  · have : Fm a σ p m (x, y) = 0 := by unfold Fm; rw [ch_out h]; ring
    rw [Gm, this, zero_div]

/-- Rate of the power of jumps on side `a` with sign `σ`, over the square of the sum. -/
def Kf (a : Side) (σ p : ℝ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (fo a σ p (x, x + sw a (u, 0)) /
    ((x + sw a (u, 0)).1 + (x + sw a (u, 0)).2) ^ 2 / (2 * u ^ 2))

variable {ε C : ℝ} {F G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}

lemma Test.ofReal_KG (h : Test a ε C F G) (x : ℝ × ℝ) : ENNReal.ofReal (KG a G x) =
    ∫⁻ u, ENNReal.ofReal (G (x, x + sw a (u, 0)) / (2 * u ^ 2)) := by
  have := continuous_sw a
  have hc : Measurable fun u : ℝ => G (x, x + sw a (u, 0)) / (2 * u ^ 2) :=
    (h.cG.comp (by fun_prop : Continuous fun u : ℝ => (x, x + sw a (u, 0)))).measurable.div (by fun_prop)
  refine ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun u => div_nonneg (h.G0 _ _).1 (by positivity))
  refine (integrable_env (Kc ε C)).mono' hc.aestronglyMeasurable (.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * u ^ 2)]
  gcongr
  exact h.quad x (u, 0)

lemma KG_mono (hp : 0 < p) (hσ : |σ| = 1) (x : ℝ × ℝ) :
    Monotone fun m => ENNReal.ofReal (KG a (Gm a σ p m) x) := fun i j hij => by
  simp only [(test_family hp hσ a _).ofReal_KG]
  refine lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_
  simp only [Gm_eq]
  gcongr
  exact Fm_mono hp _ hij

lemma KG_tendsto (hp : 0 < p) (hσ : |σ| = 1) (x : ℝ × ℝ) :
    Tendsto (fun m => ENNReal.ofReal (KG a (Gm a σ p m) x)) atTop (𝓝 (Kf a σ p x)) := by
  simp only [(test_family hp hσ a _).ofReal_KG]
  have := continuous_sw a
  refine lintegral_tendsto_of_tendsto_of_monotone (fun m => ?_) (.of_forall fun u i j hij => ?_)
    (.of_forall fun u => ?_)
  · exact ((((test_family hp hσ a m).cG.comp (by fun_prop : Continuous fun u : ℝ =>
      (x, x + sw a (u, 0)))).measurable.div (by fun_prop)).ennreal_ofReal).aemeasurable
  · refine ENNReal.ofReal_le_ofReal ?_
    simp only [Gm_eq]
    gcongr
    exact Fm_mono hp _ hij
  · refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    simp only [Gm_eq]
    exact ((Fm_tendsto _).div_const _).div_const _

end CriticalFK.P156
