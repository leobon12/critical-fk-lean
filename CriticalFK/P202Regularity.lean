import CriticalFK.P202Moments

/-! P202: the uniform negative regularity of the free field, up to the boundary of the domain. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric
open scoped ENNReal NNReal

namespace CriticalFK.P202
open S10 InteractingSLE.Sobolev

/-! ### The cutoffs -/

/-- One on the disc of radius three, zero off the disc of radius four. -/
def beta : ContDiffBump (0 : ℂ) := ⟨3, 4, by norm_num, by norm_num⟩

def cutAt (g : ℂ) (ρ : ℝ) (w : ℂ) : ℝ := beta ((w - g) / (ρ : ℂ))

theorem contDiff_cutAt (g : ℂ) (ρ : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutAt g ρ) :=
  beta.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem norm_quot {g w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) : ‖(w - g) / (ρ : ℂ)‖ = dist w g / ρ := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, dist_eq_norm]

theorem cutAt_one {g w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : dist w g ≤ 3 * ρ) : cutAt g ρ w = 1 := by
  refine beta.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_quot hρ, div_le_iff₀ hρ]; exact h

theorem cutAt_zero {g w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : 4 * ρ ≤ dist w g) : cutAt g ρ w = 0 := by
  refine beta.zero_of_le_dist ?_
  rw [dist_zero_right, norm_quot hρ, le_div_iff₀ hρ]; exact h

theorem abs_cutAt (g w : ℂ) (ρ : ℝ) : |cutAt g ρ w| ≤ 1 := by
  unfold cutAt; rw [abs_of_nonneg beta.nonneg]; exact beta.le_one

variable (U : Window)

/-- Cutoffs of the domain. -/
theorem exists_chi (m : ℕ) : ∃ χ : Test U, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ EqOn χ 1 (exhaustK U m) :=
  exists_cutoff_testOn (exhaustK U m).isCompact (exhaustK_subset U m)

def chi (m : ℕ) : Test U := Classical.choose (exists_chi U m)

theorem chi_spec (m : ℕ) : (∀ x, 0 ≤ chi U m x ∧ chi U m x ≤ 1) ∧ EqOn (chi U m) 1 (exhaustK U m) :=
  Classical.choose_spec (exists_chi U m)

/-- The cutoff at a point of the grid. -/
def theta (g : ℂ) (ρ : ℝ) (m : ℕ) : Test U := mulTest (chi U m) (contDiff_cutAt g ρ)

theorem theta_apply (g : ℂ) (ρ : ℝ) (m : ℕ) (w : ℂ) : theta U g ρ m w = chi U m w * cutAt g ρ w := rfl

theorem abs_theta (g : ℂ) (ρ : ℝ) (m : ℕ) (w : ℂ) : |theta U g ρ m w| ≤ 1 := by
  rw [theta_apply, abs_mul, abs_of_nonneg ((chi_spec U m).1 w).1]
  exact mul_le_one₀ ((chi_spec U m).1 w).2 (abs_nonneg _) (abs_cutAt _ _ _)

/-! ### The grid -/

def rho (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem rho_pos (n : ℕ) : 0 < rho n := by unfold rho; positivity

theorem rho_le (n : ℕ) : rho n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

def size (R n : ℕ) : ℕ := (R + 1) * 2 ^ n

def pointOf (R n : ℕ) (i : ℕ × ℕ) : ℂ := ⟨rho n * ((i.1 : ℝ) - size R n), rho n * ((i.2 : ℝ) - size R n)⟩

def grid (R n : ℕ) : Finset (ℕ × ℕ) := Finset.range (2 * size R n) ×ˢ Finset.range (2 * size R n)

theorem rho_size (R n : ℕ) : rho n * size R n = R + 1 := by
  unfold rho size; push_cast
  rw [mul_left_comm, ← mul_pow]; norm_num

theorem exists_index {R n : ℕ} {x : ℝ} (hx : |x| ≤ R) :
    ∃ i ∈ Finset.range (2 * size R n), |x - rho n * ((i : ℝ) - size R n)| ≤ rho n := by
  have hρ := rho_pos n
  have hN := rho_size R n
  set N := size R n
  have hy0 : 0 ≤ x / rho n + N := by
    have h1 : -(N : ℝ) ≤ x / rho n := by
      rw [le_div_iff₀ hρ]; linarith [neg_le_of_abs_le hx]
    linarith
  refine ⟨⌊x / rho n + N⌋₊, ?_, ?_⟩
  · rw [Finset.mem_range, Nat.floor_lt hy0]
    have h2 : x / rho n < N := by rw [div_lt_iff₀ hρ]; linarith [le_of_abs_le hx]
    push_cast; linarith
  · have h1 := Nat.floor_le hy0
    have h2 := Nat.lt_floor_add_one (x / rho n + N)
    set k : ℝ := (⌊x / rho n + N⌋₊ : ℝ)
    have e : x - rho n * (k - N) = rho n * (x / rho n + N - k) := by field_simp; ring
    rw [e, abs_mul, abs_of_pos hρ]
    refine mul_le_of_le_one_right hρ.le ?_
    rw [abs_le]; constructor <;> linarith

theorem exists_grid {R n : ℕ} {z : ℂ} (hz : ‖z‖ ≤ R) : ∃ i ∈ grid R n, dist z (pointOf R n i) ≤ 2 * rho n := by
  obtain ⟨a, ha, h1⟩ := exists_index (n := n) ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨b, hb, h2⟩ := exists_index (n := n) ((Complex.abs_im_le_norm z).trans hz)
  refine ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, ?_⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  exact (add_le_add h1 h2).trans (by linarith)

theorem norm_pointOf {R n : ℕ} {i : ℕ × ℕ} (hi : i ∈ grid R n) : ‖pointOf R n i‖ ≤ 2 * (R + 1) := by
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hi
  have key : ∀ a : ℕ, a ∈ Finset.range (2 * size R n) → |rho n * ((a : ℝ) - size R n)| ≤ R + 1 := fun a ha => by
    rw [abs_mul, abs_of_pos (rho_pos n), ← rho_size R n]
    refine mul_le_mul_of_nonneg_left ?_ (rho_pos n).le
    have h : (a : ℝ) < 2 * size R n := by exact_mod_cast Finset.mem_range.1 ha
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  exact (add_le_add (key _ h1) (key _ h2)).trans (by linarith)

/-! ### The random constant -/

/-- The lower limit of the averages over the cutoffs of the domain. -/
def lim (p : ℝ) (g : ℂ) (ρ : ℝ) (T : Fld U) : ℝ≥0∞ := liminf (fun m => avg ρ p (theta U g ρ m) T) atTop

theorem measurable_lim (p : ℝ) (g : ℂ) (ρ : ℝ) : Measurable (lim U p g ρ) :=
  Measurable.liminf fun m => measurable_avg ρ p (theta U g ρ m)

/-- The weight of the scale `n`. -/
def wt (p e : ℝ) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (rho n ^ (-e)) ^ p

def total (p e : ℝ) (R : ℕ) (T : Fld U) : ℝ≥0∞ :=
  ∑' n, ∑ i ∈ grid R n, wt p e n * lim U p (pointOf R n i) (rho n) T

theorem lim_le_total {p e : ℝ} {R n : ℕ} {i : ℕ × ℕ} (hi : i ∈ grid R n) (T : Fld U) :
    wt p e n * lim U p (pointOf R n i) (rho n) T ≤ total U p e R T :=
  (Finset.single_le_sum (f := fun i => wt p e n * lim U p (pointOf R n i) (rho n) T) (fun _ _ => zero_le) hi).trans
    (ENNReal.le_tsum (f := fun n => ∑ i ∈ grid R n, wt p e n * lim U p (pointOf R n i) (rho n) T) n)

/-- **The estimate from the random constant.** -/
theorem bound_of_total {p e : ℝ} (hp : 1 < p) (he : e ≤ 2) {R : ℕ} {T : Fld U} (hT : total U p e R T ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : PlaneTest, NormalizedTest φ → ∀ z : ℂ, ‖z‖ ≤ R → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      closedBall z δ ⊆ points U → |T (scaledTest U φ z δ)| ≤ C * δ ^ e := by
  obtain ⟨C, hC, hdet⟩ := scaled_le hp
  have hp0 : 0 < p := one_pos.trans hp
  set D : ℝ := ((C * total U p e R T) ^ (1 / p)).toReal with hD
  have hCT : (C * total U p e R T) ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top hC hT)
  refine ⟨4 * D + 1, by positivity, fun φ hφ z hz δ hδ hδ1 hB => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hδ hδ1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hn1' : rho n ≤ 2 * δ := by
    have : (1 / 2 : ℝ) ^ (n + 1) = rho n / 2 := by unfold rho; rw [pow_succ]; ring
    linarith
  have hn2' : δ ≤ rho n := hn2
  have hρ := rho_pos n
  obtain ⟨i, hi, hzi⟩ := exists_grid (n := n) hz
  set g := pointOf R n i
  obtain ⟨m₀, hm₀⟩ := exists_exhaustK_superset U (isCompact_closedBall z δ) hB
  set x := ENNReal.ofReal |T (scaledTest U φ z δ)|
  have h1 : ∀ m ≥ m₀, x ^ p ≤ C * avg (rho n) p (theta U g (rho n) m) T := fun m hm =>
    hdet T _ φ hφ z δ (rho n) hδ hn2' hn1' hB fun w hw => by
      rw [theta_apply, show chi U m w = 1 from (chi_spec U m).2 (exhaustK_mono U hm (hm₀ hw)), one_mul]
      refine cutAt_one hρ ((dist_triangle _ z _).trans ?_)
      linarith [mem_closedBall.1 hw]
  have h2 : x ^ p / C ≤ lim U p g (rho n) T :=
    le_liminf_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨m₀, fun m hm => ENNReal.div_le_of_le_mul' (h1 m hm)⟩)
  have h3 : x ^ p ≤ C * lim U p g (rho n) T := by
    by_cases hC0 : C = 0
    · have := h1 m₀ le_rfl
      rw [hC0, zero_mul] at this ⊢
      exact this
    · rw [mul_comm]; exact (ENNReal.div_le_iff hC0 hC).1 h2
  have h4 : (x * ENNReal.ofReal (rho n ^ (-e))) ^ p ≤ C * total U p e R T := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    calc x ^ p * ENNReal.ofReal (rho n ^ (-e)) ^ p ≤ C * lim U p g (rho n) T * ENNReal.ofReal (rho n ^ (-e)) ^ p :=
          mul_le_mul_left h3 _
      _ = C * (wt p e n * lim U p g (rho n) T) := by unfold wt; ring
      _ ≤ _ := mul_le_mul_right (lim_le_total U hi T) _
  have h5 := ENNReal.rpow_le_rpow h4 (by positivity : 0 ≤ 1 / p)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ← ENNReal.ofReal_mul (abs_nonneg _)] at h5
  have h6 : |T (scaledTest U φ z δ)| * rho n ^ (-e) ≤ D :=
    (ENNReal.ofReal_le_iff_le_toReal hCT).1 h5
  have h7 : |T (scaledTest U φ z δ)| ≤ D * rho n ^ e := by
    rw [Real.rpow_neg hρ.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hρ e)] at h6
    exact h6
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hδe := Real.rpow_pos_of_pos hδ e
  have h8 : rho n ^ e ≤ 4 * δ ^ e := by
    rcases le_total 0 e with h | h
    · refine (Real.rpow_le_rpow hρ.le hn1' h).trans ?_
      rw [Real.mul_rpow zero_le_two hδ.le]
      refine mul_le_mul_of_nonneg_right ?_ hδe.le
      calc (2 : ℝ) ^ e ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two he
        _ = 4 := by norm_num
    · exact (Real.rpow_le_rpow_of_nonpos hδ hn2' h).trans (by linarith)
  calc _ ≤ D * (4 * δ ^ e) := h7.trans (mul_le_mul_of_nonneg_left h8 hD0)
    _ ≤ (4 * D + 1) * δ ^ e := by nlinarith

end CriticalFK.P202
