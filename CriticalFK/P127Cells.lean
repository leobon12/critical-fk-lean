import CriticalFK.S06DefsCertificates

/-! P127, deterministic part 2: the Whitney cells below the upper arc of the unit circle, read by the
coordinate `Re`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P127

/-- Height of the unit circle above `x`. -/
def top (x : ℝ) : ℝ := √(1 - x ^ 2)
def rat (κ : ℝ) : ℝ := 1 - κ / 32
/-- Depth, horizontal mesh, radius and center of the cells. -/
def dep (κ : ℝ) (n : ℕ) : ℝ := κ * rat κ ^ n
def msh (κ : ℝ) (n : ℕ) : ℝ := κ ^ 2 * dep κ n / 64
def rad (κ : ℝ) (n : ℕ) : ℝ := κ * dep κ n / 8
def xc (κ : ℝ) (c : ℕ × ℤ) : ℝ := c.2 * msh κ c.1
def ctr (κ : ℝ) (c : ℕ × ℤ) : ℂ := ⟨xc κ c, top (xc κ c) - dep κ c.1⟩

variable {κ : ℝ}

theorem rat_mem (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) : 0 < rat κ ∧ rat κ < 1 := by
  unfold rat; constructor <;> linarith
theorem dep_pos (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) (n : ℕ) : 0 < dep κ n :=
  mul_pos h0 (pow_pos (rat_mem h0 h1).1 n)
theorem dep_le (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) (n : ℕ) : dep κ n ≤ κ :=
  mul_le_of_le_one_right h0.le (pow_le_one₀ (rat_mem h0 h1).1.le (rat_mem h0 h1).2.le)
theorem rad_pos (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) (n : ℕ) : 0 < rad κ n := by
  have := dep_pos h0 h1 n; unfold rad; positivity
theorem msh_pos (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) (n : ℕ) : 0 < msh κ n := by
  have := dep_pos h0 h1 n; unfold msh; positivity
theorem msh_le_rad (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) (n : ℕ) : msh κ n ≤ rad κ n := by
  have := dep_pos h0 h1 n
  unfold msh rad
  nlinarith [mul_pos h0 this]
theorem rad_le (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) (n : ℕ) : rad κ n ≤ κ / 32 := by
  have := dep_le h0 h1 n
  unfold rad
  nlinarith

theorem top_ge (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) {x : ℝ} (hx : |x| ≤ 1 - κ) : κ ≤ top x := by
  refine Real.le_sqrt_of_sq_le ?_
  have : x ^ 2 ≤ (1 - κ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  nlinarith

theorem top_sq {x : ℝ} (hx : |x| ≤ 1) : top x ^ 2 = 1 - x ^ 2 := by
  refine Real.sq_sqrt ?_
  have : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
  linarith

/-- The balls of three times the radius stay in the disk, with a gap comparable to the depth. -/
theorem norm_near (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) {c : ℕ × ℤ} (hc : |xc κ c| ≤ 1 - κ) {z : ℂ}
    (hz : dist z (ctr κ c) ≤ 3 * rad κ c.1) : ‖z‖ ≤ 1 - rad κ c.1 := by
  have hd := dep_pos h0 h1 c.1
  have hd' := dep_le h0 h1 c.1
  have ht := top_ge h0 h1 hc
  have hs := top_sq (x := xc κ c) (by linarith)
  have h2 : ‖ctr κ c‖ ≤ 1 - κ * dep κ c.1 / 2 := by
    have h3 : 0 ≤ 1 - κ * dep κ c.1 / 2 := by nlinarith
    refine abs_le_of_sq_le_sq' ?_ h3 |>.2
    have e : ‖ctr κ c‖ ^ 2 = xc κ c ^ 2 + (top (xc κ c) - dep κ c.1) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [ctr]; ring
    rw [e]
    nlinarith [mul_nonneg hd.le (sub_nonneg.2 ht), mul_nonneg hd.le (sub_nonneg.2 hd'), sq_nonneg (κ * dep κ c.1)]
  have h3 : ‖z‖ ≤ ‖ctr κ c‖ + dist z (ctr κ c) := by
    rw [dist_eq_norm]
    calc ‖z‖ = ‖ctr κ c + (z - ctr κ c)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  unfold rad at *
  linarith

/-- Every point below the arc at depth `d ≤ κ q^N` lies in a small ball of some cell of level at least `N`,
and its abscissa in the shadow of the cell. -/
theorem exists_cell (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) {z : ℂ} (hx : |z.re| ≤ 1 - 2 * κ) (N : ℕ)
    (hd0 : 0 < top z.re - z.im) (hd1 : top z.re - z.im ≤ dep κ N) :
    ∃ c : ℕ × ℤ, N ≤ c.1 ∧ |xc κ c| ≤ 1 - κ ∧ |z.re - xc κ c| ≤ msh κ c.1 ∧
      dist z (ctr κ c) ≤ rad κ c.1 := by
  obtain ⟨q0, q1⟩ := rat_mem h0 h1
  set d := top z.re - z.im with hd
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := d / κ) (y := rat κ) (div_pos hd0 h0)
    ((div_le_one h0).2 (hd1.trans (dep_le h0 h1 N))) q0 q1
  have a1 : dep κ (n + 1) < d := by
    have := (lt_div_iff₀ h0).1 hn1; unfold dep; linarith
  have a2 : d ≤ dep κ n := by
    have := (div_le_iff₀ h0).1 hn2; unfold dep; linarith
  have hN : N ≤ n := by
    by_contra h
    have : dep κ N ≤ dep κ (n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one q0.le q1.le (by omega)) h0.le
    linarith
  have hm := msh_pos h0 h1 n
  have hdn := dep_pos h0 h1 n
  have hdn' := dep_le h0 h1 n
  have e : |z.re - xc κ (n, round (z.re / msh κ n))| ≤ msh κ n / 2 := by
    have h := abs_sub_round (z.re / msh κ n)
    have e1 : z.re - xc κ (n, round (z.re / msh κ n)) =
        (z.re / msh κ n - round (z.re / msh κ n)) * msh κ n := by
      unfold xc; field_simp
    rw [e1, abs_mul, abs_of_pos hm]
    nlinarith
  set c : ℕ × ℤ := (n, round (z.re / msh κ n)) with hc
  have hmk : msh κ n ≤ κ := by unfold msh; nlinarith [mul_pos h0 h0]
  have hxc : |xc κ c| ≤ 1 - κ := by
    have := abs_sub_abs_le_abs_sub (xc κ c) z.re
    rw [abs_sub_comm] at this
    linarith
  refine ⟨c, hN, hxc, by linarith, ?_⟩
  have t1 := top_ge h0 h1 hxc
  have t2 := top_ge h0 h1 (x := z.re) (by linarith)
  have s1 := top_sq (x := xc κ c) (by linarith)
  have s2 := top_sq (x := z.re) (by linarith)
  have hT : |top z.re - top (xc κ c)| * κ ≤ |z.re - xc κ c| := by
    have h3 : |top z.re - top (xc κ c)| * (top z.re + top (xc κ c)) = |z.re - xc κ c| * |z.re + xc κ c| := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ top z.re + top (xc κ c)), ← abs_mul, ← abs_mul,
        ← abs_neg ((z.re - xc κ c) * _)]
      congr 1; linear_combination s2 - s1
    have h4 : |z.re + xc κ c| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    nlinarith [abs_nonneg (top z.re - top (xc κ c)), abs_nonneg (z.re - xc κ c)]
  have hdd : |d - dep κ n| ≤ κ / 32 * dep κ n := by
    have : dep κ (n + 1) = dep κ n - κ / 32 * dep κ n := by unfold dep rat; ring
    rw [abs_le]; constructor <;> linarith [mul_pos h0 hdn]
  have hi : |z.im - (top (xc κ c) - dep κ n)| ≤ |top z.re - top (xc κ c)| + |d - dep κ n| := by
    have : z.im - (top (xc κ c) - dep κ n) = (top z.re - top (xc κ c)) - (d - dep κ n) := by rw [hd]; ring
    rw [this]; exact abs_sub _ _
  have hT' : |top z.re - top (xc κ c)| ≤ κ * dep κ n / 128 := by
    have : |top z.re - top (xc κ c)| * κ ≤ (κ * dep κ n / 128) * κ := by
      refine hT.trans (e.trans (le_of_eq ?_)); unfold msh; ring
    exact le_of_mul_le_mul_right this h0
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, ctr]
  have hm2 : msh κ n ≤ κ * dep κ n / 256 := by unfold msh; nlinarith [mul_pos h0 hdn]
  show |z.re - xc κ c| + |z.im - (top (xc κ c) - dep κ n)| ≤ κ * dep κ n / 8
  nlinarith [mul_pos h0 hdn]

end CriticalFK.P127
