import CriticalFK.S15DefsFields
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! P348: grid codes at the levels k0 j, the cells on which they are constant, and their number. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P348
open S15

/-- The radii. -/
def rr (M : ℕ) (j : ℕ) : ℝ := ((M : ℝ) ^ j)⁻¹

theorem rr_pos {M : ℕ} (hM : 2 ≤ M) (j : ℕ) : 0 < rr M j := by
  have : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  unfold rr; positivity

theorem rr_zero (M : ℕ) : rr M 0 = 1 := by simp [rr]
theorem rr_succ (M j : ℕ) : rr M (j + 1) = rr M j * (1 / M) := by unfold rr; rw [pow_succ, mul_inv]; ring

theorem rr_anti {M : ℕ} (hM : 2 ≤ M) {i j : ℕ} (h : i ≤ j) : rr M j ≤ rr M i := by
  have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ this h)

/-- The index of the code whose square contains t. -/
def ci (μ : ℝ) (M : ℕ) (t : ℝ) (j : ℕ) : ℤ := ⌊t / (μ * rr M j) + 1 / 2⌋
/-- The index of the half-open cell of half the side. -/
def fi (μ : ℝ) (M : ℕ) (t : ℝ) (k : ℕ) : ℤ := ⌊2 * t / (μ * rr M k)⌋

variable {μ : ℝ} (hμ : 0 < μ) {M : ℕ} (hM : 2 ≤ M)
include hμ hM

theorem ci_near (t : ℝ) (j : ℕ) : |t - μ * rr M j * ci μ M t j| ≤ μ * rr M j / 2 := by
  have h0 := mul_pos hμ (rr_pos hM j)
  have h1 := Int.floor_le (t / (μ * rr M j) + 1 / 2)
  have h2 := Int.lt_floor_add_one (t / (μ * rr M j) + 1 / 2)
  have e : t = μ * rr M j * (t / (μ * rr M j)) := (mul_div_cancel₀ t h0.ne').symm
  unfold ci
  set x := t / (μ * rr M j)
  set n : ℝ := ((⌊x + 1 / 2⌋ : ℤ) : ℝ)
  rw [e, ← mul_sub, abs_mul, abs_of_pos h0]
  have : |x - n| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith

theorem ci_fi (t : ℝ) {j k : ℕ} (h : j ≤ k) : ci μ M t j = (fi μ M t k / ((M ^ (k - j) : ℕ) : ℤ) + 1) / ((2 : ℕ) : ℤ) := by
  have h0 := rr_pos hM j; have h1 := rr_pos hM k
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  unfold ci fi
  rw [← Int.floor_div_natCast, ← Int.floor_add_one, ← Int.floor_div_natCast]
  congr 1
  have e : rr M j = rr M k * (M : ℝ) ^ (k - j) := by
    unfold rr
    have : (M : ℝ) ^ k = M ^ j * M ^ (k - j) := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  rw [e]; push_cast; field_simp

theorem ci_congr {t t' : ℝ} {k : ℕ} (h : fi μ M t k = fi μ M t' k) {j : ℕ} (hj : j ≤ k) : ci μ M t j = ci μ M t' j := by
  rw [ci_fi hμ hM t hj, ci_fi hμ hM t' hj, h]

/-- The corner of the cell. -/
def corner (μ : ℝ) (M k : ℕ) (n : ℤ) : ℝ := n * (μ * rr M k) / 2

theorem fi_corner (k : ℕ) (n : ℤ) : fi μ M (corner μ M k n) k = n := by
  have h0 := mul_pos hμ (rr_pos hM k)
  unfold fi corner
  rw [show 2 * (n * (μ * rr M k) / 2) / (μ * rr M k) = (n : ℝ) by rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel_right₀ _ h0.ne'], Int.floor_intCast]

theorem corner_near (t : ℝ) (k : ℕ) : |t - corner μ M k (fi μ M t k)| ≤ μ * rr M k := by
  have h0 := mul_pos hμ (rr_pos hM k)
  have h1 := Int.floor_le (2 * t / (μ * rr M k))
  have h2 := Int.lt_floor_add_one (2 * t / (μ * rr M k))
  rw [le_div_iff₀ h0] at h1; rw [div_lt_iff₀ h0] at h2
  unfold corner fi
  rw [abs_le]; constructor <;> nlinarith

/-- The number of cells, per direction. -/
theorem abs_fi_le {t R : ℝ} (ht : |t| ≤ R) (k : ℕ) : |fi μ M t k| ≤ ⌈2 * R / μ * (M : ℝ) ^ k⌉₊ + 1 := by
  have h0 := mul_pos hμ (rr_pos hM k)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have e : 2 * t / (μ * rr M k) = 2 * t / μ * (M : ℝ) ^ k := by unfold rr; field_simp
  have h1 := Int.floor_le (2 * t / (μ * rr M k))
  have h2 := Int.lt_floor_add_one (2 * t / (μ * rr M k))
  have h3 := Nat.le_ceil (2 * R / μ * (M : ℝ) ^ k)
  rw [abs_le] at ht
  have hp : (0 : ℝ) < M ^ k := by positivity
  have h4 : 2 * t / μ * (M : ℝ) ^ k ≤ 2 * R / μ * (M : ℝ) ^ k := by gcongr; exact ht.2
  have h5 : -(2 * R / μ * (M : ℝ) ^ k) ≤ 2 * t / μ * (M : ℝ) ^ k := by
    rw [← neg_mul, ← neg_div]; gcongr; linarith [ht.1]
  rw [e] at h1 h2
  unfold fi
  rw [e, abs_le]
  constructor
  · have : (-((⌈2 * R / μ * (M : ℝ) ^ k⌉₊ : ℤ) + 1) : ℝ) ≤ (⌊2 * t / μ * (M : ℝ) ^ k⌋ : ℤ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((⌊2 * t / μ * (M : ℝ) ^ k⌋ : ℤ) : ℝ) ≤ (⌈2 * R / μ * (M : ℝ) ^ k⌉₊ : ℤ) + 1 := by push_cast; linarith
    exact_mod_cast this

theorem abs_ci_le {t R : ℝ} (ht : |t| ≤ R) (j : ℕ) : |ci μ M t j| ≤ ⌈2 * R / μ * (M : ℝ) ^ j⌉₊ + 1 := by
  have h := abs_fi_le hμ hM ht j
  have e := ci_fi hμ hM t (le_refl j)
  rw [Nat.sub_self, pow_zero, Nat.cast_one, Int.ediv_one] at e
  rw [abs_le] at h ⊢
  rw [e]; push_cast; omega

/-- The square of indices. -/
def box (R μ : ℝ) (M k : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-((⌈2 * R / μ * (M : ℝ) ^ k⌉₊ : ℤ) + 1)) (⌈2 * R / μ * (M : ℝ) ^ k⌉₊ + 1) ×ˢ
    Finset.Icc (-((⌈2 * R / μ * (M : ℝ) ^ k⌉₊ : ℤ) + 1)) (⌈2 * R / μ * (M : ℝ) ^ k⌉₊ + 1)

theorem fi_box {x : ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) (k : ℕ) : (fi μ M x.re k, fi μ M x.im k) ∈ box R μ M k := by
  have h1 := abs_le.1 (abs_fi_le hμ hM ((Complex.abs_re_le_norm x).trans hx) k)
  have h2 := abs_le.1 (abs_fi_le hμ hM ((Complex.abs_im_le_norm x).trans hx) k)
  unfold box
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨h1, h2⟩

theorem ci_box {x : ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) (k : ℕ) : (ci μ M x.re k, ci μ M x.im k) ∈ box R μ M k := by
  have h1 := abs_le.1 (abs_ci_le hμ hM ((Complex.abs_re_le_norm x).trans hx) k)
  have h2 := abs_le.1 (abs_ci_le hμ hM ((Complex.abs_im_le_norm x).trans hx) k)
  unfold box
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨h1, h2⟩

theorem card_box {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : ((box R μ M k).card : ℝ) ≤ (4 * R / μ + 5) ^ 2 * ((M : ℝ) ^ k) ^ 2 := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hp : (1 : ℝ) ≤ (M : ℝ) ^ k := one_le_pow₀ hM1
  have h0 : 0 ≤ 2 * R / μ * (M : ℝ) ^ k := by positivity
  have h3 := (Nat.ceil_lt_add_one h0).le
  unfold box
  rw [Finset.card_product, Int.card_Icc]
  set n := ⌈2 * R / μ * (M : ℝ) ^ k⌉₊
  have e : ((n : ℤ) + 1 + 1 - -((n : ℤ) + 1)).toNat = 2 * n + 3 := by omega
  rw [e]
  have h4 : ((2 * n + 3 : ℕ) : ℝ) ≤ (4 * R / μ + 5) * (M : ℝ) ^ k := by
    push_cast
    have : (4 * R / μ + 5) * (M : ℝ) ^ k = 2 * (2 * R / μ * (M : ℝ) ^ k) + 5 * (M : ℝ) ^ k := by ring
    rw [this]; linarith
  rw [Nat.cast_mul, ← mul_pow, sq]
  exact mul_le_mul h4 h4 (by positivity) (by positivity)

/-- Few points of a lattice lie in an interval. -/
def ints (c ρ : ℝ) : Finset ℤ := Finset.Icc ⌈c - ρ⌉ ⌊c + ρ⌋

omit hμ hM in
theorem mem_ints {c ρ : ℝ} {n : ℤ} : n ∈ ints c ρ ↔ |(n : ℝ) - c| ≤ ρ := by
  unfold ints
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

omit hμ hM in
theorem card_ints (c ρ : ℝ) : (ints c ρ).card ≤ ⌊2 * ρ⌋₊ + 1 := by
  unfold ints
  rw [Int.card_Icc, Int.toNat_le]
  have h1 := Int.le_ceil (c - ρ); have h2 := Int.floor_le (c + ρ)
  have h3 := Nat.lt_floor_add_one (2 * ρ)
  have : ((⌊c + ρ⌋ - ⌈c - ρ⌉ : ℤ) : ℝ) < ((⌊2 * ρ⌋₊ : ℤ) + 1 : ℤ) := by push_cast; linarith
  have := Int.cast_lt.1 this
  push_cast; omega

/-- The indices of the lattice points of generation j within B r of the point z. -/
def near (B μ : ℝ) (M : ℕ) (z : ℂ) (j : ℕ) : Finset (ℤ × ℤ) :=
  ints (z.re / (μ * rr M j)) (B / μ) ×ˢ ints (z.im / (μ * rr M j)) (B / μ)

omit hμ hM in
theorem card_near {B : ℝ} (z : ℂ) (j : ℕ) : (near B μ M z j).card ≤ (⌊2 * (B / μ)⌋₊ + 1) ^ 2 := by
  unfold near
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul (card_ints _ _) (card_ints _ _)

/-- The lattice point. -/
def lat (μ : ℝ) (M j : ℕ) (n : ℤ × ℤ) : ℂ := μ * rr M j * ((n.1 : ℂ) + (n.2 : ℂ) * Complex.I)

omit hμ hM in
theorem lat_re (j : ℕ) (n : ℤ × ℤ) : (lat μ M j n).re = μ * rr M j * n.1 := by simp [lat, ← Complex.ofReal_mul]
omit hμ hM in
theorem lat_im (j : ℕ) (n : ℤ × ℤ) : (lat μ M j n).im = μ * rr M j * n.2 := by simp [lat, ← Complex.ofReal_mul]

theorem mem_near {B : ℝ} {z : ℂ} {j : ℕ} {n : ℤ × ℤ} (h : ‖lat μ M j n - z‖ ≤ B * rr M j) : n ∈ near B μ M z j := by
  have hr := rr_pos hM j
  have key : ∀ (a : ℤ) (t : ℝ), |μ * rr M j * a - t| ≤ B * rr M j → |(a : ℝ) - t / (μ * rr M j)| ≤ B / μ := fun a t h => by
    have h0 := mul_pos hμ hr
    have e : (a : ℝ) - t / (μ * rr M j) = (μ * rr M j * a - t) / (μ * rr M j) := by field_simp
    rw [e, abs_div, abs_of_pos h0, div_le_div_iff₀ h0 hμ]
    calc _ ≤ B * rr M j * μ := mul_le_mul_of_nonneg_right h hμ.le
      _ = _ := by ring
  unfold near
  rw [Finset.mem_product, mem_ints, mem_ints]
  refine ⟨key _ _ ?_, key _ _ ?_⟩
  · have := (Complex.abs_re_le_norm _).trans h
    rwa [Complex.sub_re, lat_re] at this
  · have := (Complex.abs_im_le_norm _).trans h
    rwa [Complex.sub_im, lat_im] at this

/-- The lattice point of the code whose square contains z. -/
def cpt (μ : ℝ) (M : ℕ) (z : ℂ) (j : ℕ) : ℂ := lat μ M j (ci μ M z.re j, ci μ M z.im j)

theorem cpt_near (z : ℂ) (j : ℕ) : ‖cpt μ M z j - z‖ ≤ μ * rr M j := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := ci_near hμ hM z.re j; have h2 := ci_near hμ hM z.im j
  rw [Complex.sub_re, Complex.sub_im, cpt, lat_re, lat_im, abs_sub_comm, abs_sub_comm _ z.im]
  simp only
  linarith

/-- The representative of the cell of x. -/
def rep (μ : ℝ) (M k : ℕ) (n : ℤ × ℤ) : ℂ := ⟨corner μ M k n.1, corner μ M k n.2⟩

theorem cpt_rep (x : ℂ) {j k : ℕ} (hj : j ≤ k) :
    (ci μ M (rep μ M k (fi μ M x.re k, fi μ M x.im k)).re j, ci μ M (rep μ M k (fi μ M x.re k, fi μ M x.im k)).im j) =
      (ci μ M x.re j, ci μ M x.im j) := by
  refine Prod.ext ?_ ?_
  · exact ci_congr hμ hM (fi_corner hμ hM k _) hj
  · exact ci_congr hμ hM (fi_corner hμ hM k _) hj

theorem rep_near (x : ℂ) (k : ℕ) : ‖rep μ M k (fi μ M x.re k, fi μ M x.im k) - x‖ ≤ 2 * μ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := corner_near hμ hM x.re k; have h2 := corner_near hμ hM x.im k
  have h3 : rr M k ≤ 1 := by rw [← rr_zero M]; exact rr_anti hM (Nat.zero_le k)
  rw [Complex.sub_re, Complex.sub_im, abs_sub_comm, abs_sub_comm _ x.im]
  simp only [rep]
  nlinarith

/-! ### The codes -/

omit hμ hM in
/-- The code of generation j with given indices and label. -/
def cd (k0 j : ℕ) (n : ℤ × ℤ) (i : ℤ) : GridCode := (k0 * j, n.1, n.2, i)

omit hμ hM in
theorem cd_shell (g : ShellGeometry) (k0 j : ℕ) (n : ℤ × ℤ) (i : ℤ) :
    gridShell g (cd k0 j n i) = ⟨lat g.gridMesh (g.base ^ k0) j n, rr (g.base ^ k0) j, i, k0 * j⟩ := by
  have e : (g.base : ℝ) ^ (-((k0 * j : ℕ) : ℤ)) = rr (g.base ^ k0) j := by
    unfold rr; rw [zpow_neg, zpow_natCast, pow_mul]; push_cast; rfl
  unfold gridShell cd lat
  simp only
  rw [e]

omit hμ hM in
theorem cd_inj {k0 : ℕ} (hk : 0 < k0) {j j' : ℕ} {n n' : ℤ × ℤ} {i i' : ℤ} (h : cd k0 j n i = cd k0 j' n' i') :
    j = j' ∧ n = n' ∧ i = i' := by
  unfold cd at h
  simp only [Prod.mk.injEq] at h
  exact ⟨Nat.eq_of_mul_eq_mul_left hk h.1, Prod.ext h.2.1 h.2.2.1, h.2.2.2⟩

end CriticalFK.P348
