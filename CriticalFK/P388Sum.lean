import CriticalFK.P388Map

/-! The one-edge inequality for weighted sums over the rooted classes. -/
noncomputable section
open scoped Classical
open Function (minimalPeriod)
namespace CriticalFK.P388
open ST1 P72

/-- Degree of the root vertex of a rooted class. -/
def rdeg {n : ℕ+} (M : ST1.F n) : ℕ := minimalPeriod (representative M).1.val (root n)

def cw {n : ℕ+} (M : ST1.F n) : ℝ := (FiniteModel.classWeight M : ℝ)

/-- Exponential moment of the root degree, not normalized. -/
def expSum (n : ℕ+) : ℝ := ∑ M : ST1.F n, cw M * (65 / 64) ^ rdeg M

theorem cw_nonneg {n : ℕ+} (M : ST1.F n) : 0 ≤ cw M := Nat.cast_nonneg _

section
variable {n : ℕ+}

theorem rep_mk (x : Decorated n) : Isom (representative (Quotient.mk (mapSetoid n) x)) x :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (mapSetoid n) x))

theorem isom_ell {x y : Decorated n} (h : Isom x y) : ell x.1.val x.2 = ell y.1.val y.2 := by
  obtain ⟨p, rfl⟩ := (isom_iff_act x y).1 h
  exact (ell_act p x).symm

theorem isom_period {x y : Decorated n} (h : Isom x y) :
    minimalPeriod x.1.val (root n) = minimalPeriod y.1.val (root n) := by
  obtain ⟨p, hr, -, hv, -⟩ := h
  rw [conj_period p.injective hv, hr]

/-- The places of the cut in the cycle of the root. -/
abbrev Cuts (n : ℕ+) := Σ M : ST1.F n, Fin (rdeg M - 1)

theorem cut_lt (z : Cuts n) : z.2.val + 1 < minimalPeriod (representative z.1).1.val (root n) := by
  have h : z.2.val < rdeg z.1 - 1 := z.2.isLt
  unfold rdeg at h; omega

def splitClass (z : Cuts n) : ST1.F (up n) :=
  Quotient.mk (mapSetoid _) (splitMap (representative z.1) (cut_lt z))

theorem splitClass_injective : Function.Injective (splitClass (n := n)) := by
  rintro ⟨M, i⟩ ⟨N, l⟩ h
  obtain ⟨h1, h2⟩ := split_isom _ _ (Quotient.exact h)
  have hMN : M = N := by
    rw [← Quotient.out_eq M, ← Quotient.out_eq N]; exact Quotient.sound h2
  subst hMN
  exact congrArg (Sigma.mk M) (Fin.ext h1)

theorem splitClass_weight (z : Cuts n) : cw (splitClass z) = cw z.1 := by
  unfold cw FiniteModel.classWeight weight splitClass
  rw [isom_ell (rep_mk _), split_ell]

theorem splitClass_degree (z : Cuts n) : rdeg (splitClass z) = z.2.val + 2 := by
  unfold rdeg splitClass
  rw [isom_period (rep_mk _)]; exact split_period _ (cut_lt z)

theorem split_sum (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d) :
    ∑ M : ST1.F n, cw M * ∑ i ∈ Finset.range (rdeg M - 1), g (i + 2) ≤
      ∑ N : ST1.F (up n), cw N * g (rdeg N) := by
  have h1 : ∑ M : ST1.F n, cw M * ∑ i ∈ Finset.range (rdeg M - 1), g (i + 2) =
      ∑ z : Cuts n, cw (splitClass z) * g (rdeg (splitClass z)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Finset.sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [splitClass_weight, splitClass_degree]
  rw [h1, ← Finset.sum_image (s := Finset.univ) (g := splitClass (n := n))
    (f := fun N => cw N * g (rdeg N)) (splitClass_injective.injOn)]
  exact Finset.sum_le_univ_sum_of_nonneg fun N => mul_nonneg (cw_nonneg N) (hg _)

/-- One step of the recursion for the exponential moments. -/
theorem expSum_step : expSum n ≤ 65 / 64 * ∑ M : ST1.F n, cw M + 1 / 65 * expSum (up n) := by
  have h1 := split_sum (n := n) (fun d => (65 / 64 : ℝ) ^ d) (fun d => by positivity)
  have h2 : ∀ M : ST1.F n, ∑ i ∈ Finset.range (rdeg M - 1), (65 / 64 : ℝ) ^ (i + 2) =
      65 * (65 / 64) ^ rdeg M - 65 * (65 / 64) := by
    intro M
    have hd : 0 < rdeg M := period_pos _ _
    obtain ⟨d, hd⟩ : ∃ d, rdeg M = d + 1 := ⟨rdeg M - 1, by omega⟩
    rw [hd, Nat.add_sub_cancel]
    have h3 := geom_sum_mul (65 / 64 : ℝ) d
    have h4 : ∑ i ∈ Finset.range d, (65 / 64 : ℝ) ^ (i + 2) =
        (∑ i ∈ Finset.range d, (65 / 64 : ℝ) ^ i) * (65 / 64) ^ 2 := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => pow_add _ _ _
    rw [h4, pow_succ (65 / 64 : ℝ) d]; linarith
  simp only [h2, mul_sub, Finset.sum_sub_distrib] at h1
  have h5 : ∑ M : ST1.F n, cw M * (65 * (65 / 64) ^ rdeg M) = 65 * expSum n := by
    unfold expSum; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun M _ => by ring
  have h6 : ∑ M : ST1.F n, cw M * (65 * (65 / 64)) = 65 * (65 / 64) * ∑ M : ST1.F n, cw M := by
    rw [← Finset.sum_mul]; ring
  rw [h5, h6] at h1
  change _ ≤ expSum (up n) at h1
  linarith

theorem expSum_crude : expSum n ≤ (65 / 64) ^ (2 * (n : ℕ)) * ∑ M : ST1.F n, cw M := by
  unfold expSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun M _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (degree_le _ _)) (cw_nonneg M)
end
end CriticalFK.P388
