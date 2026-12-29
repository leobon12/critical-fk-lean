import CriticalFK.P309Fiber
import CriticalFK.S13DefsReference
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective

/-! P966: the discrete Gaussian on an affine lattice fibre: uniform tails when the data of the fibre are of the order of the
scale. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P966

/-! ### Linear maps on integer vectors are bounded -/

theorem lin_bound {p n : ℕ} (g : (Fin p → ℤ) →ₗ[ℤ] (Fin n → ℤ)) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (y : Fin p → ℤ) (B : ℝ), (∀ i, |(y i : ℝ)| ≤ B) → ∀ j, |(g y j : ℝ)| ≤ S * B := by
  refine ⟨∑ j, ∑ k, |(g (Pi.single k 1) j : ℝ)|, by positivity, fun y B h j => ?_⟩
  have e : g y j = ∑ k, y k * g (Pi.single k 1) j := by
    have h0 : y = ∑ k, y k • (Pi.single k 1 : Fin p → ℤ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h0, map_sum]
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl
  rw [e]; push_cast
  have h1 : |∑ k, (y k : ℝ) * (g (Pi.single k 1) j : ℝ)| ≤ (∑ k, |(g (Pi.single k 1) j : ℝ)|) * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)
  refine h1.trans ?_
  by_cases hp : Nonempty (Fin p)
  · obtain ⟨k⟩ := hp
    refine mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (h k))
    exact Finset.single_le_sum (f := fun j => ∑ k, |(g (Pi.single k 1) j : ℝ)|) (fun _ _ => by positivity) (Finset.mem_univ j)
  · have := not_nonempty_iff.1 hp
    simp

/-- The same for a map defined only on a sublattice. -/
theorem sub_bound {n m : ℕ} (N : Submodule ℤ (Fin n → ℤ)) (g : N →ₗ[ℤ] (Fin m → ℤ)) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (y : N) (B : ℝ), (∀ i, |(y.1 i : ℝ)| ≤ B) → ∀ j, |(g y j : ℝ)| ≤ S * B := by
  obtain ⟨r, snf⟩ := Submodule.smithNormalForm (Pi.basisFun ℤ (Fin n)) N
  obtain ⟨S₁, hS₁, h1⟩ := lin_bound (snf.bM.equivFun : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
  refine ⟨S₁ * ∑ j, ∑ i, |(g (snf.bN i) j : ℝ)|, by positivity, fun y B h j => ?_⟩
  have hc : ∀ i, |(snf.bN.repr y i : ℝ)| ≤ S₁ * B := by
    intro i
    have h2 := h1 y.1 B h (snf.f i)
    have h3 : (snf.bM.equivFun : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) y.1 (snf.f i) = snf.a i * snf.bN.repr y i := by
      have := snf.repr_apply_embedding_eq_repr_smul (m := y) (i := i)
      simpa only [LinearEquiv.coe_coe, Module.Basis.equivFun_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] using this
    rw [h3] at h2
    have ha : snf.a i ≠ 0 := fun h0 => by
      have h4 := snf.snf i
      rw [h0, zero_smul] at h4
      exact snf.bN.ne_zero i (Subtype.ext h4)
    have h5 : |snf.bN.repr y i| ≤ |snf.a i * snf.bN.repr y i| := by
      rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs ha)
    refine le_trans ?_ h2
    exact_mod_cast h5
  have e : g y j = ∑ i, snf.bN.repr y i * g (snf.bN i) j := by
    conv_lhs => rw [← snf.bN.sum_repr y, map_sum]
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl
  rw [e]; push_cast
  have h1 : |∑ k, (snf.bN.repr y k : ℝ) * (g (snf.bN k) j : ℝ)| ≤ (∑ k, |(g (snf.bN k) j : ℝ)|) * (S₁ * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hc k) (abs_nonneg _)
  refine h1.trans ?_
  by_cases hp : Nonempty (Fin r)
  · obtain ⟨k⟩ := hp
    have : ∑ k, |(g (snf.bN k) j : ℝ)| ≤ ∑ j, ∑ i, |(g (snf.bN i) j : ℝ)| :=
      Finset.single_le_sum (f := fun j => ∑ k, |(g (snf.bN k) j : ℝ)|) (fun _ _ => by positivity) (Finset.mem_univ j)
    calc _ ≤ (∑ j, ∑ i, |(g (snf.bN i) j : ℝ)|) * (S₁ * B) := mul_le_mul_of_nonneg_right this ((abs_nonneg _).trans (hc k))
      _ = _ := by ring
  · have := not_nonempty_iff.1 hp
    simp

/-! ### Two widths of one lattice Gaussian -/

/-- The square of the rescaled length. -/
def qu {n : ℕ} (P : ℝ) (x : Fin n → ℤ) : ℝ := ∑ i, ((x i : ℝ) / P) ^ 2

theorem qu_nonneg {n : ℕ} (P : ℝ) (x : Fin n → ℤ) : 0 ≤ qu P x := by unfold qu; positivity

theorem qu_lower {n : ℕ} (P : ℝ) (x y : Fin n → ℤ) : qu P x / 2 - qu P y ≤ qu P (y + x) := by
  unfold qu
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]; push_cast; rw [add_div]
  nlinarith [sq_nonneg ((x i : ℝ) / P + 2 * ((y i : ℝ) / P))]

theorem qu_upper {n : ℕ} (P : ℝ) (x y : Fin n → ℤ) : qu P (y + x) ≤ 2 * qu P y + 2 * qu P x := by
  unfold qu
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]; push_cast; rw [add_div]
  nlinarith [sq_nonneg ((x i : ℝ) / P - (y i : ℝ) / P)]

theorem qu_smul {n : ℕ} (P : ℝ) (k : ℕ) (x : Fin n → ℤ) : qu P ((k : ℤ) • x) = k ^ 2 * qu P x := by
  unfold qu
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring

theorem qu_one {n : ℕ} {P : ℝ} (hP : 1 ≤ P) (x : Fin n → ℤ) : qu P x ≤ qu 1 x := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_pow, div_one]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ hP)

theorem qu_le {n : ℕ} {P D : ℝ} (hP : 0 < P) (x : Fin n → ℤ) (h : ∀ i, |(x i : ℝ)| ≤ D * P) : qu P x ≤ n * D ^ 2 := by
  have : ∀ i ∈ (Finset.univ : Finset (Fin n)), ((x i : ℝ) / P) ^ 2 ≤ D ^ 2 := fun i _ => by
    rw [← sq_abs, abs_div, abs_of_pos hP]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hP).2 (h i)) 2
  exact (Finset.sum_le_sum this).trans (by simp)

/-- The weight. -/
def wt {n : ℕ} (c P : ℝ) (x : Fin n → ℤ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(c * qu P x)))

theorem widths {n : ℕ} (Λ : Submodule ℤ (Fin n → ℤ)) {c' : ℝ} (hc' : 0 < c') (c : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ P : ℝ, 1 ≤ P → ∑' x : Λ, wt c' P x.1 ≤ C * ∑' x : Λ, wt c P x.1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (2 * c / c'))
  have hk1 : (1 : ℝ) < k := (le_max_left _ _).trans_lt hk
  have hk2 : c ≤ c' * (k ^ 2 / 2) := by
    have h1 : 2 * c / c' < k := (le_max_right _ _).trans_lt hk
    rw [div_lt_iff₀ hc'] at h1
    nlinarith [mul_pos hc' (by linarith : (0 : ℝ) < k)]
  have hk0 : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
  have : NeZero k := ⟨hk0.ne'⟩
  let e := (Module.finBasis ℤ Λ).equivFun.symm
  set r := Module.finrank ℤ Λ
  let ρ : (Fin r → Fin k) → Λ := fun q => e fun i => ((q i : ℕ) : ℤ)
  refine ⟨∑ q, ENNReal.ofReal (Real.exp (c' * qu 1 (ρ q).1)), ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top, fun P hP => ?_⟩
  let f : (Fin r → ℤ) → (Fin r → Fin k) × (Fin r → ℤ) := fun m =>
    (fun i => ⟨(m i % k).toNat, by
      have h1 := Int.emod_nonneg (m i) (by exact_mod_cast hk0.ne' : (k : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (m i) (by exact_mod_cast hk0 : (0 : ℤ) < k)
      omega⟩, fun i => m i / k)
  have hf : ∀ m, m = (fun i => (((f m).1 i : ℕ) : ℤ)) + (k : ℤ) • (f m).2 := fun m => by
    ext i
    have h1 := Int.emod_nonneg (m i) (by exact_mod_cast hk0.ne' : (k : ℤ) ≠ 0)
    have h2 : (((f m).1 i : ℕ) : ℤ) = m i % k := Int.toNat_of_nonneg h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2]
    exact (Int.emod_add_mul_ediv _ _).symm
  have hfi : Function.Injective f := fun m m' h => by rw [hf m, hf m', h]
  have hpt : ∀ m, wt c' P (e m).1 ≤ ENNReal.ofReal (Real.exp (c' * qu 1 (ρ (f m).1).1)) * wt c P (e (f m).2).1 := fun m => by
    have h1 : (e m).1 = (ρ (f m).1).1 + (k : ℤ) • (e (f m).2).1 := by
      conv_lhs => rw [hf m, map_add, map_smul]
      rfl
    unfold wt
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, h1]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 := qu_lower P ((k : ℤ) • (e (f m).2).1) (ρ (f m).1).1
    rw [qu_smul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hc'.le
    have h4 := mul_le_mul_of_nonneg_left (qu_one hP (ρ (f m).1).1) hc'.le
    have h5 := mul_le_mul_of_nonneg_right hk2 (qu_nonneg P (e (f m).2).1)
    nlinarith
  rw [← e.toEquiv.tsum_eq (fun x : Λ => wt c' P x.1), ← e.toEquiv.tsum_eq (fun x : Λ => wt c P x.1), Finset.sum_mul]
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  refine (ENNReal.tsum_comp_le_tsum_of_injective hfi fun z : (Fin r → Fin k) × (Fin r → ℤ) =>
    ENNReal.ofReal (Real.exp (c' * qu 1 (ρ z.1).1)) * wt c P (e z.2).1).trans (le_of_eq ?_)
  rw [ENNReal.tsum_prod', tsum_fintype]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only
  exact ENNReal.tsum_mul_left

end CriticalFK.P966
