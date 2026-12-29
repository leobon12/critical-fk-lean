import CriticalFK.S19DefsSpine
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! P1260: the sum over the bands along one ancestry line. With at most `A exp(δk)` visits in
band `k`, trunk diameters `G exp(-βk)` give a geometric series in the starting band; the bounded
number of links costs a small power of the perimeter unit. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1260
open S19

/-- The bound for all places of band larger than `K`. -/
def tailBound (β δ A G C u c : ℝ) (K : ℕ) : ℝ :=
  A * G * Real.exp (β * (1 + Real.log C)) *
      (Real.exp (-(β-δ)) ^ (K+1) / (1 - Real.exp (-(β-δ)))) +
    A * c * ((Real.log (C*u) + 1) * (C*u) ^ δ)

theorem line_sum {β δ A G C u c : ℝ} {K : ℕ} (hβ : 0 < β) (hδ : 0 < δ) (hδβ : δ < β)
    (hA : 0 < A) (hG : 0 ≤ G) (hC : 1 ≤ C) (hu : 1 ≤ u) (hc : 0 ≤ c) (J : Finset ℕ) (ℓ : ℕ → ℕ)
    (hJ : ∀ j ∈ J, 0 < ℓ j ∧ K < ⌊Real.log (u / ℓ j)⌋₊)
    (hv : ∀ k : ℕ, ((J.filter fun j => InPerimeterBand (C*u) k (ℓ j)).card : ℝ) ≤
      A * Real.exp (δ*k)) :
    ∑ j ∈ J, (G * Real.exp (-β * ⌊Real.log (u / ℓ j)⌋₊) + c) ≤ tailBound β δ A G C u c K := by
  have hu0 : 0 < u := by linarith
  have hC0 : 0 < C := by linarith
  have hP : 1 ≤ C*u := by nlinarith
  have hP0 : 0 < C*u := by linarith
  have hL : 0 ≤ Real.log C := Real.log_nonneg hC
  have hLP : 0 ≤ Real.log (C*u) := Real.log_nonneg hP
  set N := ⌊Real.log (C*u)⌋₊
  set r := Real.exp (-(β-δ)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; linarith
  set E := Real.exp (β * (1 + Real.log C)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  let g : ℕ → ℕ := fun j => ⌊Real.log (C*u / ℓ j)⌋₊
  have facts : ∀ j ∈ J, g j ∈ Finset.Ico (K+1) (N+1) ∧ InPerimeterBand (C*u) (g j) (ℓ j) ∧
      Real.exp (-β * ⌊Real.log (u / ℓ j)⌋₊) ≤ E * Real.exp (-β * g j) := by
    intro j hj
    obtain ⟨h0, h1⟩ := hJ j hj
    have hl : (1:ℝ) ≤ ℓ j := by exact_mod_cast h0
    have hl0 : (0:ℝ) < ℓ j := by linarith
    have e1 : Real.log (C*u / ℓ j) = Real.log C + Real.log (u / ℓ j) := by
      rw [mul_div_assoc, Real.log_mul hC0.ne' (by positivity)]
    have hpos : 0 < Real.log (u / ℓ j) := Nat.pos_of_floor_pos (by omega)
    have h2 : 0 ≤ Real.log (C*u / ℓ j) := by rw [e1]; linarith
    have h3 : (g j : ℝ) ≤ Real.log (C*u / ℓ j) := Nat.floor_le h2
    have h4 : Real.log (C*u / ℓ j) < g j + 1 := Nat.lt_floor_add_one _
    have h5 : Real.log (u / ℓ j) < ⌊Real.log (u / ℓ j)⌋₊ + 1 := Nat.lt_floor_add_one _
    have e2 : (ℓ j : ℝ) = C*u * Real.exp (-Real.log (C*u / ℓ j)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    refine ⟨Finset.mem_Ico.2 ⟨?_, ?_⟩, ⟨h0, ?_, ?_⟩, ?_⟩
    · have : ⌊Real.log (u / ℓ j)⌋₊ ≤ g j := Nat.floor_mono (by rw [e1]; linarith)
      omega
    · refine Nat.lt_succ_of_le (Nat.floor_mono (Real.log_le_log (by positivity) ?_))
      exact div_le_self hP0.le hl
    · conv_rhs => rw [e2]
      gcongr
    · conv_lhs => rw [e2]
      gcongr
    · rw [hE, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have : (g j : ℝ) - Real.log C - 1 ≤ ⌊Real.log (u / ℓ j)⌋₊ := by linarith
      nlinarith
  have h1 : ∑ j ∈ J, (G * Real.exp (-β * ⌊Real.log (u / ℓ j)⌋₊) + c) ≤
      ∑ k ∈ Finset.Ico (K+1) (N+1), (A * G * E * r^k + A * c * (C*u)^δ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun j hj => (facts j hj).1)]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkN : (k:ℝ) ≤ Real.log (C*u) :=
      (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hk).2 : (k:ℝ) ≤ N).trans
        (Nat.floor_le hLP)
    have hterm : ∀ j ∈ J.filter (fun j => g j = k),
        G * Real.exp (-β * ⌊Real.log (u / ℓ j)⌋₊) + c ≤ G * (E * Real.exp (-β*k)) + c := by
      intro j hj
      obtain ⟨hj, hk⟩ := Finset.mem_filter.1 hj
      have := (facts j hj).2.2
      rw [hk] at this
      gcongr
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    have hcard : ((J.filter fun j => g j = k).card : ℝ) ≤ A * Real.exp (δ*k) := by
      refine le_trans ?_ (hv k)
      norm_cast
      refine Finset.card_le_card fun j hj => ?_
      obtain ⟨hj, hk⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨hj, hk ▸ (facts j hj).2.1⟩
    have e3 : Real.exp (δ*k) * Real.exp (-β*k) = r^k := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (δ*k) ≤ (C*u)^δ := by
      rw [Real.rpow_def_of_pos hP0]
      apply Real.exp_le_exp.2
      nlinarith
    calc _ ≤ A * Real.exp (δ*k) * (G * (E * Real.exp (-β*k)) + c) := by gcongr
      _ = A * G * E * (Real.exp (δ*k) * Real.exp (-β*k)) + A * c * Real.exp (δ*k) := by ring
      _ ≤ _ := by rw [e3]; gcongr
  refine h1.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    tailBound]
  have h2 := geom_sum_Ico_le_of_lt_one (m := K+1) (n := N+1) hr0.le hr1
  have h3 : ((N + 1 - (K+1) : ℕ) : ℝ) ≤ Real.log (C*u) + 1 := by
    have : ((N + 1 - (K+1) : ℕ) : ℝ) ≤ N + 1 := by exact_mod_cast Nat.sub_le _ _
    linarith [Nat.floor_le hLP]
  have h4 : 0 ≤ (C*u)^δ := Real.rpow_nonneg hP0.le _
  refine add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) ?_
  calc _ = A * c * (((N + 1 - (K+1) : ℕ) : ℝ) * (C*u)^δ) := by ring
    _ ≤ _ := by gcongr

end CriticalFK.P1260
