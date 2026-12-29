import CriticalFK.P583Valid
import CriticalFK.P401
import CriticalFK.P405Graph
import CriticalFK.P412Bridge
import CriticalFK.P666ScaleCore
import CriticalFK.P667Graph

/-! P585: total count minus cost, p.210, for one equality graph. `cov j` is the number of
covered singletons, `G` bounds the grid excess (11.7), `X₁`, `X₂` are the bounds (11.9). -/
noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P585
open CriticalFK.I01

/-- One level: `n - (v-c+λv+3λ/2 cov) ≤ -(n-2d)₊/2 + (u-cov) + cov/4 + 3/2 (1/2-λ) n`. -/
theorem level {n m J j : ℕ} (D : S21.EqualityData n m) {r lambda : ℝ} (hD : D.Valid J)
    (hj : j ≤ J) (hr : 0 < r) (hl : lambda ≤ 1/2) {k : ℕ} (hk : k ≤ D.u r j) :
    ((D.leaves.nodes r j).card : ℝ) -
        ((D.v r j : ℝ) - D.c r j + lambda * D.v r j + (3/2:ℝ) * lambda * k) ≤
      -(1/2:ℝ) * max (((D.leaves.nodes r j).card : ℝ) - 2 * (D.bases.card : ℝ)) 0 +
        ((D.u r j : ℝ) - k) + (1/4:ℝ) * k +
        3/2 * (1/2 - lambda) * (D.leaves.nodes r j).card := by
  have h1 := P667.U11_6a_of.2 n m J j D r hD hj hr
  have h2 := (P405.D11_2_Graph_of n m J D hD r j hr hj).2.2.2
  have h3 : (D.u r j : ℝ) + D.v r j = (D.leaves.nodes r j).card := by exact_mod_cast h2
  have h4 : (k : ℝ) ≤ D.u r j := by exact_mod_cast hk
  have h5 : (0:ℝ) ≤ D.v r j := Nat.cast_nonneg _
  have h6 : (0:ℝ) ≤ 1/2 - lambda := by linarith
  have h7 := mul_nonneg h6 h5
  have h8 := mul_nonneg h6 (sub_nonneg.2 h4)
  rw [← h3] at h1 ⊢
  nlinarith

/-- All levels together. `S` is the total number of boxes. -/
theorem levels {n m : ℕ} (D : S21.EqualityData n m) (s : S21.Scales) {lambda : ℝ}
    (hD : D.Valid s.J) (hT : 0 < s.T) (hR : 2 ≤ s.R) (hbN : 0 ≤ s.b * s.N)
    (hl : lambda ≤ 1/2) (cov : ℕ → ℕ) (hcov : ∀ j, cov j ≤ D.u (s.r j) j)
    {V G X₁ X₂ : ℝ}
    (hV : s.g * ∑ j ∈ Finset.range (s.J+1), ((D.leaves.nodes (s.r j) j).card : ℝ) ≤ V)
    (hG : V - s.g * ∑ j ∈ Finset.range (s.J+1), ((D.leaves.nodes (s.r j) j).card : ℝ) ≤ G)
    (h1 : s.g * ∑ j ∈ Finset.range (s.J+1), ((D.u (s.r j) j : ℝ) - cov j) ≤ X₁)
    (h2 : s.g * ∑ j ∈ Finset.range (s.J+1), (cov j : ℝ) ≤ X₂) :
    V - s.g * ∑ j ∈ Finset.range (s.J+1), ((D.v (s.r j) j : ℝ) - D.c (s.r j) j +
        lambda * D.v (s.r j) j + (3/2:ℝ) * lambda * cov j) ≤
      -(1/2:ℝ) * max (V - 2 * D.bases.card * s.b * s.N) 0 + X₁ + 1/4 * X₂ +
        3/2 * (1/2 - lambda) * V + 3/2 * G + D.bases.card * s.g := by
  have hg : 0 < s.g := P666.g_pos hR
  set S := Finset.range (s.J+1) with hS
  set M := ∑ j ∈ S, ((D.leaves.nodes (s.r j) j).card : ℝ) with hM
  set P := ∑ j ∈ S, max (((D.leaves.nodes (s.r j) j).card : ℝ) - 2 * (D.bases.card : ℝ)) 0
    with hP
  have hsum := Finset.sum_le_sum fun j (hj : j ∈ S) =>
    level D hD (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) (P404.r_pos hT hR j) hl (hcov j)
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_add_distrib (f := fun j => _ + _), Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum
  have hA := mul_le_mul_of_nonneg_left hsum hg.le
  have hJ : ((s.J+1 : ℕ) : ℝ) * s.g ≤ s.b * s.N + (1:ℕ) * s.g := P666.level_bound hR hbN le_rfl
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hP1 : M - 2 * D.bases.card * ((s.J+1 : ℕ) : ℝ) ≤ P := by
    have h3 : ∑ j ∈ S, (((D.leaves.nodes (s.r j) j).card : ℝ) - 2 * (D.bases.card : ℝ)) ≤ P :=
      Finset.sum_le_sum fun _ _ => le_max_left _ _
    rw [Finset.sum_sub_distrib, Finset.sum_const, hS, Finset.card_range, nsmul_eq_mul] at h3
    linarith
  have hb0 : (0:ℝ) ≤ D.bases.card := Nat.cast_nonneg _
  have hmax : max (V - 2 * D.bases.card * s.b * s.N) 0 ≤
      s.g * P + G + 2 * D.bases.card * s.g := by
    have hG0 : 0 ≤ G := by linarith
    refine max_le ?_ (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hP1 hg.le
    have h5 := mul_le_mul_of_nonneg_left hJ (by positivity : (0:ℝ) ≤ 2 * D.bases.card)
    push_cast at h4 h5
    nlinarith
  have hlast : 3/2 * (1/2 - lambda) * (s.g * M) ≤ 3/2 * (1/2 - lambda) * V :=
    mul_le_mul_of_nonneg_left hV (by linarith)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hA h1 h2 ⊢
  nlinarith

end CriticalFK.P585
