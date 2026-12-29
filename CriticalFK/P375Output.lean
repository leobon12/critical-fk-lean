import CriticalFK.S18StatementsAccounting

/-! Finite accounting over labels and colors, with the exact change of units. -/
noncomputable section
open scoped BigOperators
namespace CriticalFK.P375
open S18

theorem weight_add (ξ : ℝ) (i j : ℤ) :
    weight ξ (i + j) = weight ξ i * weight ξ j := by
  simp only [weight, Int.cast_add, mul_add]
  exact Real.rpow_add two_pos _ _

theorem E9_11_accounting_of : S18.E9_11_accounting := by
  classical
  intro n Q N m label color ξ δ κ η A hN hδ hκ hη hA hlabel hgain
  let J := Finset.Icc (N : ℤ) (2 * N)
  have hmem (e : Fin n) : (label e, color e) ∈ J ×ˢ Finset.univ := by
    simpa only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true, J]
      using hlabel e
  have hsum : (∑ e, δ * weight ξ (label e + m)) ≤
      (J.card : ℝ) * Q * (κ * η * A) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e _ => hmem e)
      (fun e => δ * weight ξ (label e + m))]
    calc
      _ ≤ ∑ _p ∈ J ×ˢ (Finset.univ : Finset (Fin Q)), κ * η * A := by
        apply Finset.sum_le_sum
        rintro ⟨i, c⟩ hp
        simpa only [Prod.mk.injEq] using
          hgain i (Finset.mem_product.mp hp).1 c
      _ = _ := by simp [Finset.card_product, Nat.cast_mul, mul_assoc]
  have hcard : J.card = N + 1 := by
    simp only [J, Int.card_Icc]
    omega
  rw [hcard, Nat.cast_add, Nat.cast_one] at hsum
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbound : ((N : ℝ) + 1) * Q * (κ * η * A) ≤
      (2 * N) * Q * (κ * η * A) := by
    gcongr
    linarith
  have hscale : (∑ e, δ * weight ξ (label e + m)) =
      (δ * weight ξ m) * ∑ e, weight ξ (label e) := by
    simp_rw [weight_add]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hscale] at hsum
  have hw : 0 < weight ξ m := Real.rpow_pos_of_pos two_pos _
  calc
    _ ≤ ((2 * N) * Q * (κ * η * A)) / (δ * weight ξ m) := by
      apply (le_div_iff₀ (mul_pos hδ hw)).2
      simpa only [mul_comm (∑ e, weight ξ (label e))] using hsum.trans hbound
    _ = _ := by ring

end CriticalFK.P375
