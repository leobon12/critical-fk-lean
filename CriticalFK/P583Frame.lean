import CriticalFK.P583Payment

/-! P583: the sum over exact choices of the forced payments, for one frame (p.209). -/
noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P583
open CriticalFK.I01

variable {d : ℕ} {f : AddressFrame d} {w : TagTable d f.scales.J}

/-- The sum over representatives, bins and shared moves, for one frame. -/
theorem frame_payment (hw : f.Proper w) (h64 : 64 ≤ f.scales.R) (hT : 0 < f.scales.T)
    (h1 : ∀ j ≤ f.scales.J+1, 1 ≤ f.scales.r j) (hK : 0 < f.stride) {θ c₂ C₀ l : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) (hc₂ : 0 < c₂) (hC₀ : 0 < C₀) (hl : 0 < l) (hl1 : l ≤ 1)
    (hq : Real.exp (-(c₂ * f.scales.g * f.stride)) ≤ (1/2)^(2*d+1))
    (δ : ℕ × ℕ × ℕ) (c : (f.family w δ).Code 0) :
    ∑ i, ENNReal.ofReal (Real.exp (C₀ * (((f.family w δ).chunks 0 : ℝ) +
        (f.family w δ).forced 0))) * ((f.family w δ).plan 0 c i).forcedPayment θ c₂ ≤
      ENNReal.ofReal (Real.exp (C₀ * (d + 2 * w.links) +
        ((w.links * Real.log (1/l) + l * (2^(d+1) * (2 * w.links +
          d * (1 - (f.scales.R:ℝ)^(-(1-θ)))⁻¹ * ((f.scales.R + 9) * c.total w.depth)))) +
        (l * f.budget w c + w.links * Real.log (1 + 1/l))))) := by
  have hr := P404.r_pos hT (by omega : 2 ≤ f.scales.R)
  set Y : (Fin w.links → Option (Fin f.horizon)) → ℝ := fun F =>
    ∏ k ∈ used F, weight θ c₂ c (grp F k) k with hY
  have hY0 : ∀ F, 0 ≤ Y F := fun F => Finset.prod_nonneg fun k _ => weight_nonneg hr _ _ _ _ _
  set X : ℝ := Real.exp (C₀ * (d + 2 * w.links)) with hX
  have s1 : ∀ i, ENNReal.ofReal (Real.exp (C₀ * (((f.family w δ).chunks 0 : ℝ) +
        (f.family w δ).forced 0))) * ((f.family w δ).plan 0 c i).forcedPayment θ c₂ ≤
      ENNReal.ofReal (X * Y ((f.admissible w δ c).equivFin.symm i).1.forced) := by
    intro i
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    obtain ⟨-, -, -, -, -, hn⟩ := family_facts h64 hT δ c i
    have hm := Finset.mem_filter.1 ((f.admissible w δ c).equivFin.symm i).2
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ?_ hC₀.le)))
      (payment_le hT (by omega) hθ.le hc₂ _ (Finset.mem_filter.1 hm.1).2 hm.2.1)
    change (δ.1 : ℝ) + δ.2.2 ≤ _
    exact_mod_cast hn
  set V : Finset (Fin w.links → Fin (f.budget w c + 1)) :=
    Finset.univ.filter fun v => (∑ e, (v e).val) ≤ f.budget w c with hV
  have s2 : ∑ q ∈ f.admissible w δ c, Y q.forced ≤
      ∑ p ∈ (Finset.univ : Finset (Fin w.links → Option (Fin f.horizon))) ×ˢ V, Y p.1 := by
    have hinj : Set.InjOn (fun q : f.Assignment w c => (q.forced, q.bin))
        (f.admissible w δ c) := by
      rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    rw [← Finset.sum_image (f := fun p : (Fin w.links → Option (Fin f.horizon)) ×
      (Fin w.links → Fin (f.budget w c + 1)) => Y p.1) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hY0 _
    intro p hp
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 hp
    have hv : q.Valid c (f.codeLayout w c) f.scales f.shift :=
      (Finset.mem_filter.1 (Finset.mem_filter.1 hq').1).2
    simpa [hV] using hv.2.2.2.2.2.2.2
  have s3 : ∑ p ∈ (Finset.univ : Finset (Fin w.links → Option (Fin f.horizon))) ×ˢ V, Y p.1 =
      (∑ F, Y F) * S21.binCount w.links (f.budget w c) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun F _ => ?_
    refine (Finset.sum_const (Y F)).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    rfl
  have s4 := (forced_sum (weight θ c₂ c) (weight_nonneg hr θ c₂ c) hl hl1).trans
    (Real.exp_le_exp.2 (add_le_add_right (mul_le_mul_of_nonneg_left
      (weight_sum hw h64 hT h1 hK hθ1 hc₂ hq c) hl.le) _))
  have s5 := P403.binCount_le hl w.links (f.budget w c)
  refine (Finset.sum_le_sum fun i _ => s1 i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (hY0 _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have e1 : ∑ i, Y ((f.admissible w δ c).equivFin.symm i).1.forced =
      ∑ q ∈ f.admissible w δ c, Y q.forced := by
    rw [Equiv.sum_comp (f.admissible w δ c).equivFin.symm (fun x => Y x.1.forced)]
    exact Finset.sum_coe_sort (f.admissible w δ c) (fun q => Y q.forced)
  refine e1.le.trans (s2.trans (s3.le.trans ?_))
  rw [Real.exp_add]
  exact mul_le_mul s4 s5 (Nat.cast_nonneg _) (Real.exp_pos _).le

end CriticalFK.P583
