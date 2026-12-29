import CriticalFK.P1431Total

/-! The free sum over all nuisance variables, with other weights in each coordinate; one-dimensional
sums over the bad values of one coordinate. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1406
open I01 P1431

/-- Gaussian weight of one integer at scale s. -/
def gw (s : ℝ) (y : ℤ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((y : ℝ) / s) ^ 2 / 2))

theorem gw_le_one (s : ℝ) (y : ℤ) : gw s y ≤ 1 := by
  rw [gw, ENNReal.ofReal_le_one, Real.exp_le_one_iff]
  nlinarith [sq_nonneg ((y : ℝ) / s)]

/-- Values which are too small or too large at scale s. -/
def badValues (K s : ℝ) : Set ℤ := {y | |(y : ℝ) / s| < K⁻¹ ∨ K < |(y : ℝ) / s|}

theorem small_sum {K s : ℝ} (hK : 1 ≤ K) (hs : K ≤ s) :
    ∑' y : ℤ, (if |(y : ℝ) / s| < K⁻¹ then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (3 * s / K) := by
  have hK0 : 0 < K := by linarith
  have hs0 : 0 < s := by linarith
  let N := ⌊s / K⌋₊
  have h1 : ∀ y ∉ Finset.Icc (-(N : ℤ)) N,
      (if |(y : ℝ) / s| < K⁻¹ then (1 : ℝ≥0∞) else 0) = 0 := by
    intro y hy
    refine ite_eq_right fun h => hy ?_
    rw [abs_div, abs_of_pos hs0, div_lt_iff₀ hs0, inv_mul_eq_div] at h
    have h2 : y.natAbs ≤ N := Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact h.le)
    rw [Finset.mem_Icc]; omega
  rw [tsum_eq_sum h1]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun y _ => by split_ifs <;> simp).trans ?_
  rw [Int.card_Icc, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  have h3 : (N : ℝ) ≤ s / K := Nat.floor_le (by positivity)
  have h4 : 1 ≤ s / K := (one_le_div hK0).2 hs
  rw [h2, mul_div_assoc]; push_cast; linarith

theorem large_sum {K s : ℝ} (hK : 1 ≤ K) (hs : K ≤ s) :
    ∑' y : ℤ, (if K < |(y : ℝ) / s| then gw s y else 0) ≤
      ENNReal.ofReal (8 * Real.exp 1 * s / K) := by
  have hK0 : 0 < K := by linarith
  have hs0 : 0 < s := by linarith
  have h1 : ∀ y : ℤ, (if K < |(y : ℝ) / s| then gw s y else 0) ≤
      ENNReal.ofReal K⁻¹ * ENNReal.ofReal (Real.exp (-((y : ℝ) / (2 * s)) ^ 2 / 2)) := by
    intro y
    split_ifs with h
    · rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set x := (y : ℝ) / s
      have e : (y : ℝ) / (2 * s) = x / 2 := by simp only [x]; field_simp
      have h2 := Real.add_one_le_exp (3 * x ^ 2 / 8)
      have h3 : |x| ≤ 3 * x ^ 2 / 8 + 1 := by
        rw [← sq_abs x]; nlinarith [sq_nonneg (|x| * 3 - 4)]
      rw [e, show -x ^ 2 / 2 = -(3 * x ^ 2 / 8) + -(x / 2) ^ 2 / 2 by ring, Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [Real.exp_neg]
      exact inv_anti₀ hK0 (by linarith)
    · exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (gauss_sum (2 * s) (by linarith)) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp; ring

/-- The bad values of one coordinate carry at most the fraction 3/K. -/
theorem bad_sum {K s : ℝ} (hK : 1 ≤ K) (hs : K ≤ s) :
    ∑' y : ℤ, (if y ∈ badValues K s then gw s y else 0) ≤
      ENNReal.ofReal (4 * Real.exp 1 * s) * ENNReal.ofReal (3 / K) := by
  have hK0 : 0 < K := by linarith
  have hs0 : 0 < s := by linarith
  have h1 : ∀ y : ℤ, (if y ∈ badValues K s then gw s y else 0) ≤
      (if |(y : ℝ) / s| < K⁻¹ then (1 : ℝ≥0∞) else 0) +
        (if K < |(y : ℝ) / s| then gw s y else 0) := by
    intro y
    split_ifs with h h2 h3 h3
    · exact (gw_le_one s y).trans le_self_add
    · exact (gw_le_one s y).trans le_self_add
    · exact le_add_self
    · exact absurd h (not_or.2 ⟨h2, h3⟩)
    all_goals exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_add]
  refine (add_le_add (small_sum hK hs) (large_sum hK hs)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  rw [← add_div, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hK0.le
  nlinarith

/-- A product sum in which disjoint pairs of coordinates carry other weights. -/
theorem paired_gen {D : ℕ} {N : Type} [Fintype N] (φ : N ⊕ N → Fin D)
    (β : Fin D → ℤ → ℝ≥0∞) (hβ : ∀ k y, β k y ≤ 1)
    (g : N → ℤ × ℤ → ℝ≥0∞) :
    ∑' Y : Fin D → ℤ, (∏ k, β k (Y k)) * ∏ i, g i (Y (φ (.inl i)), Y (φ (.inr i))) ≤
      (∏ k : {k : Fin D // k ∉ range φ}, ∑' y, β k y) * ∏ i, ∑' z, g i z := by
  let R := {k : Fin D // k ∉ range φ}
  let q : (Fin D → ℤ) → (R → ℤ) × (N → ℤ × ℤ) :=
    fun Y => (fun k => Y k.1, fun i => (Y (φ (.inl i)), Y (φ (.inr i))))
  have hq : Function.Injective q := by
    intro Y Y' h
    funext k
    by_cases hk : k ∈ range φ
    · obtain ⟨i | i, rfl⟩ := hk
      · exact congrArg Prod.fst (congrFun (congrArg Prod.snd h) i)
      · exact congrArg Prod.snd (congrFun (congrArg Prod.snd h) i)
    · exact congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  let G : (R → ℤ) × (N → ℤ × ℤ) → ℝ≥0∞ := fun u => (∏ k, β k.1 (u.1 k)) * ∏ i, g i (u.2 i)
  have h1 : ∀ Y : Fin D → ℤ, (∏ k, β k (Y k)) * ∏ i, g i (Y (φ (.inl i)), Y (φ (.inr i))) ≤
      G (q Y) := by
    intro Y
    refine mul_le_mul_left ?_ _
    change _ ≤ ∏ k : R, β k.1 (Y k.1)
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun k => k ∉ range φ) fun k => β k (Y k)]
    exact mul_le_of_le_one_right zero_le (Finset.prod_le_one fun _ _ => hβ _ _)
  refine (ENNReal.tsum_le_tsum h1).trans ((ENNReal.tsum_comp_le_tsum_of_injective hq G).trans ?_)
  rw [ENNReal.tsum_prod']
  simp only [G, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [tsum_pi fun (k : R) y => β k.1 y, tsum_pi g]

/-- Free sum with arbitrary product weights for the discrepancies and the integers. -/
theorem free_gen (c : FiniteChartCode) (P : ℝ) (hP : 1 < P)
    (φ : FreeSweep c ⊕ FreeSweep c → Fin c.firsts)
    (hv : ∀ (Y : F07.IntVec c.firsts) (i : FreeSweep c),
        firstValue c Y (.sweepLeft i.1) = Y (φ (.inl i)) ∧
        firstValue c Y (.sweepRight i.1) = Y (φ (.inr i)))
    (α : Fin c.key.schema.chunks → ℤ → ℝ≥0∞) (β : Fin c.firsts → ℤ → ℝ≥0∞)
    (hβ : ∀ k y, β k y ≤ 1) :
    ∑' n : NuisanceStage c, (∏ j, α j (n.1 j)) * ((∏ k, β k (n.2.1 k)) *
        ∏ i, P1297.sweepWordMass c P n.2.1 i (n.2.2 i)) ≤
      (∏ j, ∑' y, α j y) * ((∏ k : {k // k ∉ range φ}, ∑' y, β k y) *
        ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) ^ Fintype.card (FreeSweep c)) := by
  set T := F05.peelingTime P
  have hT : 1 < T := one_lt_peeling hP
  let g (z : ℤ × ℤ) : ℝ≥0∞ := ∑' w : List S08.RawMove,
    if wordEndpoint w = z then S13.positiveCountMass T w.length * P1297.rawWordWeight w else 0
  have e4 : ∀ (Y : F07.IntVec c.firsts), (∑' w : Fin c.key.schema.sweeps → List S08.RawMove,
      ∏ i, P1297.sweepWordMass c P Y i (w i)) ≤
      ∏ i : FreeSweep c, g (Y (φ (.inl i)), Y (φ (.inr i))) := by
    intro Y
    rw [P309.tsum_fin_prod _ fun i (w : List S08.RawMove) => P1297.sweepWordMass c P Y i w,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin c.key.schema.sweeps =>
        ¬ c.sweepRetained i.val)]
    refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one fun i _ => ?_)).trans
      (Finset.prod_le_prod fun i _ => le_of_eq (tsum_congr fun w => ?_))
    · have h2 := not_not.1 i.2
      simp only [P1297.sweepWordMass, h2, ite_true, tsum_ite_eq, le_refl]
    · rw [P1297.sweepWordMass, ite_eq_right i.2, (hv Y i).1, (hv Y i).2]
  have e5 : ∑' z, g z ≤ ENNReal.ofReal (2 * Real.exp 2 * T) := by
    simp only [g]
    rw [ENNReal.tsum_comm]
    refine le_trans (le_of_eq ?_) (count_upper T hT.le)
    rw [← word_sum]
    refine tsum_congr fun w => ?_
    rw [tsum_ite_eq']
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [P309.tsum_fin_prod _ α]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun Y => mul_le_mul_right (e4 Y) _).trans ?_
  refine (paired_gen φ β hβ fun _ => g).trans (mul_le_mul_right ?_ _)
  rw [Finset.prod_const, Finset.card_univ]
  exact pow_le_pow_left' e5 _

end CriticalFK.P1406
