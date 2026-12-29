import CriticalFK.P1406Bad

/-! P1891: the free mass of the nuisance stages in which a nontrivial linear form of the first-scale
integers is small. One coordinate outside of the range of the sweeps is summed over its window. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1891
open I01 P1431 P1406

/-- An open window of radius r contains at most 2r/|a| + 1 values of an integer with slope a. -/
theorem window_sum {a r : ℝ} (ha : a ≠ 0) (hr : 0 ≤ r) (L : ℝ) :
    ∑' y : ℤ, (if |a * y + L| < r then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (2 * (r / |a|) + 1) := by
  have ha0 : 0 < |a| := abs_pos.2 ha
  set x := -L / a
  set ρ := r / |a|
  have hρ : 0 ≤ ρ := by positivity
  have h1 : ∀ y ∉ Finset.Icc ⌈x - ρ⌉ ⌊x + ρ⌋, (if |a * y + L| < r then (1 : ℝ≥0∞) else 0) = 0 := by
    intro y hy
    refine ite_eq_right fun h => hy ?_
    have e : a * y + L = a * (y - x) := by simp only [x]; field_simp; ring
    rw [e, abs_mul, mul_comm, ← lt_div_iff₀ ha0, abs_lt] at h
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    constructor <;> linarith [h.1, h.2]
  rw [tsum_eq_sum h1]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun y _ => by split_ifs <;> simp).trans ?_
  rw [Int.card_Icc, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (((⌊x + ρ⌋ + 1 - ⌈x - ρ⌉).toNat : ℤ) : ℝ) ≤ 2 * ρ + 1 := by
    rw [Int.toNat_eq_max]
    push_cast
    refine max_le ?_ (by linarith)
    linarith [Int.floor_le (x + ρ), Int.le_ceil (x - ρ)]
  exact_mod_cast h2

/-- Stages with a small linear form of the first-scale integers. -/
def thin (c : FiniteChartCode) (b : Fin c.firsts → ℝ) (r : ℝ) : Set (NuisanceStage c) :=
  {n | |∑ k, b k * (n.2.1 k : ℝ)| < r}

/-- No sweep reads a coordinate which carries an outer count. -/
theorem outer_free (c : FiniteChartCode) {φ : FreeSweep c ⊕ FreeSweep c → Fin c.firsts}
    (hv : ∀ (Y : F07.IntVec c.firsts) (i : FreeSweep c),
        firstValue c Y (.sweepLeft i.1) = Y (φ (.inl i)) ∧
        firstValue c Y (.sweepRight i.1) = Y (φ (.inr i)))
    {k₀ : Fin c.firsts} {m : ℕ} (hk : c.key.schema.first[k₀] = .outer m) : k₀ ∉ range φ := by
  rintro ⟨k | k, h⟩
  · have := key_of_value c _ _ fun Y => (hv Y k).1
    rw [h, hk] at this; simp at this
  · have := key_of_value c _ _ fun Y => (hv Y k).2
    rw [h, hk] at this; simp at this

/-- THE FREE SUM. -/
theorem thin_free_sum (c : FiniteChartCode) {P δ : ℝ} (hP : 1 < P) (hδ : 0 ≤ δ)
    (b : Fin c.firsts → ℝ) (k₀ : Fin c.firsts) (hb : b k₀ ≠ 0) {m : ℕ}
    (hk : c.key.schema.first[k₀] = .outer m) :
    ∑' n : NuisanceStage c, (if n ∈ thin c b (δ * P) then freeMass c P n else 0) ≤
      ENNReal.ofReal (δ / |b k₀| + P⁻¹) * freeSize c P := by
  have hP0 : 0 < P := by linarith
  have hS1 : 1 ≤ Real.sqrt P := Real.one_le_sqrt.2 hP.le
  obtain ⟨φ, hφ, hv⟩ := sweep_coordinates c
  have hout := outer_free c hv hk
  have hcard : Fintype.card {k : Fin c.firsts // k ∉ range φ} =
      c.firsts - 2 * Fintype.card (FreeSweep c) := by
    have h2 : Fintype.card {k : Fin c.firsts // k ∈ range φ} =
        2 * Fintype.card (FreeSweep c) := by
      rw [← Fintype.card_congr (Equiv.ofInjective φ hφ), Fintype.card_sum]; ring
    have h3 := Fintype.card_subtype_compl fun k => k ∈ range φ
    rw [Fintype.card_fin, h2] at h3
    exact h3
  set a := ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P)
  set a' := ENNReal.ofReal (4 * Real.exp 1 * P)
  set κ := ENNReal.ofReal (δ / |b k₀| + P⁻¹)
  set w := ENNReal.ofReal (2 * (δ * P / |b k₀|) + 1)
  have hw : w ≤ a' * κ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have e : 4 * Real.exp 1 * P * (δ / |b k₀| + P⁻¹) =
        Real.exp 1 * (4 * (δ * P / |b k₀|) + 4) := by field_simp
    have h0 : 0 ≤ δ * P / |b k₀| := by positivity
    rw [e]; nlinarith
  let β (k : Fin c.firsts) (y : ℤ) : ℝ≥0∞ := if k = k₀ then (if y = 0 then 1 else 0) else gw P y
  let G (n : NuisanceStage c) : ℝ≥0∞ := (∏ j, chunkWeight c P j (n.1 j)) *
    ((∏ k, β k (n.2.1 k)) * ∏ i, P1297.sweepWordMass c P n.2.1 i (n.2.2 i))
  let q (n : NuisanceStage c) : ℤ × NuisanceStage c :=
    (n.2.1 k₀, (n.1, Function.update n.2.1 k₀ 0, n.2.2))
  have hq : Function.Injective q := by
    rintro ⟨d, Y, u⟩ ⟨d', Y', u'⟩ h
    simp only [q, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have : Y = Y' := by
      funext k
      by_cases hkk : k = k₀
      · rw [hkk]; exact h1
      · simpa [hkk] using congrFun h3 k
    subst h2 h4 this; rfl
  let H (z : ℤ × NuisanceStage c) : ℝ≥0∞ :=
    G z.2 * (if |b k₀ * z.1 + ∑ k ∈ Finset.univ.erase k₀, b k * (z.2.2.1 k : ℝ)| < δ * P then 1 else 0)
  have hpt : ∀ n, (if n ∈ thin c b (δ * P) then freeMass c P n else 0) ≤ H (q n) := by
    rintro ⟨d, Y, u⟩
    split_ifs with hn
    · have h1 : |b k₀ * (Y k₀ : ℝ) + ∑ k ∈ Finset.univ.erase k₀,
          b k * ((Function.update Y k₀ 0 k : ℤ) : ℝ)| < δ * P := by
        have e : ∑ k ∈ Finset.univ.erase k₀, b k * ((Function.update Y k₀ 0 k : ℤ) : ℝ) =
            ∑ k ∈ Finset.univ.erase k₀, b k * (Y k : ℝ) :=
          Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [e, Finset.add_sum_erase _ (fun k => b k * (Y k : ℝ)) (Finset.mem_univ k₀)]
        exact hn
      simp only [H, q]
      rw [ite_eq_left h1, mul_one, freeMass_eq c hP0]
      refine mul_le_mul_right (mul_le_mul' (Finset.prod_le_prod fun k _ => ?_)
        (Finset.prod_le_prod fun i _ => le_of_eq ?_)) _
      · by_cases hkk : k = k₀
        · subst hkk; simpa [β] using gw_le_one P _
        · simp [β, hkk]
      · by_cases hr : c.sweepRetained i.val
        · simp only [P1297.sweepWordMass, hr, ite_true]
        · have hne : ∀ z, φ z ≠ k₀ := fun z h => hout ⟨z, h⟩
          simp only [P1297.sweepWordMass, hr, ite_false]
          rw [(hv _ ⟨i, hr⟩).1, (hv _ ⟨i, hr⟩).2, (hv _ ⟨i, hr⟩).1, (hv _ ⟨i, hr⟩).2,
            Function.update_of_ne (hne _), Function.update_of_ne (hne _)]
    · exact zero_le
  have hG : ∑' n, G n ≤ a ^ Fintype.card (FreeChunk c) *
      (a' ^ (c.firsts - 2 * Fintype.card (FreeSweep c) - 1) *
        ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) ^ Fintype.card (FreeSweep c)) := by
    refine (free_gen c P hP φ hv (chunkWeight c P) β fun k y => ?_).trans ?_
    · simp only [β]; split_ifs
      · exact le_rfl
      · exact zero_le
      · exact gw_le_one P y
    refine mul_le_mul' ?_ (mul_le_mul_left ?_ _)
    · have : ∀ j, ∑' y, chunkWeight c P j y ≤ if ¬ c.chunkRetained j then a else 1 := by
        intro j
        by_cases hj : c.chunkRetained j
        · simp only [chunkWeight, hj, ite_true, tsum_ite_eq, not_true, ite_false, le_refl]
        · simp only [chunkWeight, hj, ite_false, not_false_eq_true, ite_true]; exact gw_sum hS1
      refine (Finset.prod_le_prod fun j _ => this j).trans (le_of_eq ?_)
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Fintype.card_subtype]
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨k₀, hout⟩ : {k // k ∉ range φ}))]
      have h1 : ∑' y, β k₀ y = 1 := by simp [β]
      rw [h1, one_mul]
      refine (Finset.prod_le_pow_card _ _ a' fun k hk => ?_).trans (le_of_eq ?_)
      · have : k.1 ≠ k₀ := fun h => Finset.ne_of_mem_erase hk (Subtype.ext h)
        simp only [β, this, ite_false]; exact gw_sum hP.le
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have hD : 1 ≤ c.firsts - 2 * Fintype.card (FreeSweep c) := by
    rw [← hcard]; exact Fintype.card_pos_iff.2 ⟨⟨k₀, hout⟩⟩
  refine (ENNReal.tsum_le_tsum hpt).trans ((ENNReal.tsum_comp_le_tsum_of_injective hq H).trans ?_)
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  simp only [H, ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun n => mul_le_mul_right (window_sum hb (by positivity) _) _).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul' hG hw).trans (le_of_eq ?_)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hD
  rw [freeSize, hd, Nat.add_sub_cancel_left, pow_add, pow_one]
  ring

end CriticalFK.P1891
