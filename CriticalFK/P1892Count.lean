import CriticalFK.P1509

/-! P1892: a window of a linear form leaves few values of one duration; a product sum in which one coordinate
is confined to a window that depends on the others; words of one sweep in such a window. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1892
open I01 P1298 P1431

/-- An interval of length 2x/|α| holds at most 2x/|α| + 1 integers. -/
theorem window_count (α x y : ℝ) (hα : α ≠ 0) (hx : 0 ≤ x) :
    ∑' n : ℕ, (if |α * n + y| < x then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (2 * x / |α| + 1) := by
  have hα' : 0 < |α| := abs_pos.2 hα
  let r := x / |α|
  let z := -y / α
  let F := Finset.Icc (⌊z - r⌋ + 1) (⌈z + r⌉ - 1)
  have hr : 0 ≤ r := by positivity
  have hmem : ∀ n : ℕ, |α * n + y| < x → (n : ℤ) ∈ F := by
    intro n hn
    have e : α * n + y = α * ((n : ℝ) - z) := by simp only [z]; field_simp; ring
    rw [e, abs_mul, ← lt_div_iff₀' hα', abs_lt] at hn
    have h1 : ⌊z - r⌋ < (n : ℤ) := Int.floor_lt.2 (by push_cast; linarith [hn.1])
    have h2 : (n : ℤ) < ⌈z + r⌉ := Int.lt_ceil.2 (by push_cast; linarith [hn.2])
    rw [Finset.mem_Icc]; omega
  let g : ℤ → ℝ≥0∞ := fun m => if m ∈ F then 1 else 0
  have h1 : ∑' n : ℕ, (if |α * n + y| < x then (1 : ℝ≥0∞) else 0) ≤ ∑' m : ℤ, g m := by
    refine le_trans (ENNReal.tsum_le_tsum fun n => ?_)
      (ENNReal.tsum_comp_le_tsum_of_injective Nat.cast_injective g)
    split_ifs with h
    · simp only [g, hmem n h, ite_true, le_refl]
    · exact zero_le
  refine h1.trans ?_
  rw [tsum_eq_sum (s := F) fun m hm => ite_eq_right hm,
    Finset.sum_congr rfl fun m hm => (ite_eq_left hm : g m = 1), Finset.sum_const, nsmul_eq_mul, mul_one,
    Int.card_Icc, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := Int.ceil_lt_add_one (z + r)
  have h3 := Int.lt_floor_add_one (z - r)
  have h4 : 2 * x / |α| = 2 * r := by simp only [r]; ring
  rw [h4]
  have h5 : (((⌈z + r⌉ - 1 + 1 - (⌊z - r⌋ + 1)).toNat : ℤ) : ℝ) ≤ 2 * r + 1 := by
    rw [Int.toNat_eq_max]
    push_cast
    exact max_le (by linarith) (by linarith)
  exact_mod_cast h5

/-- Values of one variable of a linear form which put it into a window. -/
theorem form_count (J : Finset ℕ) (a : ℕ → ℝ) {j₀ : ℕ} (hj : j₀ ∈ J) (ha : a j₀ ≠ 0) (T q η : ℝ)
    (hT : 0 < T) (hη : 0 ≤ η) (v : ℕ → ℕ → ℕ) (h0 : ∀ m, v m j₀ = m)
    (h1 : ∀ m, ∀ j ∈ J, j ≠ j₀ → a j ≠ 0 → v m j = v 0 j) :
    ∑' m : ℕ, (if |∑ j ∈ J, a j * ((v m j : ℝ) / T) - q| < η then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (2 * η * T / |a j₀| + 1) := by
  let y := ∑ j ∈ J.erase j₀, a j * ((v 0 j : ℝ) / T) - q
  have e : ∀ m : ℕ, |∑ j ∈ J, a j * ((v m j : ℝ) / T) - q| < η ↔ |a j₀ * m + T * y| < η * T := by
    intro m
    have e1 : ∑ j ∈ J, a j * ((v m j : ℝ) / T) - q = (a j₀ * m + T * y) / T := by
      rw [← Finset.add_sum_erase _ _ hj, h0]
      have : ∑ j ∈ J.erase j₀, a j * ((v m j : ℝ) / T) = ∑ j ∈ J.erase j₀, a j * ((v 0 j : ℝ) / T) := by
        refine Finset.sum_congr rfl fun j h => ?_
        by_cases hz : a j = 0
        · rw [hz, zero_mul, zero_mul]
        · rw [h1 m j (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h) hz]
      rw [this]; simp only [y]; field_simp; ring
    rw [e1, abs_div, abs_of_pos hT, div_lt_iff₀ hT]
  simp only [e]
  refine (window_count _ (η * T) _ ha (by positivity)).trans (le_of_eq ?_)
  rw [mul_assoc]

/-- A product sum in which one coordinate is confined, given the others. -/
theorem split_sum {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} (i₀ : ι) (E : (ι → A) → Prop)
    (m : ι → A → ℝ≥0∞) (K : ℝ≥0∞)
    (h : ∀ w : ι → A, ∑' v, (if E (Function.update w i₀ v) then m i₀ v else 0) ≤ K) :
    ∑' w : ι → A, (if E w then ∏ i, m i (w i) else 0) ≤ K * ∏ i : {i // i ≠ i₀}, ∑' v, m i.1 v := by
  let e := Equiv.funSplitAt i₀ A
  have h1 : ∀ (v : A) (u : {i // i ≠ i₀} → A), (if E (e.symm (v, u)) then
      ∏ i, m i (e.symm (v, u) i) else 0) =
      (if E (e.symm (v, u)) then m i₀ v else 0) * ∏ i : {i // i ≠ i₀}, m i.1 (u i) := by
    intro v u
    have e0 : e.symm (v, u) i₀ = v := by simp [e]
    have e1 : ∀ i : {i // i ≠ i₀}, e.symm (v, u) i.1 = u i := fun i => by simp [e, i.2]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀, e0]
    simp only [e1]
    split_ifs
    · rfl
    · rw [zero_mul]
  rw [← e.symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  simp only [h1, ENNReal.tsum_mul_right]
  rw [← tsum_pi fun (i : {i // i ≠ i₀}) => m i.1, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun u => mul_le_mul_left ?_ _
  by_cases hA : Nonempty A
  · obtain ⟨v₀⟩ := hA
    refine le_trans (le_of_eq (tsum_congr fun v => ?_)) (h (e.symm (v₀, u)))
    have : Function.update (e.symm (v₀, u)) i₀ v = e.symm (v, u) := by
      funext i
      by_cases hi : i = i₀
      · subst hi; simp [e]
      · simp [e, hi]
    rw [this]
  · have := not_nonempty_iff.1 hA
    simp

theorem pcm_le_one (T : ℝ) (n : ℕ) : S13.positiveCountMass T n ≤ 1 := by
  unfold S13.positiveCountMass
  split_ifs
  · exact zero_le
  · rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    nlinarith [sq_nonneg ((n : ℝ) / T - 1)]

/-- Words of one nuisance sweep with prescribed endpoint and a length in E: at most (bound of the
endpoint law) times (number of lengths). -/
theorem word_window (c : FiniteChartCode) (P : ℝ) (Y : F07.IntVec c.firsts) (i : FreeSweep c)
    (E : ℕ → Prop) (B N : ℝ≥0∞) (hB : ∀ n, E n → ∀ z, S12.endpointLaw n {z} ≤ B)
    (hN : ∑' n : ℕ, (if E n then (1 : ℝ≥0∞) else 0) ≤ N) :
    ∑' w : List S08.RawMove, (if E w.length then P1297.sweepWordMass c P Y i.1 w else 0) ≤ B * N := by
  have e1 : ∀ w : List S08.RawMove, (if E w.length then P1297.sweepWordMass c P Y i.1 w else 0) =
      ∑' n, if E n then (if w.length = n then P1297.sweepWordMass c P Y i.1 w else 0) else 0 := by
    intro w
    rw [tsum_eq_single w.length fun n hn => by simp [Ne.symm hn]]
    simp
  rw [tsum_congr e1, ENNReal.tsum_comm]
  refine le_trans (ENNReal.tsum_le_tsum fun n => ?_)
    ((ENNReal.tsum_mul_left (a := B)).trans_le (mul_le_mul_right hN _))
  split_ifs with hn
  · rw [P1297.sweepWordMass_length_sum raw_law, P1297.sweepScalarMass, ite_eq_right i.2, mul_one]
    exact (mul_le_mul' (pcm_le_one _ _) (hB n hn _)).trans (one_mul _).le
  · simp

end CriticalFK.P1892
