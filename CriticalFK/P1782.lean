import CriticalFK.P1782Volume
import CriticalFK.P1782Scale
import CriticalFK.P1335Plan

/-! P1782: `P1335.Gap6`, the weight behind a ring, uniformly in the perimeter in front. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1782
open P1335

/-- The volumes of size one in the unit of `P`. -/
abbrev good (v₀ R₁ P : ℝ) : Set ℤ := {j : ℤ | v₀ * unit P ≤ j ∧ (j : ℝ) ≤ R₁ * unit P}

variable {δ : ℝ}

theorem volume_good (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ v₀ R₁ : ℝ, 0 < v₀ ∧ ∀ᶠ P : ℝ in atTop, ∀ l : ℕ, δ * P / 2 ≤ l →
    (l : ℝ) ≤ 2 * P / δ → ENNReal.ofReal (1 / 2) ≤ S03.volumeLaw l (good v₀ R₁ P) := by
  obtain ⟨a, A, ha, hA, h⟩ := middle
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  refine ⟨a * (δ ^ 2 / 16), A * (16 / δ ^ 2), by positivity, ?_⟩
  filter_upwards [big hδ, eventually_ge_atTop (2 * K / δ)] with P hP hPK l h1 h2
  have h3 : K ≤ l := by
    rw [div_le_iff₀ hδ] at hPK
    have : (K : ℝ) ≤ l := by linarith
    exact_mod_cast this
  refine (hK l h3).trans ?_
  rw [volume_apply]
  refine measure_mono fun D ⟨h4, h5⟩ => ?_
  obtain ⟨h6, h7⟩ := v_bounds hδ hδ1 hP h1 h2
  have hu : 0 < unit P := by have := hP.log_pos; have := hP.one; unfold P1335.unit; positivity
  have hv : 0 < S03.v l := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h6) hu.le
  have hD : (0 : ℝ) ≤ S03.diskVolume D := Nat.cast_nonneg _
  change a * (δ ^ 2 / 16) * unit P ≤ ((S03.diskVolume D : ℤ) : ℝ) ∧ ((S03.diskVolume D : ℤ) : ℝ) ≤ A * (16 / δ ^ 2) * unit P
  rw [Int.cast_natCast]
  constructor
  · refine le_of_mul_le_mul_left ?_ hv
    calc S03.v l * (a * (δ ^ 2 / 16) * unit P) = a * (δ ^ 2 / 16) * (S03.v l * unit P) := by ring
      _ ≤ a * (δ ^ 2 / 16) * (16 / δ ^ 2) := by gcongr
      _ = a := by field_simp
      _ ≤ _ := h4
  · refine le_of_mul_le_mul_left ?_ hv
    calc S03.v l * S03.diskVolume D ≤ A := h5
      _ = A * (16 / δ ^ 2) * (δ ^ 2 / 16) := by field_simp
      _ ≤ A * (16 / δ ^ 2) * (S03.v l * unit P) := by gcongr
      _ = _ := by ring

theorem volume_small (hδ : 0 < δ) (hδ1 : δ ≤ 1) {e : ℝ} (he : 0 < e) : ∃ v : ℝ, 0 < v ∧ ∀ᶠ P : ℝ in atTop, ∀ l : ℕ, δ * P / 2 ≤ l →
    (l : ℝ) ≤ 2 * P / δ → S03.volumeLaw l {j | (j : ℝ) < v * unit P} ≤ ENNReal.ofReal e := by
  obtain ⟨a, ha, h⟩ := small_tail he
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  refine ⟨a * (δ ^ 2 / 16), by positivity, ?_⟩
  filter_upwards [big hδ, eventually_ge_atTop (2 * K / δ)] with P hP hPK l h1 h2
  have h3 : K ≤ l := by
    rw [div_le_iff₀ hδ] at hPK
    have : (K : ℝ) ≤ l := by linarith
    exact_mod_cast this
  refine le_trans ?_ (hK l h3)
  rw [volume_apply]
  refine measure_mono fun D h4 => ?_
  obtain ⟨h6, h7⟩ := v_bounds hδ hδ1 hP h1 h2
  have hu : 0 < unit P := by have := hP.log_pos; have := hP.one; unfold P1335.unit; positivity
  have hv : 0 < S03.v l := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h6) hu.le
  change ((S03.diskVolume D : ℤ) : ℝ) < a * (δ ^ 2 / 16) * unit P at h4
  rw [Int.cast_natCast] at h4
  change S03.v l * S03.diskVolume D < a
  calc S03.v l * S03.diskVolume D < S03.v l * (a * (δ ^ 2 / 16) * unit P) := mul_lt_mul_of_pos_left h4 hv
    _ = a * (δ ^ 2 / 16) * (S03.v l * unit P) := by ring
    _ ≤ a * (δ ^ 2 / 16) * (16 / δ ^ 2) := by gcongr
    _ = a := by field_simp

/-- Half of the mass of the kernel lies in the central window. -/
theorem kernel_central : ∀ᶠ k : ℕ in atTop, ∀ S : Finset ℕ, (∀ l, S03.centralWindow k l → l ∈ S) →
    1 ≤ ∑ l ∈ S.filter (S03.centralWindow k), ENNReal.ofReal (S03.ringKernel k l) := by
  obtain ⟨c, C, K, hc, hC, h⟩ := P660.ring_conc.2.2.1
  have ht : Tendsto (fun k : ℕ => C * Real.exp (-c * Real.sqrt k)) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C (Real.tendsto_exp_atBot.comp ?_)
    exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (neg_neg_of_pos hc)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop K, ht.eventually_le_const zero_lt_one] with k hk h1 S hS
  have h2 : (2 : ℝ≥0∞) ≤ (∑ l ∈ S.filter (S03.centralWindow k), ENNReal.ofReal (S03.ringKernel k l)) + 1 := by
    calc (2 : ℝ≥0∞) = ∑' l, ENNReal.ofReal (S03.ringKernel k l) := (P659.ring_mass k).symm
      _ = ∑' l, ((if S03.centralWindow k l then ENNReal.ofReal (S03.ringKernel k l) else 0) +
            if ¬ S03.centralWindow k l then ENNReal.ofReal (S03.ringKernel k l) else 0) :=
          tsum_congr fun l => by by_cases q : S03.centralWindow k l <;> simp [q]
      _ = _ := ENNReal.tsum_add
      _ ≤ _ := by
          refine add_le_add (le_of_eq ?_) ((h k hk).trans (ENNReal.ofReal_le_one.2 h1))
          rw [Finset.sum_filter]
          exact tsum_eq_sum fun l hl => ite_eq_right fun q => hl (hS l q)
  rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num] at h2
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 h2

theorem central_half {k l : ℕ} (hk : 16 ≤ k) (h : S03.centralWindow k l) : (k : ℝ) / 2 ≤ l ∧ (l : ℝ) ≤ 2 * k := by
  have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h1 : (k : ℝ) ^ (3 / 4 : ℝ) ≤ k / 2 := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
      calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) hk' (by norm_num)
    have h3 : (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) = k := by
      rw [← Real.rpow_add hk0]; norm_num
    have h4 : 0 < (k : ℝ) ^ (3 / 4 : ℝ) := by positivity
    nlinarith
  have h5 := abs_le.1 (h.trans h1)
  constructor <;> linarith [h5.1, h5.2]

theorem weight_eq (k l : ℕ) : ringWeight k l = ENNReal.ofReal (S03.ringKernel k l) * ENNReal.ofReal (S03.f l / (k + l : ℕ)) := by
  rw [ringWeight, mul_div_assoc, ENNReal.ofReal_mul (P85.ringKernel_nonneg k l)]

/-- The mass of the good volumes. -/
theorem good_lower (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ v₀ R₁ c : ℝ, 0 < v₀ ∧ 0 < c ∧ ∀ᶠ P : ℝ in atTop, ∀ k : ℕ, δ * P ≤ k → (k : ℝ) ≤ P / δ →
    ENNReal.ofReal (c * size P) ≤ ∑ l ∈ Finset.range (⌊2 * P / δ⌋₊ + 1), farMass k l (good v₀ R₁ P) := by
  obtain ⟨v₀, R₁, hv, hg⟩ := volume_good hδ hδ1
  obtain ⟨c, hc, hw⟩ := weight_lower hδ hδ1
  obtain ⟨K, hK⟩ := eventually_atTop.1 kernel_central
  refine ⟨v₀, R₁, c / 2, hv, by positivity, ?_⟩
  filter_upwards [big hδ, hg, eventually_ge_atTop (K / δ), eventually_ge_atTop (16 / δ)] with P hP hg h1 h2 k hk hk'
  rw [div_le_iff₀ hδ] at h1 h2
  have hP0 : 0 < P := by linarith [hP.one]
  have hs := hP.size_pos
  have k1 : K ≤ k := by have : (K : ℝ) ≤ k := by linarith
                        exact_mod_cast this
  have k2 : 16 ≤ k := by have : (16 : ℝ) ≤ k := by linarith
                         exact_mod_cast this
  have win : ∀ l, S03.centralWindow k l → δ * P / 2 ≤ l ∧ (l : ℝ) ≤ 2 * P / δ := fun l hl => by
    obtain ⟨h3, h4⟩ := central_half k2 hl
    refine ⟨by linarith, h4.trans ?_⟩
    rw [mul_div_assoc]; linarith
  have h5 := hK k k1 (Finset.range (⌊2 * P / δ⌋₊ + 1)) fun l hl =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (win l hl).2))
  calc ENNReal.ofReal (c / 2 * size P) = 1 * ENNReal.ofReal (c / 2 * size P) := (one_mul _).symm
    _ ≤ (∑ l ∈ (Finset.range (⌊2 * P / δ⌋₊ + 1)).filter (S03.centralWindow k), ENNReal.ofReal (S03.ringKernel k l)) *
          ENNReal.ofReal (c / 2 * size P) := by gcongr
    _ = ∑ l ∈ (Finset.range (⌊2 * P / δ⌋₊ + 1)).filter (S03.centralWindow k), ENNReal.ofReal (S03.ringKernel k l) *
          ENNReal.ofReal (c / 2 * size P) := Finset.sum_mul _ _ _
    _ ≤ ∑ l ∈ (Finset.range (⌊2 * P / δ⌋₊ + 1)).filter (S03.centralWindow k), farMass k l (good v₀ R₁ P) := by
        refine Finset.sum_le_sum fun l hl => ?_
        obtain ⟨h6, h7⟩ := win l (Finset.mem_filter.1 hl).2
        rw [farMass, weight_eq, mul_assoc]
        refine mul_le_mul' le_rfl ?_
        calc ENNReal.ofReal (c / 2 * size P) = ENNReal.ofReal (c * size P) * ENNReal.ofReal (1 / 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (hw P hP k l hk' h6 h7)) (hg l h6 h7)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem Gap6_of : CriticalFK.P1335.Gap6 := by
  intro δ hδ hδ1
  obtain ⟨v₀, R₁, c, hv, hc, hg⟩ := good_lower hδ hδ1
  obtain ⟨C, hC, hw⟩ := weight_upper hδ hδ1
  refine ⟨v₀, R₁, hv, fun η hη => ?_⟩
  obtain ⟨v, hv', hs⟩ := volume_small hδ hδ1 (e := η * c / (2 * C)) (by positivity)
  refine ⟨v, hv', ?_⟩
  filter_upwards [big hδ, hg, hs, eventually_ge_atTop ((C / (η * c)) ^ 2 / δ)] with P hP hg hs hbig k hk hk'
  have hP0 : 0 < P := by linarith [hP.one]
  have hz := hP.size_pos
  have hg := hg k hk hk'
  constructor
  · intro l hl hl'
    refine le_trans ?_ (mul_le_mul' le_rfl hg)
    rw [← ENNReal.ofReal_mul hη.le, ringWeight, mul_div_assoc]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : C / (η * c) ≤ Real.sqrt (k + l + 1) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_le_iff₀ hδ] at hbig
      linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    have h2 : S03.ringKernel k l ≤ η * c / C := by
      refine (kernel_le k l).trans ?_
      calc 1 / Real.sqrt (k + l + 1) ≤ 1 / (C / (η * c)) := one_div_le_one_div_of_le (by positivity) h1
        _ = _ := by field_simp
    calc S03.ringKernel k l * (S03.f l / (k + l : ℕ)) ≤ S03.ringKernel k l * (C * size P) :=
          mul_le_mul_of_nonneg_left (hw P hP k l hk hl hl') (P85.ringKernel_nonneg k l)
      _ ≤ η * c / C * (C * size P) := by gcongr
      _ = _ := by field_simp
  · refine le_trans ?_ (mul_le_mul' le_rfl hg)
    calc _ ≤ ∑ l ∈ (Finset.range (⌊P / δ⌋₊ + 1)).filter (fun l => δ * P ≤ (l : ℕ)), ENNReal.ofReal (S03.ringKernel k l) *
          ENNReal.ofReal (C * size P * (η * c / (2 * C))) := by
          refine Finset.sum_le_sum fun l hl => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
          have h3 : (l : ℝ) ≤ P / δ := (Nat.le_floor_iff (by positivity)).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 h1))
          have h4 : P / δ ≤ 2 * P / δ := by gcongr; linarith
          rw [farMass, weight_eq, mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ C * size P)]
          exact mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (hw P hP k l hk h2 h3)) (hs l (by nlinarith) (h3.trans h4)))
      _ = (∑ l ∈ (Finset.range (⌊P / δ⌋₊ + 1)).filter (fun l => δ * P ≤ (l : ℕ)), ENNReal.ofReal (S03.ringKernel k l)) *
          ENNReal.ofReal (C * size P * (η * c / (2 * C))) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * ENNReal.ofReal (C * size P * (η * c / (2 * C))) :=
          mul_le_mul' ((ENNReal.sum_le_tsum _).trans (P659.ring_mass k).le) le_rfl
      _ = _ := by
          rw [← ENNReal.ofReal_mul hη.le, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; field_simp

end CriticalFK.P1782

#print axioms CriticalFK.P1782.Gap6_of
