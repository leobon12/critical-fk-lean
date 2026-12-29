import CriticalFK.P388Volume
import CriticalFK.P445
import CriticalFK.P1161Bound
import CriticalFK.P1782

/-! P1906: in the map with exactly n edges the perimeters of the two disks are rarely outside of a window around the unit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open S03 S48 I01

theorem sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 8 * Real.exp (x / 2) := by
  have := Real.quadratic_le_exp_of_nonneg (x := x / 2) (by positivity)
  nlinarith

theorem volume_le_one (k : ℕ) (j : ℤ) : volumeMass k j ≤ 1 := by
  have h := P388.atom_measure k j
  have h1 : S03.criticalDisk k {D | (diskVolume D : ℤ) = j} ≤ 1 := (measure_mono (subset_univ _)).trans (P388.critical_univ_le k)
  rw [h] at h1
  exact ENNReal.ofReal_le_one.1 h1

/-- The volume unit of a disk against the number of edges. -/
theorem unit_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) : (n : ℝ) * v k ≤ 3 * (B n / k) ^ 2 + 4 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl : 0 ≤ Real.log k := Real.log_nonneg hk1
  unfold v
  rcases le_or_gt k n with h | h
  · have h1 : Real.log k ≤ Real.log n := Real.log_le_log hk0 (by exact_mod_cast h)
    have h2 : Real.log k ^ 2 ≤ Real.log n ^ 2 := pow_le_pow_left₀ hl h1 2
    have h3 : (n : ℝ) * Real.log n ^ 2 ≤ 3 * B n ^ 2 := by
      have e : B n ^ 2 = 4 / Real.pi ^ 2 * (n * Real.log n ^ 2) := by
        unfold B; rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hn0.le]; ring
      have hp : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
      have h4 : 1 ≤ 3 * (4 / Real.pi ^ 2) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
      rw [e]; nlinarith [mul_nonneg hn0.le (sq_nonneg (Real.log n))]
    have h5 : (n : ℝ) * (Real.log k ^ 2 / (k : ℝ) ^ 2) ≤ 3 * (B n / k) ^ 2 := by
      rw [div_pow, ← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left h2 hn0.le).trans h3) (by positivity)
    linarith
  · have h1 : Real.log k ≤ 2 * √k := by
      have h2 : Real.log k = 2 * Real.log (√k) := by rw [Real.log_sqrt hk0.le]; ring
      have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hk0)
      linarith
    have h2 : Real.log k ^ 2 ≤ 4 * k := by
      have := pow_le_pow_left₀ hl h1 2
      rwa [mul_pow, Real.sq_sqrt hk0.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
    have h3 : (n : ℝ) ≤ k := by exact_mod_cast h.le
    have h4 : (n : ℝ) * (Real.log k ^ 2 / (k : ℝ) ^ 2) ≤ 4 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul h3 h2 (by positivity) hk0.le]
    nlinarith [sq_nonneg (B n / k)]

/-- **Volumes of a disk of any perimeter**, up to the weight of a small perimeter. -/
theorem volume_bound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ j : ℤ,
    (n : ℝ) * volumeMass k j ≤ K * Real.exp (B n / k / 2) := by
  obtain ⟨N, hN, h⟩ := P388.atom_le P445.E3_8_proved
  refine ⟨168 + 8 * (N : ℝ) ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ)] with n hn hlog k hk j
  have hB := (P70.units_positive n hn).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set x := B n / k with hx
  have hx0 : 0 < x := by positivity
  have h1 := sq_le_exp hx0.le
  have h2 : 1 ≤ Real.exp (x / 2) := Real.one_le_exp (by positivity)
  rcases le_or_gt N k with hNk | hNk
  · have h3 := h k hNk j
    have h4 := unit_le hn hk
    have h5 : (n : ℝ) * volumeMass k j ≤ 6 * (n * v k) := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) (Real.exp_pos (x / 2)).le]
  · have h3 : (n : ℝ) ≤ B n ^ 2 := by
      have e : B n ^ 2 = 4 / Real.pi ^ 2 * (n * Real.log n ^ 2) := by
        unfold B; rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hn0.le]; ring
      have hlog : (2 : ℝ) ≤ Real.log n := hlog
      have hp : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
      have h4 : (1 : ℝ) / 4 ≤ 4 / Real.pi ^ 2 := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have h6 : (4 : ℝ) ≤ Real.log n ^ 2 := by nlinarith
      rw [e]
      calc (n : ℝ) = 1 / 4 * (n * 4) := by ring
        _ ≤ _ := mul_le_mul h4 (mul_le_mul_of_nonneg_left h6 hn0.le) (by positivity) (by positivity)
    have h4 : B n ^ 2 = k ^ 2 * x ^ 2 := by rw [hx]; field_simp
    have h5 : (k : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hk0.le (by exact_mod_cast hNk.le) 2
    calc (n : ℝ) * volumeMass k j ≤ n * 1 := mul_le_mul_of_nonneg_left (volume_le_one k j) hn0.le
      _ ≤ k ^ 2 * x ^ 2 := by rw [mul_one, ← h4]; exact h3
      _ ≤ N ^ 2 * (8 * Real.exp (x / 2)) := mul_le_mul h5 h1 (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [Real.exp_pos (x / 2)]

/-- The first perimeter lies outside of the window. -/
def Out (m P : ℝ) (k : ℕ) : Prop := ¬ (m⁻¹ ≤ k / P ∧ k / P ≤ m)

theorem weight_out {m P : ℝ} (hm : 1 < m) (hP : 0 < P) {k : ℕ} (hk : 1 ≤ k) (h : Out m P k) :
    perimeterDensity P k * Real.exp (P / k / 2) ≤ Real.exp (-m / 2) * (Real.exp (-(k : ℝ) / (2 * P)) / P) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [perimeterDensity, ite_eq_left ⟨hP, hk⟩, div_mul_eq_mul_div, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hP.le
  have e : -(k : ℝ) / (2 * P) = -(k / P) / 2 := by field_simp
  have h1 : 0 < (k : ℝ) / P := by positivity
  have h2 : 0 < P / (k : ℝ) := by positivity
  rw [e]
  have h3 : m < k / P ∨ m < P / k := by
    rcases not_and_or.1 h with h | h
    · right
      rw [not_le, lt_inv_comm₀ h1 (by linarith), inv_div] at h; exact h
    · left; exact not_le.1 h
  rcases h3 with h3 | h3 <;> linarith

theorem geometric {P : ℝ} (hP : 1 ≤ P) : ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(k : ℝ) / (2 * P)) / P) ≤ 3 := by
  have h0 : 0 < P := by linarith
  have hx : Real.exp (-1 / (2 * P)) < 1 := by
    rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
  have hs : HasSum (fun k : ℕ => Real.exp (-(k:ℝ) / (2 * P)) / P) ((1 - Real.exp (-1 / (2 * P)))⁻¹ / P) := by
    refine ((hasSum_geometric_of_lt_one (Real.exp_pos _).le hx).div_const P).congr_fun fun k => ?_
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable, hs.tsum_eq]
  refine (ENNReal.ofReal_le_ofReal (q := 3) ?_).trans (by norm_num)
  have h1 : Real.exp (-1 / (2 * P)) * (1 + 1 / (2 * P)) ≤ 1 := by
    have h2 := Real.add_one_le_exp (1 / (2 * P))
    calc _ ≤ Real.exp (-1 / (2 * P)) * Real.exp (1 / (2 * P)) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show -1 / (2 * P) + 1 / (2 * P) = 0 by ring, Real.exp_zero]
  have h3 : 0 < 1 - Real.exp (-1 / (2 * P)) := by linarith
  rw [div_le_iff₀ h0, inv_le_iff_one_le_mul₀ h3]
  have h4 : Real.exp (-1 / (2 * P)) * (2 * P + 1) ≤ 2 * P := by
    calc _ = Real.exp (-1 / (2 * P)) * (1 + 1 / (2 * P)) * (2 * P) := by field_simp
      _ ≤ 1 * (2 * P) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = _ := one_mul _
  nlinarith

/-- The two disks fill the ring, integrated over the second one. -/
theorem fill_mass (n k l : ℕ) {c : ℝ} (hc : ∀ j, volumeMass k j ≤ c) : ringFillings k l {q | q.2 ∈ volumeConstraint n k l} ≤ ENNReal.ofReal c := by
  have p1 : IsProbabilityMeasure (ringWordLaw k l) := (P660.ring_law.2.2.2 k l).1
  have p2 : IsProbabilityMeasure (criticalDisk l) := inferInstance
  have h := P388.second_le n k l c hc fun _ => 1
  simp only [lintegral_const, one_mul, measure_univ, mul_one] at h
  have e : {q : RingWord k l × (Disk k × Disk l) | q.2 ∈ volumeConstraint n k l} = univ ×ˢ volumeConstraint n k l := by ext q; simp
  rw [e, ringFillings, Measure.prod_prod, measure_univ, one_mul]
  rwa [constrainedPair, Measure.restrict_apply_univ] at h

/-- **The weight of the perimeters outside of a window**, uniformly in the number of edges. -/
theorem code_out : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℝ, 1 < m →
    (n : ℝ≥0∞) * mixedCode (B n) {c | c.2.2 ∈ volumeConstraint n c.1.1 c.1.2 ∧ Out m (B n) c.1.1} ≤ C * ENNReal.ofReal (Real.exp (-m / 2)) := by
  obtain ⟨K, hK, h⟩ := volume_bound
  have he : 0 < Real.exp (-3) / 2 := by positivity
  refine ⟨(ENNReal.ofReal (Real.exp (-3) / 2))⁻¹ * (ENNReal.ofReal K * (3 * 2)),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 he).ne') (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) (by simp))), ?_⟩
  filter_upwards [h, P70.B_tendsto.eventually_ge_atTop 1, P70.B_tendsto.eventually P1161.window_lower, eventually_ge_atTop 1] with n h hB hw hn m hm
  have hP : 0 < B n := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set P := B n
  rw [mixedCode, S09.normalizedFinite, Measure.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc]
  refine mul_le_mul' (ENNReal.inv_le_inv.2 (hw.trans ?_)) ?_
  · rw [Measure.sum_apply _ .univ]
    refine ENNReal.tsum_le_tsum fun p => ?_
    split_ifs with h1 h2 h2
    · have := P660.ring_prob p.1 p.2
      rw [Measure.smul_apply, Measure.map_apply .of_discrete .univ, preimage_univ, measure_univ, smul_eq_mul, mul_one]
    · exact absurd ⟨by exact_mod_cast hP.trans_le h1.1.1, h1.2⟩ h2
    · exact zero_le
    · exact zero_le
  rw [Measure.sum_apply _ .of_discrete, ← ENNReal.tsum_mul_left]
  calc _ ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal K * (ENNReal.ofReal (Real.exp (-m / 2)) * ENNReal.ofReal (Real.exp (-(p.1 : ℝ) / (2 * P)) / P)) *
        ENNReal.ofReal (ringKernel p.1 p.2) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        split_ifs with hp
        swap
        · simp
        rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply .of_discrete .of_discrete]
        by_cases ho : Out m P p.1
        swap
        · rw [show (Sigma.mk p : _ → P191.CutCode) ⁻¹' {c | c.2.2 ∈ volumeConstraint n c.1.1 c.1.2 ∧ Out m P c.1.1} = ∅ from
            eq_empty_of_forall_notMem fun q hq => ho hq.2, measure_empty, mul_zero, mul_zero]
          exact zero_le
        have h1 := fill_mass n p.1 p.2 (c := K * Real.exp (P / p.1 / 2) / n) fun j => by
          rw [le_div_iff₀ hn0, mul_comm]; exact h p.1 hp.1 j
        have h2 := weight_out hm hP hp.1 ho
        have hr : 0 ≤ ringKernel p.1 p.2 := by unfold ringKernel; positivity
        refine (mul_le_mul_right (mul_le_mul_right ((measure_mono fun q hq => hq.1).trans h1) _) _).trans ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by have := P659.density_nonneg P p.1; positivity), ← ENNReal.ofReal_mul hn0.le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ = K * (perimeterDensity P p.1 * Real.exp (P / p.1 / 2)) * ringKernel p.1 p.2 := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK.le) hr
    _ = ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-m / 2)) * ((∑' k : ℕ, ENNReal.ofReal (Real.exp (-(k : ℝ) / (2 * P)) / P)) * 2) := by
        rw [ENNReal.tsum_prod']
        simp_rw [ENNReal.tsum_mul_left, P659.ring_mass]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        ring
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-m / 2)) * (3 * 2) := mul_le_mul_right (mul_le_mul_left (geometric hB) 2) _
    _ = _ := by ring

end CriticalFK.P1906
#print axioms CriticalFK.P1906.code_out
