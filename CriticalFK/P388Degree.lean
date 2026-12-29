import CriticalFK.P388Sum
import CriticalFK.P388Growth
import CriticalFK.S19StatementsGeometry

/-! Exponential tail of the root degree, and the logarithmic bound for all degrees. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
open Function (minimalPeriod)
namespace CriticalFK.P388
open ST1 P72

/-- Weighted sums control the probability. -/
theorem measure_le {n : ℕ+} (q : ST1.F n → Prop) (c : ℝ)
    (h : ∑ M : ST1.F n, (if q M then cw M else 0) ≤ c * ∑ M : ST1.F n, cw M) :
    FiniteModel.finiteModelMeasure n {x | q x} ≤ ENNReal.ofReal c := by
  have hZ : (FiniteModel.partitionFunction n : ℝ≥0∞) =
      ENNReal.ofReal (∑ M : ST1.F n, cw M) := by
    unfold cw FiniteModel.partitionFunction
    rw [← Nat.cast_sum, ENNReal.ofReal_natCast]
  have h1 : (∑ x : ST1.F n, (FiniteModel.classWeight x : ℝ≥0∞) • Measure.dirac x) {x | q x} =
      ENNReal.ofReal (∑ M : ST1.F n, (if q M then cw M else 0)) := by
    rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun M _ => ?_
      rw [Measure.smul_apply, Measure.dirac_apply]
      by_cases hq : q M
      · simp [hq, cw]
      · simp [hq]
    · intro M _
      split_ifs
      · exact cw_nonneg M
      · exact le_rfl
  unfold FiniteModel.finiteModelMeasure
  rw [Measure.smul_apply, h1, smul_eq_mul]
  have hW : 0 ≤ ∑ M : ST1.F n, cw M := Finset.sum_nonneg fun M _ => cw_nonneg M
  calc (FiniteModel.partitionFunction n : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (∑ M : ST1.F n, (if q M then cw M else 0))
      ≤ (FiniteModel.partitionFunction n : ℝ≥0∞)⁻¹ *
        (FiniteModel.partitionFunction n * ENNReal.ofReal c) := by
        refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)) _
        rw [mul_comm c, ENNReal.ofReal_mul hW, hZ]
    _ = (FiniteModel.partitionFunction n : ℝ≥0∞)⁻¹ * FiniteModel.partitionFunction n *
        ENNReal.ofReal c := (mul_assoc _ _ _).symm
    _ ≤ 1 * ENNReal.ofReal c := mul_le_mul_left (ENNReal.inv_mul_le_one _) _
    _ = _ := one_mul _

theorem Z_size (n : ℕ) : S03.Z (n + 1) = ∑ M : ST1.F (S19.size n), cw M := by
  unfold S03.Z cw
  rw [dite_eq_left (Nat.succ_pos n)]
  unfold FiniteModel.partitionFunction
  rw [Nat.cast_sum]; rfl

theorem expSum_le (h : S03.E3_1a) : ∀ᶠ n : ℕ in atTop,
    expSum (S19.size n) ≤ 16 * ∑ M : ST1.F (S19.size n), cw M := by
  obtain ⟨n₀, -, H⟩ := Z_growth h
  filter_upwards [eventually_ge_atTop n₀] with n hn
  obtain ⟨h0, h1⟩ := H (n + 1) (by omega)
  have h2 := iterate_bound (fun j => expSum (S19.size (n + j))) (fun j => S03.Z (n + j + 1)) n 2
    h0.le
    (fun j => by
      have := expSum_step (n := S19.size (n + j))
      rwa [← Z_size] at this)
    (fun j => by
      have := h1 j
      rwa [show n + 1 + j = n + j + 1 by ring] at this)
    (fun j => by
      have := expSum_crude (n := S19.size (n + j))
      rwa [← Z_size] at this)
  rwa [← Z_size]

/-- The rate of the tail. -/
def rate : ℝ := Real.log (65 / 64)
theorem rate_pos : 0 < rate := Real.log_pos (by norm_num)

theorem indicator_le (t : ℝ) (d : ℕ) :
    (if t ≤ (d : ℝ) then (1 : ℝ) else 0) ≤ Real.exp (-rate * t) * (65 / 64) ^ d := by
  split_ifs with h
  · have h1 : (65 / 64 : ℝ) ^ d = Real.exp (rate * d) := by
      rw [mul_comm, Real.exp_nat_mul, rate, Real.exp_log (by norm_num)]
    rw [h1, ← Real.exp_add]
    refine Real.one_le_exp ?_
    nlinarith [rate_pos]
  · positivity

theorem tail_sum {n : ℕ+} (h : expSum n ≤ 16 * ∑ M : ST1.F n, cw M) (t : ℝ) :
    ∑ M : ST1.F n, cw M * (if t ≤ (rdeg M : ℝ) then (1 : ℝ) else 0) ≤
      16 * Real.exp (-rate * t) * ∑ M : ST1.F n, cw M := by
  calc ∑ M : ST1.F n, cw M * (if t ≤ (rdeg M : ℝ) then (1 : ℝ) else 0)
      ≤ ∑ M : ST1.F n, Real.exp (-rate * t) * (cw M * (65 / 64) ^ rdeg M) := by
        refine Finset.sum_le_sum fun M _ => ?_
        have := mul_le_mul_of_nonneg_left (indicator_le t (rdeg M)) (cw_nonneg M)
        linarith
    _ = Real.exp (-rate * t) * expSum n := by rw [← Finset.mul_sum]; rfl
    _ ≤ Real.exp (-rate * t) * (16 * ∑ M : ST1.F n, cw M) := by gcongr
    _ = _ := by ring

/-! All vertices and all faces, by rerooting and duality. -/
section
variable {n : ℕ+}

def Bad (t : ℝ) (x : Decorated n) : Prop :=
  ∃ a, t < (minimalPeriod x.1.val a : ℝ) ∨ t < (minimalPeriod (faceRotation x.1.val) a : ℝ)

theorem bad_act (t : ℝ) (p : P72.G n) (x : Decorated n) : Bad t (act p x) ↔ Bad t x := by
  have h0 : ∀ a, p.1 (x.1.val a) = (act p x).1.val (p.1 a) := fun a => (act_rot p x a).symm
  have h1 : ∀ a, minimalPeriod (act p x).1.val (p.1 a) = minimalPeriod x.1.val a :=
    fun a => (conj_period p.1.injective h0 a).symm
  have h2 : ∀ a, minimalPeriod (faceRotation (act p x).1.val) (p.1 a) =
      minimalPeriod (faceRotation x.1.val) a :=
    fun a => (conj_period p.1.injective (face_iso p _ _ h0) a).symm
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := p.1.surjective b
    rw [h1, h2] at hb; exact ⟨a, hb⟩
  · rintro ⟨a, ha⟩
    exact ⟨p.1 a, by rw [h1, h2]; exact ha⟩

def above (t : ℝ) (d : ℕ) : ℝ := if t ≤ (d : ℝ) then 1 else 0
theorem above_nonneg (t : ℝ) (d : ℕ) : 0 ≤ above t d := by unfold above; split_ifs <;> norm_num

def dwt (x : Decorated n) : ℝ := (weight x.1.val x.2 : ℝ)

theorem dwt_act (p : P72.G n) (x : Decorated n) : dwt (act p x) = dwt x := by
  unfold dwt weight; rw [ell_act]

theorem bad_le (t : ℝ) (x : Decorated n) : (if Bad t x then (1 : ℝ) else 0) ≤
    ∑ a : Dart n, (above t (minimalPeriod x.1.val a) +
      above t (minimalPeriod (faceRotation x.1.val) a)) := by
  have h0 : ∀ a ∈ (Finset.univ : Finset (Dart n)), 0 ≤ above t (minimalPeriod x.1.val a) +
      above t (minimalPeriod (faceRotation x.1.val) a) :=
    fun a _ => add_nonneg (above_nonneg _ _) (above_nonneg _ _)
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    refine le_trans ?_ (Finset.single_le_sum h0 (Finset.mem_univ a))
    have n1 := above_nonneg t (minimalPeriod x.1.val a)
    have n2 := above_nonneg t (minimalPeriod (faceRotation x.1.val) a)
    rcases ha with ha | ha
    · have : above t (minimalPeriod x.1.val a) = 1 := ite_eq_left ha.le
      linarith
    · have : above t (minimalPeriod (faceRotation x.1.val) a) = 1 := ite_eq_left ha.le
      linarith
  · exact Finset.sum_nonneg h0

theorem bad_sum (t : ℝ) :
    ∑ M : ST1.F n, cw M * (if Bad t (representative M) then (1 : ℝ) else 0) ≤
      4 * (n : ℕ) * ∑ M : ST1.F n, cw M * above t (rdeg M) := by
  have hG : (0 : ℝ) < Fintype.card (P72.G n) := by exact_mod_cast card_G_pos n
  have e1 := sum_labelled (n := n) (R := ℝ)
    (fun x => dwt x * (if Bad t x then (1 : ℝ) else 0))
    (fun p x => by simp only [dwt_act, bad_act])
  have e2 := sum_labelled (n := n) (R := ℝ)
    (fun x => dwt x * above t (minimalPeriod x.1.val (root n)))
    (fun p x => by
      have h := conj_period p.1.injective (fun a => (act_rot p x a).symm) (root n)
      rw [p.2.1] at h
      simp only [dwt_act, h])
  have e3 : ∑ x : Decorated n, dwt x * (if Bad t x then (1 : ℝ) else 0) ≤
      4 * (n : ℕ) * ∑ x : Decorated n, dwt x * above t (minimalPeriod x.1.val (root n)) := by
    calc ∑ x : Decorated n, dwt x * (if Bad t x then (1 : ℝ) else 0)
        ≤ ∑ x : Decorated n, ∑ a : Dart n, (dwt x * above t (minimalPeriod x.1.val a) +
            dwt x * above t (minimalPeriod (faceRotation x.1.val) a)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          simp only [← mul_add]
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (bad_le t x) (Nat.cast_nonneg _)
      _ = ∑ a : Dart n, 2 *
            ∑ x : Decorated n, dwt x * above t (minimalPeriod x.1.val (root n)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_add_distrib]
          unfold dwt
          rw [sum_dual (above t) a, sum_reroot (above t) a]; ring
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have : (Fintype.card (Dart n) : ℝ) = 2 * (n : ℕ) := by simp [Dart, mul_comm]
          rw [this]; ring
  rw [e1, e2] at e3
  have e4 : (Fintype.card (P72.G n) : ℝ) *
      ∑ M : ST1.F n, cw M * (if Bad t (representative M) then (1 : ℝ) else 0) ≤
      (Fintype.card (P72.G n) : ℝ) *
        (4 * (n : ℕ) * ∑ M : ST1.F n, cw M * above t (rdeg M)) := by
    refine le_trans e3 (le_of_eq ?_)
    change 4 * ((n : ℕ) : ℝ) * ((Fintype.card (P72.G n) : ℝ) *
      ∑ M : ST1.F n, cw M * above t (rdeg M)) = _
    ring
  exact le_of_mul_le_mul_left e4 hG

theorem bad_of_not (x : ST1.F n) (t : ℝ) (h : ¬ S19.DegreeBound x t) :
    Bad t (representative x) := by
  by_contra hb
  apply h
  intro a
  rw [degree_eq, degree_eq]
  exact ⟨not_lt.1 fun h1 => hb ⟨a, Or.inl h1⟩, not_lt.1 fun h1 => hb ⟨a, Or.inr h1⟩⟩
end

theorem mul_ite_one {n : ℕ+} (M : ST1.F n) (p : Prop) :
    cw M * (if p then (1 : ℝ) else 0) = if p then cw M else 0 := by
  by_cases h : p <;> simp [h]

/-- U10.7-degree from the partition asymptotic (3.1). -/
theorem U10_7_degree_of (h : S03.E3_1a) : CriticalFK.S19.U10_7_degree := by
  have hE := expSum_le h
  refine ⟨⟨rate, 16, rate_pos, by norm_num, ?_⟩, 2 / rate, div_pos two_pos rate_pos, ?_⟩
  · filter_upwards [hE] with n hn d _ _
    refine measure_le _ _ ?_
    refine le_trans (le_of_eq ?_) (tail_sum hn d)
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [mul_ite_one, degree_eq]
    by_cases hd : d ≤ rdeg M
    · rw [ite_eq_left (Nat.cast_le.2 hd)]; exact ite_eq_left hd
    · rw [ite_eq_right (fun h => hd (Nat.cast_le.1 h))]; exact ite_eq_right hd
  · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (64 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 64)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hE] with n hn
    set t : ℝ := 2 / rate * Real.log (n + 1 : ℝ) with ht
    have hsub : {x : ST1.F (S19.size n) | ¬ S19.DegreeBound x t} ⊆
        {x | Bad t (representative x)} := fun x hx => bad_of_not x t hx
    refine (measure_mono hsub).trans (measure_le _ _ ?_)
    have hn0 : (0 : ℝ) < n + 1 := by positivity
    have hexp : Real.exp (-rate * t) = 1 / ((n : ℝ) + 1) ^ 2 := by
      have e : -rate * t = -(((2 : ℕ) : ℝ) * Real.log (n + 1 : ℝ)) := by
        rw [ht]; push_cast; field_simp [rate_pos.ne']
      rw [e, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn0, one_div]
    have h1 := (bad_sum (n := S19.size n) t).trans
      (mul_le_mul_of_nonneg_left (tail_sum hn t) (by positivity))
    simp only [mul_ite_one] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hexp]
    have hs : ((S19.size n : ℕ) : ℝ) = n + 1 := by
      change ((n + 1 : ℕ) : ℝ) = _; push_cast; rfl
    rw [hs]; field_simp; ring

#print axioms U10_7_degree_of
end CriticalFK.P388
