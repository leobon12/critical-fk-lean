import CriticalFK.P1594Step
import CriticalFK.P1596
import CriticalFK.P1335Central

/-! P1594: the runs of the central ring. The first run and the discrepancies of the slices are tight. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1594
open I01 S03 S48 P659 P1596

/-- The probability of the runs of the central ring. -/
theorem runs_mass {P : ℝ} (hP : 0 < P) (r : List ℕ) :
    pairLaw P {x | P1302.centralRuns x = r} ≤ (codeIntensity P univ)⁻¹ * P1302.ringMass P r := by
  have hr : U3_ring := P660.ring_law
  have hb : ∀ᵐ x ∂pairLaw P, x.2.2.2 = false ∧ 0 < palmBlue x := by
    apply Measure.ae_smul_measure
    apply (ae_withDensity_iff (palmWeight_measurable P)).mpr
    exact Filter.Eventually.of_forall fun x hx => ⟨(weight_support hx).1, (weight_support hx).2.1⟩
  by_cases hk : 0 < r.length
  · have h1 := code_mass hP (l := r.sum) hk r (F := fun _ => univ) fun _ => .univ
    have h2 : pairLaw P {x | P1302.centralRuns x = r} ≤
        ((mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw)) (codeSet r.length r.sum r fun _ => univ) := by
      have p1 : IsProbabilityMeasure seedsLaw := seeds_probability
      have e : codeSet r.length r.sum r (fun _ => univ) =
          {c : P191.CutCode | c.1 = (r.length, r.sum) ∧ wordRuns c.2.1 = r} ×ˢ univ := by
        ext ⟨c, U⟩; simp [codeSet]
      rw [e, Measure.prod_prod, measure_univ, mul_one, ← pairLaw_readCode hr P,
        Measure.map_apply readCode_measurable .of_discrete]
      refine measure_mono_ae ?_
      filter_upwards [hb] with x hx hxr
      obtain ⟨h3, h4⟩ := central_runs hr x hx.1
      have hxr : P1302.centralRuns x = r := hxr
      rw [hxr] at h3
      refine ⟨?_, h3.symm⟩
      have h5 := runs_length (readCode x).2.1
      have h6 := runs_sum (readCode x).2.1 (by rw [h4]; exact hx.2)
      rw [← h3] at h5 h6
      exact Prod.ext h5.symm h6.symm
    refine h2.trans (h1.trans ?_)
    have p1 : ∀ n, fanLaw n univ = 1 := fun n => by
      have : IsProbabilityMeasure (fanLaw n) := by unfold fanLaw; infer_instance
      exact measure_univ
    rw [p1, p1, P1302.ringMass, mul_one, mul_one, mul_assoc]
  · refine le_of_eq_of_le (measure_eq_zero_iff_ae_notMem.2 ?_) zero_le
    filter_upwards [hb] with x hx hxr
    have hxr : P1302.centralRuns x = r := hxr
    rw [← hxr] at hk
    simp [P1302.centralRuns] at hk
    omega

theorem set_mass {P : ℝ} (hP : 0 < P) (A : Set (List ℕ)) :
    pairLaw P {x | P1302.centralRuns x ∈ A} ≤ (codeIntensity P univ)⁻¹ *
      ∑' k, ENNReal.ofReal (perimeterDensity P k) * P161.lenSum k fun r => if r ∈ A then
        ((r.headD 0 : ℕ) + 1 : ℝ≥0∞) * (1 / 2) ^ (k + r.sum) else 0 := by
  have h1 : pairLaw P {x | P1302.centralRuns x ∈ A} ≤ ∑' r : A, pairLaw P {x | P1302.centralRuns x = r} := by
    refine (measure_mono (t := ⋃ r : A, {x | P1302.centralRuns x = r}) fun x hx => mem_iUnion.2 ⟨⟨_, hx⟩, rfl⟩).trans ?_
    exact measure_iUnion_le _
  refine h1.trans ((ENNReal.tsum_le_tsum fun r : A => runs_mass hP r.1).trans ?_)
  rw [ENNReal.tsum_mul_left]
  gcongr
  rw [tsum_subtype A (P1302.ringMass P), ← P163.tsum_by_length]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← P161.lenSum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases hr : r.length = k
  · subst hr
    by_cases hA : r ∈ A
    · simp only [ite_true, hA, indicator_of_mem]
      rw [P1302.ringMass, P1298.geometric_product, mul_assoc]
    · simp only [ite_true, hA, ite_false, not_false_eq_true, indicator_of_notMem, mul_zero, le_refl]
  · simp [hr]

/-- The second moment of the first run. -/
theorem head_square {k : ℕ} (hk : 0 < k) :
    (P161.lenSum k fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * ((r.headD 0 : ℕ) + 1 : ℝ≥0∞) ^ 2) ≤ 8 := by
  obtain ⟨c, rfl⟩ : ∃ c, k = 0 + (1 + c) := ⟨k - 1, by omega⟩
  have h := slice_law 0 1 c fun v => ((v.headD 0 : ℕ) + 1 : ℝ≥0∞) ^ 2
  have e : (P161.lenSum (0 + (1 + c)) fun r => (1 / 2 : ℝ≥0∞) ^ (0 + (1 + c) + r.sum) * ((r.headD 0 : ℕ) + 1 : ℝ≥0∞) ^ 2) =
      P161.lenSum (0 + (1 + c)) fun r => (1 / 2 : ℝ≥0∞) ^ (0 + (1 + c) + r.sum) *
        ((((r.drop 0).take 1).headD 0 : ℕ) + 1 : ℝ≥0∞) ^ 2 := by
    refine P161.lenSum_congr fun r _ => ?_
    cases r <;> simp
  rw [e, h]
  have h2 : (P161.lenSum 1 fun v => (1 / 2 : ℝ≥0∞) ^ (1 + v.sum) * ((v.headD 0 : ℕ) + 1 : ℝ≥0∞) ^ 2) ≤
      P161.lenSum 1 fun v => 2 * ((1 / 2 : ℝ≥0∞) ^ (1 + v.sum) * (v.sum : ℝ≥0∞) ^ 2) + 2 * (1 / 2 : ℝ≥0∞) ^ (1 + v.sum) := by
    refine P161.lenSum_mono fun v hv => ?_
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hv
    simp only [List.headD_cons, List.sum_cons, List.sum_nil, add_zero]
    have h3 : ((a : ℝ≥0∞) + 1) ^ 2 ≤ 2 * (a : ℝ≥0∞) ^ 2 + 2 := by
      exact_mod_cast (show (a + 1) ^ 2 ≤ 2 * a ^ 2 + 2 by nlinarith [sq_nonneg ((a : ℤ) - 1), two_mul_le_add_sq (a : ℤ) 1, two_mul_le_add_sq a 1])
    calc _ ≤ (1 / 2 : ℝ≥0∞) ^ (1 + a) * (2 * (a : ℝ≥0∞) ^ 2 + 2) := by gcongr
      _ = _ := by ring
  refine h2.trans ?_
  rw [P442.lenSum_add, P161.lenSum_mul_left, P161.lenSum_mul_left, P161.lenSum_one, P442.second_moment]
  norm_num

/-- The first run may carry its weight: a cut at `M`. -/
theorem weighted {k : ℕ} (hk : 0 < k) {M : ℝ} (hM : 0 < M) (A : Set (List ℕ)) :
    (P161.lenSum k fun r => if r ∈ A then ((r.headD 0 : ℕ) + 1 : ℝ≥0∞) * (1 / 2) ^ (k + r.sum) else 0) ≤
      ENNReal.ofReal M * (P161.lenSum k fun r => if r ∈ A then (1 / 2 : ℝ≥0∞) ^ (k + r.sum) else 0) +
        ENNReal.ofReal (8 / M) := by
  have h1 : ENNReal.ofReal (1 / M) * (P161.lenSum k fun r => (1 / 2 : ℝ≥0∞) ^ (k + r.sum) * ((r.headD 0 : ℕ) + 1 : ℝ≥0∞) ^ 2) ≤
      ENNReal.ofReal (8 / M) := by
    refine (mul_le_mul_right (head_square hk) _).trans (le_of_eq ?_)
    rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine le_trans ?_ (add_le_add_right h1 _)
  rw [← P161.lenSum_mul_left, ← P161.lenSum_mul_left, ← P442.lenSum_add]
  refine P161.lenSum_mono fun r _ => ?_
  split_ifs with hA
  · have e : ((r.headD 0 : ℕ) + 1 : ℝ≥0∞) = ENNReal.ofReal ((r.headD 0 : ℕ) + 1 : ℝ) := by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
    rcases le_total ((r.headD 0 : ℕ) + 1 : ℝ) M with h | h
    · refine le_trans ?_ (self_le_add_right _ _)
      rw [e]; gcongr
    · refine le_trans ?_ (self_le_add_left _ _)
      rw [mul_left_comm, mul_comm _ ((1 / 2 : ℝ≥0∞) ^ _)]
      gcongr
      rw [e, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div_mul_eq_div, le_div_iff₀ hM, sq]
      gcongr
  · exact zero_le

end CriticalFK.P1594
