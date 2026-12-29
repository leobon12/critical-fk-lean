import CriticalFK.P488Rings
import CriticalFK.P1298Disc
import CriticalFK.P1664Rules
import CriticalFK.P442Exact

/-! P1594, one step of the peeling. (a) The probability that nothing is cut off is at most a constant below
one. (b) Among the steps with a large ring, those whose ring has a slice with a large difference between
inner and outer count are rare, whatever the current side lengths are. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1594
open F14 S08

/-! ### Steps without a cut off boundary -/

theorem step_total (b : SideLengths) : ∑' a, peelStepMass b a ≤ 1 := by
  have h := P160.peelStep_le_one P488.recursion b
  have hu : peelStepLaw b univ = ∑' a, peelStepMass b a := by
    rw [peelStepLaw, Measure.sum_apply _ .univ]
    simp
  rwa [hu] at h

theorem zero_child : ∃ θ : ℝ≥0∞, θ < 1 ∧ ∀ b : SideLengths,
    (∑' a, if Step.child a = 0 then peelStepMass b a else 0) ≤ θ := by
  have hcs := P75.cStar_pos
  have hf := P161.f_pos P488.recursion
  set c : ℝ≥0∞ := ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * ((1 / 2 : ℝ) ^ 3 * S03.f 1)) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, ENNReal.ofReal_eq_zero, not_le]
    have := hf 1; positivity
  refine ⟨1 - c, ENNReal.sub_lt_self (by simp) (by simp) hc0, fun b => ?_⟩
  let a₀ : Step := .face .left [1, 0]
  have hm : peelStepMass b a₀ = c := by
    rw [P488.face_mass, ite_eq_left (by simp), hc]
    congr 1
    have := hf b.perimeter
    simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]
    rw [show b.perimeter + (0 + 1 + 1) - 2 = b.perimeter by omega]
    field_simp
    norm_num
  refine ENNReal.le_sub_of_add_le_right (by simp [hc]) (le_trans ?_ (step_total b))
  have e : c = ∑' a, if a = a₀ then peelStepMass b a else 0 := by rw [tsum_ite_eq, hm]
  rw [e, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases h : a = a₀
  · rw [ite_eq_right (show ¬ Step.child a = 0 by rw [h]; simp [a₀, Step.child]), ite_eq_left h, zero_add]
  · rw [ite_eq_right h, add_zero]; split_ifs
    · exact le_rfl
    · exact zero_le

/-! ### Slices of geometric runs -/

theorem lenSum_append (a c : ℕ) (H : List ℕ → ℝ≥0∞) :
    P161.lenSum (a + c) H = P161.lenSum a fun u => P161.lenSum c fun v => H (u ++ v) := by
  induction a generalizing H with
  | zero => rw [P161.lenSum_zero, zero_add]; simp
  | succ a ih =>
    rw [show a + 1 + c = (a + c) + 1 by omega, P161.lenSum_succ, P161.lenSum_succ]
    exact tsum_congr fun x => ih _

theorem half_split (a c : ℕ) (u v : List ℕ) : (1 / 2 : ℝ≥0∞) ^ (a + c + (u ++ v).sum) =
    (1 / 2) ^ (a + u.sum) * (1 / 2) ^ (c + v.sum) := by
  rw [← pow_add, List.sum_append]; congr 1; omega

/-- A slice of geometric runs has the law of a shorter vector of runs. -/
theorem slice_law (a m c : ℕ) (g : List ℕ → ℝ≥0∞) :
    (P161.lenSum (a + (m + c)) fun r => (1 / 2 : ℝ≥0∞) ^ (a + (m + c) + r.sum) * g ((r.drop a).take m)) =
      P161.lenSum m fun v => (1 / 2 : ℝ≥0∞) ^ (m + v.sum) * g v := by
  rw [lenSum_append]
  have h1 : ∀ u : List ℕ, u.length = a → (P161.lenSum (m + c) fun v =>
      (1 / 2 : ℝ≥0∞) ^ (a + (m + c) + (u ++ v).sum) * g (((u ++ v).drop a).take m)) =
      (1 / 2 : ℝ≥0∞) ^ (a + u.sum) * P161.lenSum m fun v => (1 / 2 : ℝ≥0∞) ^ (m + v.sum) * g v := by
    intro u hu
    rw [← P161.lenSum_mul_left, lenSum_append]
    refine P161.lenSum_congr fun v hv => ?_
    have h2 : ∀ w : List ℕ, w.length = c → (1 / 2 : ℝ≥0∞) ^ (a + (m + c) + (u ++ (v ++ w)).sum) *
        g (((u ++ (v ++ w)).drop a).take m) =
        ((1 / 2 : ℝ≥0∞) ^ (a + u.sum) * ((1 / 2) ^ (m + v.sum) * g v)) * (1 / 2) ^ (c + w.sum) := by
      intro w _
      rw [half_split, half_split, ← hu, List.drop_left, ← hv, List.take_left]; ring
    rw [P161.lenSum_congr h2, P161.lenSum_mul_left, P161.lenSum_one, mul_one]
  rw [P161.lenSum_congr h1]
  have h3 : (P161.lenSum a fun u => (1 / 2 : ℝ≥0∞) ^ (a + u.sum) *
      P161.lenSum m fun v => (1 / 2 : ℝ≥0∞) ^ (m + v.sum) * g v) =
      P161.lenSum a fun u => (P161.lenSum m fun v => (1 / 2 : ℝ≥0∞) ^ (m + v.sum) * g v) *
        (1 / 2 : ℝ≥0∞) ^ (a + u.sum) := P161.lenSum_congr fun u _ => mul_comm _ _
  rw [h3, P161.lenSum_mul_left, P161.lenSum_one, mul_one]

theorem variance (m : ℕ) : (P161.lenSum m fun v => (1 / 2 : ℝ≥0∞) ^ (m + v.sum) *
    ENNReal.ofReal (((v.sum : ℝ) - m) ^ 2)) = 2 * m := by
  rw [← P1298.chunk_variance m]
  refine tsum_congr fun r => ?_
  by_cases h : r.length = m
  · simp only [S13.chunkMass, h, ite_true, P1298.geometric_product]
  · simp only [S13.chunkMass, h, ite_false, zero_mul]

/-- Chebyshev's inequality for a slice. -/
theorem slice_tail {j lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ j) {x : ℝ} (hx : 0 < x) :
    (P161.lenSum j fun r => if x < |((((r.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi - lo : ℕ) : ℝ)| then
      (1 / 2 : ℝ≥0∞) ^ (j + r.sum) else 0) ≤ ENNReal.ofReal (2 * j / x ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [Nat.add_sub_cancel_left, add_assoc]
  have h3 : ENNReal.ofReal (1 / x ^ 2) * (2 * (m : ℝ≥0∞)) ≤ ENNReal.ofReal (2 * ((lo + (m + c) : ℕ) : ℝ) / x ^ 2) := by
    rw [show (2 : ℝ≥0∞) * m = ENNReal.ofReal (2 * m) by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div_mul_eq_div]
    gcongr
    exact_mod_cast (show m ≤ lo + (m + c) by omega)
  refine le_trans ?_ h3
  rw [← variance m, ← slice_law lo m c fun v => ENNReal.ofReal (((v.sum : ℝ) - m) ^ 2), ← P161.lenSum_mul_left]
  refine P161.lenSum_mono fun r _ => ?_
  split_ifs with h
  · rw [mul_left_comm]
    refine le_mul_of_one_le_right' ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul, ← sq_abs (_ - _)]
    exact pow_le_pow_left₀ hx.le h.le 2
  · exact zero_le

/-- A ring with `k` outer bases has at most `2 k` inner bases with probability at least one half. -/
theorem sum_low (k : ℕ) (hk : 0 < k) : (1 / 2 : ℝ≥0∞) ≤
    P161.lenSum k fun r => if r.sum ≤ 2 * k then (1 / 2 : ℝ≥0∞) ^ (k + r.sum) else 0 := by
  have h1 : (P161.lenSum k fun r => if r.sum ≤ 2 * k then (0 : ℝ≥0∞) else (1 / 2 : ℝ≥0∞) ^ (k + r.sum)) ≤ 1 / 2 := by
    have h2 : (P161.lenSum k fun r => ((2 * k : ℕ) : ℝ≥0∞) *
        if r.sum ≤ 2 * k then (0 : ℝ≥0∞) else (1 / 2 : ℝ≥0∞) ^ (k + r.sum)) ≤ k := by
      refine (P161.lenSum_mono fun r _ => ?_).trans (P442.first_moment k).le
      split_ifs with h
      · simp
      · rw [mul_comm]; gcongr; omega
    rw [P161.lenSum_mul_left] at h2
    have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
    have h5 : ((2 * k : ℕ) : ℝ≥0∞) * (1 / 2) = k := by
      rw [Nat.cast_mul, mul_right_comm]
      rw [show ((2 : ℕ) : ℝ≥0∞) * (1 / 2) = 1 by simp [ENNReal.mul_inv_cancel], one_mul]
    rw [← h5] at h2
    exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast (by omega : 2 * k ≠ 0)) (ENNReal.natCast_ne_top _)).1 h2
  have h3 := P161.lenSum_one k
  have h4 : (P161.lenSum k fun r => if r.sum ≤ 2 * k then (1 / 2 : ℝ≥0∞) ^ (k + r.sum) else 0) +
      (P161.lenSum k fun r => if r.sum ≤ 2 * k then (0 : ℝ≥0∞) else (1 / 2 : ℝ≥0∞) ^ (k + r.sum)) = 1 := by
    rw [← P442.lenSum_add]
    exact (P161.lenSum_congr fun r _ => by split_ifs <;> simp).trans h3
  by_contra h
  push Not at h
  have := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) h1) h h1
  rw [h4, ENNReal.add_halves] at this
  exact lt_irrefl _ this

/-! ### Comparison of partition functions -/

theorem f_ratio : ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ) (p q : ℕ), 1 ≤ M → (q : ℝ) + 1 ≤ M * ((p : ℝ) + 1) →
    S03.f p ≤ C * M ^ 2 * S03.f q := by
  obtain ⟨-, -, ⟨C₁, C₂, h1, h2, H⟩, -⟩ := P488.disk_bounds
  refine ⟨C₂ / C₁, by positivity, fun M p q hM h => ?_⟩
  have hp : S03.f p ≤ C₂ * P488.envelope p := by
    have := (H p).2; unfold P488.envelope; rwa [← mul_div_assoc]
  have hq : C₁ * P488.envelope q ≤ S03.f q := by
    have := (H q).1; unfold P488.envelope; rwa [← mul_div_assoc]
  have he : P488.envelope p ≤ M ^ 2 * P488.envelope q := by
    rcases le_total q p with hqp | hpq
    · exact (P488.envelope_anti hqp).trans (le_mul_of_one_le_left (P488.envelope_pos q).le (one_le_pow₀ hM))
    · have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
      have h3 : Real.log ((p : ℝ) + 2) ≤ Real.log ((q : ℝ) + 2) := Real.log_le_log (by positivity) (by linarith)
      have h4 := P488.half_le_log q
      unfold P488.envelope
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc Real.log ((p : ℝ) + 2) * ((q : ℝ) + 1) ^ 2
          ≤ Real.log ((q : ℝ) + 2) * (M * ((p : ℝ) + 1)) ^ 2 := by gcongr
        _ = _ := by ring
  calc S03.f p ≤ C₂ * (M ^ 2 * P488.envelope q) := hp.trans (by gcongr)
    _ = C₂ / C₁ * M ^ 2 * (C₁ * P488.envelope q) := by field_simp
    _ ≤ _ := by gcongr

end CriticalFK.P1594
