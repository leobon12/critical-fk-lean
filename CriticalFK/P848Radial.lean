import CriticalFK.P604Defs
import CriticalFK.P44Radial
import CriticalFK.P44CouplingPaths
import QuantumZipper.Proofs.LQG.WedgeMeasurable

/-! P848, the deficits: the last time is measurable, the series of the unit intervals has a finite mean, uniform in the drift, and the
supremum on `[0,3]` has exponential moments. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P848
open S49 P604 S01 P44
open MoT.S04L5A (gSup le_gSup measurable_gSup lintegral_gSup_lt_top)
open MoT.S04L1 (incr measurable_incr map_incr)

theorem dfc_nonneg (a : ℝ) (w : Two) (t : ℝ) : 0 ≤ dfc a w t := by
  unfold dfc radialDeficit
  split_ifs <;> exact condPos_nonneg _ _ _ _

theorem dfc_pos (a : ℝ) (w : Two) {t : ℝ} (ht : 0 ≤ t) : dfc a w t = condPos 1 a w.1 t.toNNReal := by
  unfold dfc radialDeficit; rw [ite_eq_left ht]

theorem dfc_neg (a : ℝ) (w : Two) {t : ℝ} (ht : t < 0) : dfc a w t = condPos 1 a w.2 (-t).toNNReal := by
  unfold dfc radialDeficit; rw [ite_eq_right (not_le.2 ht)]

/-! ## The last time -/

theorem endT_nonneg (a : ℝ) (w : Two) (M : ℝ) : 0 ≤ endT a w M := Real.sSup_nonneg fun _ ht => ht.1

theorem endT_eq (a : ℝ) (w : Two) (M : ℝ) :
    endT a w M = QuantumZipper.lastZero (fun t => max (condPos 1 a w.1 t.toNNReal - M) 0) := by
  unfold endT QuantumZipper.lastZero
  congr 1
  ext t
  simp only [mem_ofPred_eq]
  apply and_congr_right
  intro ht
  rw [dfc_pos a w ht]
  exact (max_eq_right_iff.trans sub_nonpos).symm

theorem measurable_endT (a M : ℝ) : Measurable fun w : Two => endT a w M := by
  have h := QuantumZipper.WedgeMeas.measurable_lastZero
    (f := fun (p : Two) t => max (condPos 1 a p.1 t.toNNReal - M) 0)
    (fun p => (((continuous_condPos 1 a p.1).comp continuous_real_toNNReal).sub continuous_const).max continuous_const)
    (fun t => ((P44.measurable_condPos_general (fun _ : Two => a) (fun p => p.1) (fun _ => t.toNNReal) measurable_const
      measurable_fst measurable_const).sub measurable_const).max measurable_const)
  simpa only [← endT_eq] using h

/-! ## The series -/

/-- Envelopes on the unit intervals `[j, j+1]`. -/
def Y (q a : ℝ) (w : Two) (j : ℤ) : ℝ≥0∞ := Int.rec (fun n => radialEnvelope q a n w.1) (fun n => radialEnvelope q a n w.2) j

theorem le_env {q b : ℝ} (hb : q ≤ b) (a : ℝ) (v : VectorPath) {n : ℕ} {t : ℝ≥0} (ht : t ∈ Icc (n : ℝ≥0) (n + 1)) :
    ENNReal.ofReal (Real.exp (-(b * condPos 1 a v t))) ≤ radialEnvelope q a n v := by
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
  have := mul_le_mul_of_nonneg_right hb (condPos_nonneg 1 a v t)
  linarith

theorem le_Y {q b : ℝ} (hb : q ≤ b) (a : ℝ) (w : Two) (t : ℝ) : ENNReal.ofReal (Real.exp (-(b * dfc a w t))) ≤ Y q a w ⌊t⌋ := by
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  rcases hj : ⌊t⌋ with n | n
  · rw [hj] at h1 h2
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at h1 h2
    have ht : 0 ≤ t := (Nat.cast_nonneg n).trans h1
    rw [dfc_pos a w ht]
    refine le_env hb a w.1 ⟨?_, ?_⟩
    · exact NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ ht]; exact_mod_cast h1)
    · exact NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ ht]; push_cast; exact h2.le)
  · rw [hj, Int.cast_negSucc] at h1 h2
    push_cast at h1 h2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ht : t < 0 := by linarith
    have ht' : 0 ≤ -t := by linarith
    rw [dfc_neg a w ht]
    refine le_env hb a w.2 ⟨?_, ?_⟩
    · exact NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ ht']; push_cast; linarith)
    · exact NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ ht']; push_cast; linarith)

def Ser (q a : ℝ) (w : Two) : ℝ≥0∞ := (∑' n, radialEnvelope q a n w.1) + ∑' n, radialEnvelope q a n w.2

theorem sum_Y (q a : ℝ) (w : Two) : ∑' j, Y q a w j = Ser q a w :=
  (HasSum.int_rec ENNReal.summable.hasSum ENNReal.summable.hasSum).tsum_eq

theorem measurable_Ser (q a : ℝ) : Measurable (Ser q a) :=
  (Measurable.tsum fun n => (measurable_radialEnvelope q a n).comp measurable_fst).add
    (Measurable.tsum fun n => (measurable_radialEnvelope q a n).comp measurable_snd)

/-- The bands `k ≤ s ≤ k+1` seen at the time `T - s`: the sum does not depend on `T`. -/
theorem sum_shift (q a : ℝ) (w : Two) (m : ℤ) : ∑' k : ℕ, (Y q a w (m - k - 1) + Y q a w (m - k)) ≤ 2 * Ser q a w := by
  rw [ENNReal.tsum_add, two_mul, ← sum_Y]
  refine add_le_add (ENNReal.tsum_comp_le_tsum_of_injective (f := fun k : ℕ => m - (k : ℤ) - 1) (fun x y h => ?_) _)
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun k : ℕ => m - (k : ℤ)) (fun x y h => ?_) _) <;>
  · simp only at h
    omega

theorem band_le {q b : ℝ} (hb : q ≤ b) (a : ℝ) (w : Two) (T : ℝ) (k : ℕ) {s : ℝ} (h1 : (k : ℝ) ≤ s) (h2 : s ≤ k + 1) :
    ENNReal.ofReal (Real.exp (-(b * dfc a w (T - s)))) ≤ Y q a w (⌊T⌋ - k - 1) + Y q a w (⌊T⌋ - k) := by
  have h3 := Int.floor_le T
  have h4 := Int.lt_floor_add_one T
  have h5 : ⌊T⌋ - k - 1 ≤ ⌊T - s⌋ := Int.le_floor.2 (by push_cast; linarith)
  have h6 : ⌊T - s⌋ < ⌊T⌋ - k + 1 := Int.floor_lt.2 (by push_cast; linarith)
  refine (le_Y hb a w _).trans ?_
  rcases (by omega : ⌊T - s⌋ = ⌊T⌋ - k - 1 ∨ ⌊T - s⌋ = ⌊T⌋ - k) with h | h <;> rw [h]
  · exact le_self_add
  · exact le_add_self

theorem Ser_mean {q : ℝ} (hq : 0 < q) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∫⁻ w, Ser q a w ∂twoLaw ≤ C := by
  obtain ⟨C, hC⟩ := S04L5A.decay_uniform (v := 1) (by norm_num) hq 1
  have hs : Summable fun n : ℕ => max C 0 * (1 + (n : ℝ)) ^ (-(3 / 2) : ℝ) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num : (-(3 / 2) : ℝ) < -1))
    refine (h.congr fun n => ?_).mul_left _
    push_cast; rw [add_comm]
  have h0 : ∀ n : ℕ, 0 ≤ max C 0 * (1 + (n : ℝ)) ^ (-(3 / 2) : ℝ) := fun n => mul_nonneg (le_max_right _ _) (by positivity)
  refine ⟨2 * ENNReal.ofReal (∑' n : ℕ, max C 0 * (1 + (n : ℝ)) ^ (-(3 / 2) : ℝ)), ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top,
    fun a ha => ?_⟩
  have key : ∫⁻ v, ∑' n, radialEnvelope q a n v ∂vectorWiener ≤ ENNReal.ofReal (∑' n : ℕ, max C 0 * (1 + (n : ℝ)) ^ (-(3 / 2) : ℝ)) := by
    rw [lintegral_tsum fun n => (measurable_radialEnvelope q a n).aemeasurable, ENNReal.ofReal_tsum_of_nonneg h0 hs]
    refine ENNReal.tsum_le_tsum fun n => (hC a ha n).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have m : Measurable fun v : VectorPath => ∑' n : ℕ, radialEnvelope q a n v := Measurable.tsum fun n => measurable_radialEnvelope q a n
  unfold Ser
  have m1 : Measurable fun w : Two => ∑' n, radialEnvelope q a n w.1 := m.comp measurable_fst
  rw [lintegral_add_left m1, two_mul]
  refine add_le_add ?_ ?_
  · exact ((measurePreserving_fst (μ := vectorWiener) (ν := vectorWiener)).lintegral_comp m).le.trans key
  · exact ((measurePreserving_snd (μ := vectorWiener) (ν := vectorWiener)).lintegral_comp m).le.trans key

/-! ## The supremum on `[0, 3]` -/

theorem exp_three {c x y z s : ℝ} (hc : 0 ≤ c) (h : s ≤ x + y + z) : ENNReal.ofReal (Real.exp (c * s)) ≤
    ENNReal.ofReal (Real.exp (3 * c * x)) + ENNReal.ofReal (Real.exp (3 * c * y)) + ENNReal.ofReal (Real.exp (3 * c * z)) := by
  have hm : ∀ m, s ≤ 3 * m → ENNReal.ofReal (Real.exp (c * s)) ≤ ENNReal.ofReal (Real.exp (3 * c * m)) := fun m h1 =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
  by_cases h1 : s ≤ 3 * x
  · exact (hm x h1).trans (le_self_add.trans le_self_add)
  by_cases h2 : s ≤ 3 * y
  · exact (hm y h2).trans (le_add_self.trans le_self_add)
  · exact (hm z (by linarith)).trans le_add_self

/-- One coordinate on `[0,3]`. -/
def one (c : ℝ) (w : MoT.HalfPath) : ℝ≥0∞ := gSup (3 * c) w + gSup (3 * c) (incr 1 w) + gSup (3 * c) (incr 2 w)

theorem measurable_one' (c : ℝ) : Measurable (one c) :=
  ((measurable_gSup _).add ((measurable_gSup _).comp (measurable_incr 1))).add ((measurable_gSup _).comp (measurable_incr 2))

theorem le_one {c : ℝ} (hc : 0 ≤ c) (w : MoT.HalfPath) {t : ℝ≥0} (ht : t ≤ 3) : ENNReal.ofReal (Real.exp (c * |w t|)) ≤ one c w := by
  have step : ∀ r s u : ℝ≥0, r ≤ 1 → s ≤ 1 → u ≤ 1 → |w t| ≤ |w r| + |incr 1 w s| + |incr 2 w u| →
      ENNReal.ofReal (Real.exp (c * |w t|)) ≤ one c w := fun r s u h1 h2 h3 h =>
    (exp_three hc h).trans (add_le_add (add_le_add (le_gSup _ _ h1) (le_gSup _ _ h2)) (le_gSup _ _ h3))
  have e1 : ∀ s, incr 1 w s = w (1 + s) - w 1 := fun _ => rfl
  have e2 : ∀ s, incr 2 w s = w (2 + s) - w 2 := fun _ => rfl
  rcases le_total t 1 with h1 | h1
  · exact step t 0 0 h1 zero_le_one zero_le_one (by have := abs_nonneg (incr 1 w 0); have := abs_nonneg (incr 2 w 0); linarith)
  obtain ⟨s, rfl⟩ := exists_add_of_le h1
  rcases le_total s 1 with h2 | h2
  · refine step 1 s 0 le_rfl h2 zero_le_one ?_
    have h3 := abs_add_le (w 1) (incr 1 w s)
    rw [e1, add_sub_cancel] at h3
    have := abs_nonneg (incr 2 w 0)
    rw [e1]; linarith
  obtain ⟨u, rfl⟩ := exists_add_of_le h2
  have hu : u ≤ 1 := by
    have : (1 : ℝ≥0) + (1 + u) = 2 + u := by rw [← add_assoc]; norm_num
    rw [this, show (3 : ℝ≥0) = 2 + 1 by norm_num] at ht
    exact le_of_add_le_add_left ht
  refine step 1 1 u le_rfl le_rfl hu ?_
  have e3 : (1 : ℝ≥0) + (1 + u) = 2 + u := by rw [← add_assoc]; norm_num
  have e4 : (1 : ℝ≥0) + 1 = 2 := by norm_num
  have h3 := abs_add_three (w 1) (incr 1 w 1) (incr 2 w u)
  rw [e1, e2, e4, show w 1 + (w 2 - w 1) + (w (2 + u) - w 2) = w (2 + u) by ring] at h3
  rw [e1, e2, e4, e3]; exact h3

theorem one_mean (c : ℝ) : ∫⁻ w, one c w ∂wiener < ⊤ := by
  have h : ∀ T : ℝ≥0, ∫⁻ w, gSup (3 * c) (incr T w) ∂wiener < ⊤ := fun T => by
    rw [← lintegral_map (measurable_gSup _) (measurable_incr T)]
    have e : MoT.wiener.map (incr T) = MoT.wiener := by rw [MoT.S04L1.wiener_eq']; exact map_incr T
    rw [e]; exact lintegral_gSup_lt_top _
  have m2 : Measurable fun w : MoT.HalfPath => gSup (3 * c) (incr 2 w) := (measurable_gSup _).comp (measurable_incr 2)
  unfold one
  rw [lintegral_add_right _ m2, lintegral_add_left (measurable_gSup _)]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨lintegral_gSup_lt_top _, h 1⟩, h 2⟩

/-- `sup_{t ≤ 3} e^{c R_t}`. -/
def Up (c a : ℝ) (v : VectorPath) : ℝ≥0∞ := ⨆ t ∈ Icc (0 : ℝ≥0) 3, ENNReal.ofReal (Real.exp (-(-c) * condPos 1 a v t))

theorem measurable_Up (c a : ℝ) : Measurable (Up c a) := S04L5A.measurable_sup_exp _ _ _ _

theorem condPos_le {a : ℝ} (ha : 0 ≤ a) (v : VectorPath) (t : ℝ≥0) : condPos 1 a v t ≤ |v 0 t| + |v 1 t| + |v 2 t| + a * t := by
  have h0 := abs_nonneg (v 0 t); have h1 := abs_nonneg (v 1 t); have h2 := abs_nonneg (v 2 t)
  have h3 : 0 ≤ a * t := mul_nonneg ha t.2
  unfold condPos
  rw [Real.sqrt_one]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h4 : |1 * v 0 t + a * t| ≤ |v 0 t| + a * t := (abs_add_le _ _).trans (by rw [one_mul, abs_of_nonneg h3])
  have h5 : (1 * v 0 t + a * t) ^ 2 ≤ (|v 0 t| + a * t) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  have h6 := sq_abs (v 1 t); have h7 := sq_abs (v 2 t)
  nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2, mul_nonneg h3 h1, mul_nonneg h3 h2]

theorem Up_mean {c : ℝ} (hc : 0 ≤ c) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∫⁻ v, Up c a v ∂vectorWiener ≤ C := by
  have m : ∀ i : Fin 3, Measurable fun v : VectorPath => one (3 * c) (v i) := fun i => (measurable_one' _).comp (measurable_pi_apply i)
  refine ⟨ENNReal.ofReal (Real.exp (3 * c)) * (∫⁻ w, one (3 * c) w ∂wiener + ∫⁻ w, one (3 * c) w ∂wiener + ∫⁻ w, one (3 * c) w ∂wiener),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨one_mean _, one_mean _⟩, one_mean _⟩), fun a ha => ?_⟩
  have h1 : ∀ v, Up c a v ≤ ENNReal.ofReal (Real.exp (3 * c)) * (one (3 * c) (v 0) + one (3 * c) (v 1) + one (3 * c) (v 2)) := fun v => by
    refine iSup₂_le fun t ht => ?_
    have h2 := condPos_le ha.1 v t
    have h3 : a * t ≤ 3 := by
      have : (t : ℝ) ≤ 3 := by exact_mod_cast ht.2
      nlinarith [ha.1, ha.2, t.2]
    calc _ ≤ ENNReal.ofReal (Real.exp (3 * c) * Real.exp (c * (|v 0 t| + |v 1 t| + |v 2 t|))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_add, Real.exp_le_exp, neg_neg]
          nlinarith
      _ = ENNReal.ofReal (Real.exp (3 * c)) * ENNReal.ofReal (Real.exp (c * (|v 0 t| + |v 1 t| + |v 2 t|))) :=
          ENNReal.ofReal_mul (Real.exp_pos _).le
      _ ≤ _ := by
          refine mul_le_mul_right ((exp_three hc le_rfl).trans ?_) _
          exact add_le_add (add_le_add (le_one (by positivity) _ ht.2) (le_one (by positivity) _ ht.2)) (le_one (by positivity) _ ht.2)
  refine (lintegral_mono h1).trans ?_
  have m3 : Measurable fun v : VectorPath => one (3 * c) (v 0) + one (3 * c) (v 1) + one (3 * c) (v 2) := ((m 0).add (m 1)).add (m 2)
  rw [lintegral_const_mul _ m3, lintegral_add_right _ (m 2), lintegral_add_left (m 0)]
  have h4 : ∀ i : Fin 3, ∫⁻ v : VectorPath, one (3 * c) (v i) ∂vectorWiener = ∫⁻ w, one (3 * c) w ∂wiener := fun i =>
    (measurePreserving_eval (fun _ : Fin 3 => wiener) i).lintegral_comp (measurable_one' _)
  rw [h4, h4, h4]

theorem dfc_le_Up (c a : ℝ) (w : Two) {t : ℝ} (h1 : -3 ≤ t) (h2 : t < 0) : ENNReal.ofReal (Real.exp (c * dfc a w t)) ≤ Up c a w.2 := by
  rw [dfc_neg a w h2]
  refine le_iSup₂_of_le (-t).toNNReal ⟨zero_le, ?_⟩ (by rw [neg_neg])
  exact NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ (by linarith)]; push_cast; linarith)

end CriticalFK.P848
