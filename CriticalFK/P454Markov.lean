import CriticalFK.P454Overshoot
import CriticalFK.P454Grid

/-! P454, step 14: the Markov property of the killed walk, in the direction of `Harmonic`: the walk from `z` to `y` in `m` steps,
seen from its end `y`. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal MeasureTheory
namespace CriticalFK.P454
open P185 P34

/-- The walk from `z = y - S_m` to `y`, which stays at or above zero. -/
def okw (y : ℝ) (m : ℕ) (w : Fin m → ℝ) : Prop := ∀ j ≤ m, 0 ≤ y - psum w m + psum w j

open Classical in
def trans (κ : Measure ℝ) (m : ℕ) (φ : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, (if okw y m w then φ (y - psum w m) else 0) ∂Measure.pi fun _ : Fin m => κ

lemma okw_meas (m : ℕ) : MeasurableSet {p : ℝ × (Fin m → ℝ) | okw p.1 m p.2} := by
  have : {p : ℝ × (Fin m → ℝ) | okw p.1 m p.2} = ⋂ j, ⋂ (_ : j ≤ m), {p | 0 ≤ p.1 - psum p.2 m + psum p.2 j} := by
    ext p; simp [okw]
  rw [this]
  exact .iInter fun j => .iInter fun _ => measurableSet_le measurable_const
    ((measurable_fst.sub ((measurable_psum m m).comp measurable_snd)).add ((measurable_psum m j).comp measurable_snd))

open Classical in
lemma trans_int_meas (m : ℕ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable fun p : ℝ × (Fin m → ℝ) => if okw p.1 m p.2 then φ (p.1 - psum p.2 m) else 0 :=
  Measurable.ite (okw_meas m) (hφ.comp (measurable_fst.sub ((measurable_psum m m).comp measurable_snd))) measurable_const

variable {κ : Measure ℝ} [IsProbabilityMeasure κ]

lemma trans_meas (m : ℕ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) : Measurable (trans κ m φ) :=
  (trans_int_meas m hφ).lintegral_prod_right'

omit [IsProbabilityMeasure κ] in
lemma trans_neg (m : ℕ) (φ : ℝ → ℝ≥0∞) {y : ℝ} (hy : y < 0) : trans κ m φ y = 0 := by
  unfold trans
  refine (lintegral_congr fun w => ?_).trans lintegral_zero
  exact ite_eq_right fun h => by have := h m le_rfl; linarith

lemma trans_zero (φ : ℝ → ℝ≥0∞) {y : ℝ} (hy : 0 ≤ y) : trans κ 0 φ y = φ y := by
  have h (w : Fin 0 → ℝ) (j : ℕ) : psum w j = 0 := by simp [psum]
  unfold trans okw
  simp [h, hy]

lemma trans_succ (m : ℕ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) {y : ℝ} (hy : 0 ≤ y) :
    trans κ (m + 1) φ y = ∫⁻ ξ, trans κ m φ (y - ξ) ∂κ := by
  classical
  have h1 : trans κ (m + 1) φ y = ∫⁻ w : Fin (m + 1) → ℝ, (fun p : (Fin m → ℝ) × ℝ =>
      if okw (y - p.2) m p.1 then φ (y - p.2 - psum p.1 m) else 0) ((fun i : Fin m => w i.castSucc), w (Fin.last m))
        ∂Measure.pi fun _ : Fin (m + 1) => κ := by
    unfold trans
    refine lintegral_congr fun w => ?_
    have e1 : y - psum w (m + 1) = y - w (Fin.last m) - psum (fun i : Fin m => w i.castSucc) m := by
      rw [psum_snoc_full]; ring
    have e2 : okw y (m + 1) w ↔ okw (y - w (Fin.last m)) m fun i : Fin m => w i.castSucc := by
      unfold okw
      rw [e1]
      constructor
      · intro h j hj
        have := h j (by omega)
        rwa [psum_snoc_of_le w hj] at this
      · intro h j hj
        rcases Nat.lt_or_ge m j with h' | h'
        · obtain rfl : j = m + 1 := by omega
          rw [psum_snoc_full]; linarith
        · rw [psum_snoc_of_le w h']; exact h j h'
    simp only [e1, e2]
  have hm : Measurable fun p : (Fin m → ℝ) × ℝ => if okw (y - p.2) m p.1 then φ (y - p.2 - psum p.1 m) else 0 :=
    (trans_int_meas m hφ).comp (f := fun p : (Fin m → ℝ) × ℝ => (y - p.2, p.1)) (by fun_prop)
  rw [h1, ← lintegral_map hm (by fun_prop), map_split, lintegral_prod_symm _ hm.aemeasurable]
  rfl

/-- **Markov property.** -/
theorem markov (hs : κ.map (fun x => -x) = κ) (m : ℕ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (n : ℕ) :
    ∫⁻ x, φ x ∂killed κ (Ici 0) (n + m) = ∫⁻ y, trans κ m φ y ∂killed κ (Ici 0) n := by
  induction m generalizing n with
  | zero => exact lintegral_congr_ae ((killed_nonneg κ n).mono fun y hy => (trans_zero φ hy).symm)
  | succ m ih =>
    rw [show n + (m + 1) = n + 1 + m by ring, ih (n + 1), killed, ← lintegral_indicator measurableSet_Ici]
    have e : (Ici (0 : ℝ)).indicator (trans κ m φ) = trans κ m φ := by
      funext y
      by_cases hy : 0 ≤ y
      · rw [indicator_of_mem (show y ∈ Ici 0 from hy)]
      · rw [indicator_of_notMem (show y ∉ Ici 0 from hy), trans_neg m φ (not_le.1 hy)]
    rw [e, conv_neg_lint hs _ (trans_meas m hφ)]
    exact lintegral_congr_ae ((killed_nonneg κ n).mono fun y hy => (trans_succ m hφ hy).symm)

/-- **The identity for the grid measures**: `g` vanishes on the negative half line, `m d = t`. -/
theorem grid_identity {d t : ℝ} (m : ℕ) (hd : 0 < d) (hm : m * d = t) {φ g : ℝ → ℝ≥0∞} (hφ : Measurable φ) (hg : Measurable g)
    (hg0 : ∀ s < 0, g s = 0) :
    ∫⁻ p, φ p.1 * g (p.2 - t) ∂Qd d = ENNReal.ofReal (Real.exp (-t)) * ∫⁻ p, trans (stepd d) m φ p.1 * g p.2 ∂Qd d := by
  rw [Qd_lint d (f := fun p => φ p.1 * g (p.2 - t)) ((hφ.comp measurable_fst).mul (hg.comp (by fun_prop))),
    Qd_lint d (f := fun p => trans (stepd d) m φ p.1 * g p.2)
    (((trans_meas m hφ).comp measurable_fst).mul (hg.comp measurable_snd)), ← ENNReal.summable.sum_add_tsum_nat_add' (k := m),
    Finset.sum_eq_zero, zero_add, ← ENNReal.tsum_mul_left]
  · refine tsum_congr fun n => ?_
    have e : ((n + m : ℕ) : ℝ) * d - t = n * d := by push_cast; rw [← hm]; ring
    simp only [e]
    rw [lintegral_mul_const _ hφ, lintegral_mul_const _ (trans_meas m hφ), markov (mix_neg (dirac_pos hd)) m hφ n,
      ← mul_assoc (ENNReal.ofReal (Real.exp (-t))), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    have : Real.exp (-(((n + m : ℕ) : ℝ) * d)) = Real.exp (-t) * Real.exp (-(n * d)) := by
      rw [← Real.exp_add]; congr 1; linarith
    rw [this]; ring
  · intro i hi
    have hi : (i : ℝ) < m := by exact_mod_cast Finset.mem_range.1 hi
    have : (i : ℝ) * d - t < 0 := by rw [← hm]; nlinarith
    simp [hg0 _ this]

end CriticalFK.P454
