import CriticalFK.P162CauchyGrid
import CriticalFK.P162Maximal

/-! A pathwise coupling estimate on a finite deterministic horizon. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

lemma pairVector_norm_le (x : ℝ × ℝ) : ‖pairVector x‖ ≤ |x.1| + |x.2| := by
  have he : pairVector x = PiLp.single 2 (0 : Fin 2) x.1 + PiLp.single 2 1 x.2 := by
    ext i
    fin_cases i <;> simp [pairVector]
  rw [he]
  exact (norm_add_le _ _).trans_eq (by simp only [PiLp.norm_single, Real.norm_eq_abs])

lemma pairVector_dist_le (x y : ℝ × ℝ) :
    dist (pairVector x) (pairVector y) ≤ |x.1 - y.1| + |x.2 - y.2| := by
  rw [dist_eq_norm]
  have he : pairVector x - pairVector y = pairVector (x - y) := by
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact pairVector_norm_le (x - y)

lemma sumPath_dist_le {h : ℝ≥0} (hh : 0 < h) (z : ℝ × ℝ)
    (x y : ℕ → ℝ × ℝ) (T : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ k ≤ ⌊(T : ℝ≥0) / h⌋₊,
      |∑ i ∈ Finset.range k, ((x i).1 - (y i).1)| +
        |∑ i ∈ Finset.range k, ((x i).2 - (y i).2)| ≤ δ) :
    edist (sumPath h z x) (sumPath h z y) ≤ ENNReal.ofReal δ + (2 : ℝ≥0∞)⁻¹ ^ T := by
  have H := GMCTilings.CadlagPath.luDist_le_of_forall_le
    (x := sumPath h z x) (y := sumPath h z y) (N := T) (δ := ENNReal.ofReal δ)
    (fun t ht => ?_)
  · exact (GMCTilings.CadlagPath.edist_le_luDist _ _).trans H
  · rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    simp only [sumPath, GMCTilings.stepPath, dite_eq_left hh, GMCTilings.stepFun]
    refine (pairVector_dist_le _ _).trans ?_
    simpa only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] using
      he ⌊t / h⌋₊ (Nat.floor_mono (div_le_div_of_nonneg_right ht h.property))

/-- Residuals may depend on both coupled increments. Equality with the actual
increment difference is needed only outside the declared exceptional set. -/
theorem iid_residual_maximal
    (γ : Measure ((ℝ × ℝ) × (ℝ × ℝ))) [IsProbabilityMeasure γ]
    (r : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ) (hr : Measurable r)
    {C : ℝ} (hb : ∀ p, |(r p).1| ≤ C ∧ |(r p).2| ≤ C)
    (B : Set ((ℝ × ℝ) × (ℝ × ℝ))) (hB : MeasurableSet B)
    (he : ∀ p ∉ B, p.1 - p.2 = r p)
    (N : ℕ) {a : ℝ} (ha : 0 < a)
    (h1 : N * |∫ p, (r p).1 ∂γ| ≤ a)
    (h2 : N * |∫ p, (r p).2 ∂γ| ≤ a) :
    (Measure.infinitePi (fun _ : ℕ => γ))
      {w | ∃ k ≤ N,
        4 * a ≤ |∑ i ∈ Finset.range k, ((w i).1.1 - (w i).2.1)| +
          |∑ i ∈ Finset.range k, ((w i).1.2 - (w i).2.2)|} ≤
      N * γ B + ENNReal.ofReal (N * (∫ p, (r p).1 ^ 2 ∂γ) / a ^ 2) +
        ENNReal.ofReal (N * (∫ p, (r p).2 ^ 2 ∂γ) / a ^ 2) := by
  let A := {w : ℕ → (ℝ × ℝ) × (ℝ × ℝ) | ∃ i < N, w i ∈ B}
  let D₁ := {w : ℕ → (ℝ × ℝ) × (ℝ × ℝ) |
    ∃ k ≤ N, 2 * a ≤ |∑ i ∈ Finset.range k, (r (w i)).1|}
  let D₂ := {w : ℕ → (ℝ × ℝ) × (ℝ × ℝ) |
    ∃ k ≤ N, 2 * a ≤ |∑ i ∈ Finset.range k, (r (w i)).2|}
  have hi : {w | ∃ k ≤ N,
        4 * a ≤ |∑ i ∈ Finset.range k, ((w i).1.1 - (w i).2.1)| +
          |∑ i ∈ Finset.range k, ((w i).1.2 - (w i).2.2)|} ⊆ (A ∪ D₁) ∪ D₂ := by
    rintro w ⟨k, hk, hw⟩
    by_cases hwA : w ∈ A
    · exact Or.inl (Or.inl hwA)
    have hep i (hi : i ∈ Finset.range k) : (w i).1 - (w i).2 = r (w i) :=
      he _ (fun hiB => hwA ⟨i, (Finset.mem_range.mp hi).trans_le hk, hiB⟩)
    have he1 := Finset.sum_congr rfl (fun i hi => congrArg Prod.fst (hep i hi))
    have he2 := Finset.sum_congr rfl (fun i hi => congrArg Prod.snd (hep i hi))
    simp only [Prod.fst_sub, Prod.snd_sub] at he1 he2
    rw [he1, he2] at hw
    by_cases hw1 : 2 * a ≤ |∑ i ∈ Finset.range k, (r (w i)).1|
    · exact Or.inl (Or.inr ⟨k, hk, hw1⟩)
    · exact Or.inr ⟨k, hk, by linarith⟩
  refine (measure_mono hi).trans ((measure_union_le _ _).trans ?_)
  exact add_le_add ((measure_union_le _ _).trans (add_le_add
    (iid_bad_prefix γ hB N) (iid_maximal γ hr.fst (fun p => (hb p).1) N ha h1)))
    (iid_maximal γ hr.snd (fun p => (hb p).2) N ha h2)

end CriticalFK.P162
