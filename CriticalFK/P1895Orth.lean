import CriticalFK.P1895Defs

/-! P1895: given the unsigned tree the signs are fair, so signed sums over the slots are orthogonal (`orth`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1895
open S10 P1241 P203

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → UnsignedTree} {σ : X → ℕ → Bool}

/-- Signed weight of the slot n. -/
def sw (T : X → UnsignedTree) (σ : X → ℕ → Bool) (r : ST3.Loop → ℝ) (n : ℕ) (x : X) : ℝ :=
  if (T x n).isSome then sg (σ x n) * r (slotLoop (T x) n) else 0

theorem measurable_sg {f : X → Bool} (hf : Measurable f) : Measurable fun x => sg (f x) :=
  (measurable_of_countable sg).comp hf

omit [IsProbabilityMeasure μ] in
theorem measurable_sw (hf : Fair μ T σ) {r : ST3.Loop → ℝ} (hr : Measurable r) (n : ℕ) : Measurable (sw T σ r n) :=
  ((measurable_sg ((measurable_pi_apply n).comp hf.sign)).mul (hr.comp ((measurable_slotLoop n).comp hf.tree))).ite
    (hf.tree (measurableSet_occupied n)) measurable_const

omit [MeasurableSpace X] in
theorem abs_sw_le {r : ST3.Loop → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ L, |r L| ≤ C) (n : ℕ) (x : X) : |sw T σ r n x| ≤ C := by
  unfold sw; split_ifs
  · rw [abs_mul, abs_sg, one_mul]; exact h _
  · simpa using hC

theorem cross_zero (hf : Fair μ T σ) {r : ST3.Loop → ℝ} (hr : Measurable r) {C : ℝ} (hC : 0 < C) (h : ∀ L, |r L| ≤ C) {n m : ℕ} (hnm : n ≠ m) :
    ∫ x, sw T σ r n x * sw T σ r m x ∂μ = 0 := by
  let i : Fin 2 → ℕ := ![n, m]
  have hi : Function.Injective i := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [i, hnm, hnm.symm]
  let O : Set UnsignedTree := {t | (t n).isSome} ∩ {t | (t m).isSome}
  have hO : MeasurableSet O := (measurableSet_occupied n).inter (measurableSet_occupied m)
  let g : Fin 2 → UnsignedTree → Bool → ℂ := fun k t b => ((sg b * (r (slotLoop t (i k)) / C) : ℝ) : ℂ)
  have h1 := fair_integral hf hi hO (fun t ht k => by fin_cases k; exacts [ht.1, ht.2]) (g := g)
    (fun k b => Complex.measurable_ofReal.comp (((hr.comp (measurable_slotLoop _)).div_const C).const_mul _))
    (fun k t b => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sg, one_mul, abs_div, abs_of_pos hC]
      exact (div_le_one hC).2 (h _))
  have h2 : ∀ x, (∏ k, (g k (T x) true + g k (T x) false) / 2) = 0 := fun x => by
    refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
    simp [g, sg]
  simp only [h2, integral_zero] at h1
  have h3 : ∀ x ∈ T ⁻¹' O, (∏ k, g k (T x) (σ x (i k))) = ((sw T σ r n x * sw T σ r m x / C ^ 2 : ℝ) : ℂ) := fun x hx => by
    rw [Fin.prod_univ_two]
    have a1 : sw T σ r n x = sg (σ x n) * r (slotLoop (T x) n) := ite_eq_left hx.1
    have a2 : sw T σ r m x = sg (σ x m) * r (slotLoop (T x) m) := ite_eq_left hx.2
    rw [a1, a2]
    simp only [g, i, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; ring
  rw [setIntegral_congr_fun (hf.tree hO) h3, integral_complex_ofReal, Complex.ofReal_eq_zero, integral_div,
    div_eq_zero_iff] at h1
  have h4 := h1.resolve_right (by positivity)
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero] at h4
  intro x hx
  by_cases hn : (T x n).isSome
  · have : ¬ (T x m).isSome := fun hm => hx ⟨hn, hm⟩
    simp [sw, this]
  · simp [sw, hn]

/-- **Orthogonality.** -/
theorem orth (hf : Fair μ T σ) {r : ST3.Loop → ℝ} (hr : Measurable r) {C : ℝ} (h : ∀ L, |r L| ≤ C) {ι : Type} {e : ι → ℕ}
    (he : Function.Injective e) (F : Finset ι) :
    ∫⁻ x, ENNReal.ofReal ((∑ u ∈ F, sw T σ r (e u) x) ^ 2) ∂μ = ∫⁻ x, ∑ u ∈ F, ENNReal.ofReal (sw T σ r (e u) x ^ 2) ∂μ := by
  have hC : 0 < max C 1 := lt_max_of_lt_right one_pos
  have h' : ∀ L, |r L| ≤ max C 1 := fun L => (h L).trans (le_max_left _ _)
  have hm := measurable_sw hf hr
  have hb := abs_sw_le (T := T) (σ := σ) hC.le h'
  have hi (n m) : Integrable (fun x => sw T σ r n x * sw T σ r m x) μ :=
    Integrable.of_bound ((hm n).mul (hm m)).aestronglyMeasurable (max C 1 * max C 1) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb n x) (hb m x) (abs_nonneg _) hC.le)
  have e1 : (fun x => (∑ u ∈ F, sw T σ r (e u) x) ^ 2) = fun x => ∑ u ∈ F, ∑ v ∈ F, sw T σ r (e u) x * sw T σ r (e v) x := by
    funext x; rw [sq, Finset.sum_mul_sum]
  have e2 : ∫ x, (∑ u ∈ F, sw T σ r (e u) x) ^ 2 ∂μ = ∫ x, ∑ u ∈ F, sw T σ r (e u) x ^ 2 ∂μ := by
    rw [e1, integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => hi _ _,
      integral_finsetSum _ fun u _ => by simpa only [sq] using hi (e u) (e u)]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [integral_finsetSum _ fun v _ => hi _ _, Finset.sum_eq_single_of_mem u hu fun v _ hv =>
      cross_zero hf hr hC h' (fun h => hv (he h).symm)]
    simp only [sq]
  simp_rw [← ENNReal.ofReal_sum_of_nonneg fun u (_ : u ∈ F) => sq_nonneg _]
  rw [← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x => Finset.sum_nonneg fun u _ => sq_nonneg _), e2]
  · exact integrable_finsetSum _ fun u _ => by simpa only [sq] using hi (e u) (e u)
  · rw [e1]; exact integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => hi _ _

end CriticalFK.P1895
