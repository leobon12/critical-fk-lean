import CriticalFK.P468TreeDepth

/-! Bounded harmonic means on the boundary cells of a stopped cutting tree. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open QuantumZipper (zeroGFFTestCov)
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 P25.Tr
variable {T : Tr} {B : ℝ}

/-- The value at the point of the boundary cells. -/
def cutMean (T : Tr) (A : Set Nd) (ω : Om) (z : ℂ) : ℝ :=
  ∑' ν, (T.cl A ω ν).indicator (fun z => two (T.vl ν).1 (T.vl ν).2 (iv (T.ch ν ω) z)) z

theorem mean_cl_eq {A : Set Nd} {ω : Om} {ν : Nd} (h : T.bd A ω ν) : T.cl A ω ν = V (T.ch ν ω) :=
  ite_eq_left h

theorem cutMean_eq (h : T.Ok B) {A : Set Nd} {ω : Om} {z : ℂ} {ν : Nd} (hν : z ∈ T.cl A ω ν) :
    cutMean T A ω z = two (T.vl ν).1 (T.vl ν).2 (iv (T.ch ν ω) z) := by
  unfold cutMean
  rw [tsum_eq_single ν fun ν' hne => indicator_of_notMem (fun hz =>
    disjoint_left.1 ((h.cl_props A ω).2.2.1 hne) hz hν) _, indicator_of_mem hν]

theorem cutMean_zero {A : Set Nd} {ω : Om} {z : ℂ} (hz : ∀ ν, z ∉ T.cl A ω ν) : cutMean T A ω z = 0 :=
  (tsum_congr fun ν => indicator_of_notMem (hz ν) _).trans tsum_zero

theorem cutMean_le (h : T.Ok B) (A : Set Nd) (ω : Om) (z : ℂ) : |cutMean T A ω z| ≤ B := by
  by_cases hz : ∃ ν, z ∈ T.cl A ω ν
  · obtain ⟨ν, hν⟩ := hz
    rw [cutMean_eq h hν]
    have hm : z ∈ V (T.ch ν ω) := by
      unfold Tr.cl at hν
      split_ifs at hν
      · exact hν
      · exact (notMem_empty _ hν).elim
    exact abs_le.2 (two_mem (iv_mem hm).1 (abs_le.1 (h ν).bx.1) (abs_le.1 (h ν).bx.2))
  · push Not at hz
    rw [cutMean_zero hz, abs_zero]; exact h.B_nonneg

theorem measurable_cutMean (h : T.Ok B) (A : Set Nd) :
    Measurable fun q : Om × ℂ => cutMean T A q.1 q.2 := by
  refine Measurable.tsum fun ν => ?_
  have hb : MeasurableSet {ω : Om | T.bd A ω ν} :=
    (MeasurableSet.const _).inter (h.mex ν)
  have hm := meas_mean (h.gd ν) (h.mch ν) (measurable_two (T.vl ν).1 (T.vl ν).2)
  have he : (fun q : Om × ℂ => (T.cl A q.1 ν).indicator
      (fun z => two (T.vl ν).1 (T.vl ν).2 (iv (T.ch ν q.1) z)) q.2) =
      fun q : Om × ℂ => if T.bd A q.1 ν then
        (V (T.ch ν q.1)).indicator
          (fun z => two (T.vl ν).1 (T.vl ν).2 (iv (T.ch ν q.1) z)) q.2 else 0 := by
    funext q
    unfold Tr.cl
    split_ifs <;> simp
  rw [he]
  exact Measurable.ite (measurable_fst hb) hm measurable_const

/-- The exponents of the cells add up. -/
theorem cutMean_sum (h : T.Ok B) {A : Set Nd} {ω : Om}
    (Φ : HTest) :
    Complex.exp (∑' ν, T.term Φ A ω ν) = gc (T.rg A ω) (cutMean T A ω) Φ := by
  obtain ⟨h1, h2, h3, h4⟩ := h.cl_props A ω
  have hi : IntegrableOn (fun z => cutMean T A ω z * Φ z) (⋃ ν, T.cl A ω ν) := by
    refine Integrable.integrableOn ?_
    refine (Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).bdd_mul (c := B)
      ((measurable_cutMean h A).comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]; exact cutMean_le h A ω z
  have s1 := mean_hasSum h1 h3 hi
  have s2 := green_hasSum h1 h2 h3 Φ
  rw [h4] at s1 s2
  have s3 := ((Complex.hasSum_ofReal.2 s1).mul_left Complex.I).sub
    (Complex.hasSum_ofReal.2 (s2.mul_left (1 / 2)))
  have e : T.term Φ A ω = fun ν => Complex.I * ((∫ z in T.cl A ω ν, cutMean T A ω z * Φ z : ℝ) : ℂ) -
      ((1 / 2 * zeroGFFTestCov (T.cl A ω ν) Φ Φ : ℝ) : ℂ) := by
    funext ν
    by_cases hν : T.bd A ω ν
    · have e1 : T.term Φ A ω ν = ee (T.ch ν ω) (T.vl ν) Φ := by
        unfold term E; rw [ite_eq_left hν.1, ite_eq_left hν.2]
      rw [e1, cl_eq hν]
      unfold ee
      congr 3
      refine setIntegral_congr_fun (h.gd ν ω).V_open.measurableSet fun z hz => ?_
      show two (T.vl ν).1 (T.vl ν).2 _ * Φ z = cutMean T A ω z * Φ z
      rw [cutMean_eq h (show z ∈ T.cl A ω ν by rw [Tr.cl_eq hν]; exact hz)]
    · have e1 : T.term Φ A ω ν = 0 := by
        unfold term E
        by_cases h5 : tl A ν ∧ ν ∉ A
        · rw [ite_eq_left h5, ite_eq_right fun h6 => hν ⟨h5, h6⟩]
        · rw [ite_eq_right h5]
      have e2 : T.cl A ω ν = ∅ := ite_eq_right hν
      rw [e1, e2, green_empty]; simp
  rw [e, s3.tsum_eq]; rfl

end CriticalFK.P468

#print axioms CriticalFK.P468.cutMean_sum
