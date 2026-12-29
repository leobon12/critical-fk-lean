import CriticalFK.P94Sup
import CriticalFK.P05WholePlaneCeiling
import CriticalFK.P40Reference

/-! A quantitative ceiling: the first-crossing estimate of P05 gives exponential tails in the
level. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal
open LQGMetric DFGPS SupTail
namespace CriticalFK.P94
open P05

/-- Exponential decay in the level, with constants independent of the level. -/
def ExpTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : ℝ → Set Ω) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ b : ℝ, P (E b) ≤ ENNReal.ofReal (C * Real.exp (-(c * b)))

lemma ExpTail.union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A B E : ℝ → Set Ω} (hA : ExpTail P A) (hB : ExpTail P B) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : ∀ b > 0, ∀ᵐ ω ∂P, ω ∈ E b → ω ∈ A (u * b) ∪ B (v * b)) : ExpTail P E := by
  obtain ⟨C, c, hC, hc, hA⟩ := hA
  obtain ⟨D, d, hD, hd, hB⟩ := hB
  have hm : 0 < min (c * u) (d * v) := lt_min (mul_pos hc hu) (mul_pos hd hv)
  refine ⟨1 + C + D, min (c * u) (d * v), by positivity, hm, fun b => ?_⟩
  rcases le_or_gt b 0 with hb | hb
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have h1 : 1 ≤ Real.exp (-(min (c * u) (d * v) * b)) :=
      Real.one_le_exp (by nlinarith)
    nlinarith
  · refine (measure_mono_ae (t := A (u * b) ∪ B (v * b)) (h b hb)).trans ((measure_union_le _ _).trans
      ((add_le_add (hA _) (hB _)).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : Real.exp (-(c * (u * b))) ≤ Real.exp (-(min (c * u) (d * v) * b)) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_left (c * u) (d * v)])
    have h2 : Real.exp (-(d * (v * b))) ≤ Real.exp (-(min (c * u) (d * v) * b)) :=
      Real.exp_le_exp.2 (by nlinarith [min_le_right (c * u) (d * v)])
    nlinarith [Real.exp_pos (-(min (c * u) (d * v) * b)),
      mul_le_mul_of_nonneg_left h1 hC, mul_le_mul_of_nonneg_left h2 hD]

lemma ExpTail.of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : ℝ → Set Ω}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, P (E u) ≤ ENNReal.ofReal (C * Real.exp (-u))) :
    ExpTail P E := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, 1, hC, one_pos, fun b => by simpa only [one_mul] using h b⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- Suprema of normalized circle averages over a compact family of circles. -/
lemma circle_sup_tail (hn : IsNormalizedWPGFF h P) (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z))
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [T2Space T]
    {s : T → ℝ} {x : T → ℂ} (hs : ∀ t, 0 < s t) (cs : Continuous s) (cx : Continuous x) :
    ExpTail P (fun u => {ω | ∃ t, u < |H (s t) (x t) ω|}) := by
  have := hn.1.gaussian.isProbabilityMeasure
  have h1 : ∀ᵐ ω ∂P, H 1 0 ω = 0 := by
    filter_upwards [hn.2, hH.ae_eq 1 one_pos 0] with ω h1 h2
    rw [h2, h1]
  have he (t : T) : (fun ω => H (s t) (x t) ω - H 1 0 ω) =ᵐ[P] H (s t) (x t) := by
    filter_upwards [h1] with ω hω
    rw [hω, sub_zero]
  have hG : IsGaussianProcess (fun t ω => H (s t) (x t) ω) P :=
    (hH.isGaussianProcess hn.1 (fun t : T =>
      ((⟨s t, hs t⟩, x t), (⟨1, show (0 : ℝ) < 1 from one_pos⟩, 0)))).congr he
  apply ExpTail.of_exp
  refine gaussian_sup_tail (fun t => hm _ (hs t) _) hG (fun t => ?_) (ae_of_all _ fun ω => ?_)
  · exact (integral_congr_ae (he t)).symm.trans (hH.integral_sub hn.1 (hs t) one_pos _ _)
  · exact (hH.cont ω).comp_continuous (cs.prodMk cx) (fun t => ⟨hs t, mem_univ _⟩)

theorem whole_square_tail (hn : IsNormalizedWPGFF h P) (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z)) (a : ℂ) {R : ℝ} (hR : 0 < R) :
    ExpTail P (fun b => ceilingBad H (ferniqueBox a R) b) := by
  classical
  have := hn.1.gaussian.isProbabilityMeasure
  let K := ferniqueBox a R
  have hK : IsCompact K := isCompact_ferniqueBox a R
  choose m w hcard hw hnet using fun n =>
    square_internal_net (a := a) hR (ceilingRadius_pos n) (ceilingRadius_le_one n)
  obtain ⟨D, hD, htail⟩ := ceiling_union_tail hn.1 hH hm m w (sq_nonneg _) hcard
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hinit : ExpTail P (fun u => {ω | ∃ t : Icc (0 : ℝ) (3 * Real.log 2) × K, u < |H (Real.exp (-(t.1 : ℝ))) t.2 ω|}) :=
    circle_sup_tail hn hH hm (fun t => Real.exp_pos _)
      (by fun_prop) (by fun_prop)
  have hcell : ExpTail P (fun b => if 0 < b then
      ⋃ n, ⋃ i, ceilingCell H n (w n i) (b + b / 8 + 1) (b - b / 8) else ∅) := by
    refine ⟨D * Real.exp 1, 1 / 8, by positivity, by norm_num, fun b => ?_⟩
    dsimp only
    split_ifs with hb
    · refine (htail _ (by positivity) _).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : b + b / 8 + 1 ≤ Real.exp (b + b / 8) := Real.add_one_le_exp _
      calc
        _ ≤ D * Real.exp (b + b / 8) * Real.exp ((b + b / 8 + 1) - 3 * (b - b / 8)) := by
          gcongr
        _ = D * Real.exp 1 * Real.exp (-(3 / 8 * b)) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2
          ring
        _ ≤ _ := by
          gcongr
          linarith
    · simp
  refine hinit.union hcell (u := 1 / 8) (v := 1) (by norm_num) one_pos fun b hb => ?_
  refine ae_of_all _ fun ω hω => ?_
  by_cases hi : ω ∈ ceilingInitial H K (b / 8)
  · right
    simp only [one_mul, hb, ite_true]
    exact ceiling_bad_subset_cell_union hH K m w hw hnet (by linarith) ⟨hi, hω⟩
  · left
    simp only [ceilingInitial, mem_ofPred_eq, not_forall, not_le] at hi
    obtain ⟨t, ht, x, hx, hi⟩ := hi
    exact ⟨(⟨t, ht⟩, ⟨x, hx⟩), by rwa [one_div_mul_eq_div]⟩

/-- The increment ceiling, uniformly over radii below the coarse radius. -/
theorem whole_increment_tail (hn : IsNormalizedWPGFF h P) (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z)) {K : Set ℂ} (hK : IsCompact K)
    {R : ℝ} (hR : 0 < R) :
    ExpTail P (fun b => {ω | ∃ x ∈ K, ∃ ε ∈ Ioo (0 : ℝ) 1,
      b < H ε x ω - H R x ω - 2 * Real.log (1 / ε)}) := by
  have := hn.1.gaussian.isProbabilityMeasure
  obtain ⟨a, S, hS, hKS⟩ := compact_subset_square hK
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hc : ExpTail P (fun u => {ω | ∃ t : K, u < |H R t ω|}) :=
    circle_sup_tail (s := fun _ : K => R) (x := fun t : K => (t : ℂ)) hn hH hm (fun _ => hR)
      continuous_const continuous_subtype_val
  refine (whole_square_tail hn hH hm a hS).union hc (u := 1 / 2) (v := 1 / 2)
    (by norm_num) (by norm_num) fun b _ => ?_
  refine ae_of_all _ ?_
  rintro ω ⟨x, hx, ε, hε, hh⟩
  by_cases hb : 1 / 2 * b < |H R x ω|
  · exact Or.inr ⟨⟨x, hx⟩, hb⟩
  · left
    refine ⟨-Real.log ε, neg_nonneg.2 (Real.log_nonpos hε.1.le hε.2.le), x, hKS hx, ?_⟩
    rw [neg_neg, Real.exp_log hε.1]
    rw [one_div, Real.log_inv] at hh
    linarith [neg_abs_le (H R x ω)]

end CriticalFK.P94
