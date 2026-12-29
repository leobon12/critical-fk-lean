import CriticalFK.P2164Index
import CriticalFK.P2126Close
import CriticalFK.P2126Weak

/-! P2164: the set of fitting seeds and the corrected mean are Borel, jointly in the sample and the marks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P2164
open I01 P564 P1192 P2126

variable {c : FiniteChartCode} {S : Finset (S12.Address × ℕ)}

theorem fits_free (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) (e : S) :
    Measurable fun w : (PalmSample × MosaicMarks) × (S → ℝ) => w.2 e ∈ freeSeeds c w.1.1 e.1.1 e.1.2 := by
  have h : Measurable fun w : (PalmSample × MosaicMarks) × (S → ℝ) => (w.1.1,w.2 e) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_pi_apply e).comp measurable_snd)
  exact (free_measurable (hS _ e.2) e.1.2).comp h

theorem fits_code (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) (P : ℝ) :
    Measurable fun w : (PalmSample × MosaicMarks) × (S → ℝ) => CodeIs c P (relabel w.1.1 S w.2,w.1.2) := by
  have h1 : Measurable fun w : (PalmSample × MosaicMarks) × (S → ℝ) => (w.1.1,w.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable fun w : (PalmSample × MosaicMarks) × (S → ℝ) => relabel w.1.1 S w.2 := (relabel_measurable hS).comp h1
  have h : Measurable fun w : (PalmSample × MosaicMarks) × (S → ℝ) => (relabel w.1.1 S w.2,w.1.2) := h2.prodMk (measurable_snd.comp measurable_fst)
  exact (code_measurable c P).comp h

/-- The fitting seeds are a Borel set, jointly in the sample and the marks. -/
theorem fits_measurable (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) (P : ℝ) :
    MeasurableSet {w : (PalmSample × MosaicMarks) × (S → ℝ) | w.2 ∈ Fits c S w.1.1 P w.1.2} :=
  measurableSet_setOfPred.2 ((Measurable.forall (fits_free hS)).and (fits_code hS P))

theorem fits_set (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : MeasurableSet (Fits c S x P m) := by
  have h : Measurable fun r : S → ℝ => ((x,m),r) := measurable_prodMk_left
  exact h (fits_measurable hS P)

/-- What the test sees of new seeds r and of a new coin seed. -/
def seen (S : Finset (S12.Address × ℕ)) (x : PalmSample) (w : (S → ℝ) × ℝ) : (S → ℝ) × Bool :=
  (fun e => seedLabel x e.1.1 (w.1 e),decide (w.2 < 1 / 2))

theorem seen_measurable (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) : Measurable fun z : PalmSample × ((S → ℝ) × ℝ) => seen S z.1 z.2 := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun e => ?_) ?_
  · have h : Measurable fun z : PalmSample × ((S → ℝ) × ℝ) => (z.1,z.2.1 e) :=
      measurable_fst.prodMk ((measurable_pi_apply e).comp (measurable_fst.comp measurable_snd))
    exact (label_measurable (hS _ e.2)).comp h
  · have h : Measurable fun u : ℝ => decide (u < 1 / 2) := measurable_to_bool (by
      convert measurableSet_Iio (a := (1:ℝ)/2) using 1
      ext u; simp)
    exact h.comp (measurable_snd.comp measurable_snd)

abbrev pool (S : Finset (S12.Address × ℕ)) : Measure (S → ℝ) := Measure.pi fun _ : S => seedLaw

/-- **The corrected mean as a plain integral.** -/
theorem mean_eq (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) {f : (S → ℝ) × Bool → ℝ} (hf : Measurable f) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    freeMean c S f x P m = (pool S (Fits c S x P m)).toReal⁻¹ *
      ∫ w, (Fits c S x P m ×ˢ univ).indicator (fun w => f (seen S x w)) w ∂(pool S).prod seedLaw := by
  have := seed_prob
  have hA := fits_set hS x P m
  have h1 : Measurable fun (r : S → ℝ) (e : S) => seedLabel x e.1.1 (r e) := measurable_pi_iff.2 fun e => by
    have h : Measurable fun r : S → ℝ => (x,r e) := measurable_const.prodMk (measurable_pi_apply e)
    exact (label_measurable (hS _ e.2)).comp h
  have h2 : Measurable fun u : ℝ => decide (u < 1 / 2) := measurable_to_bool (by
      convert measurableSet_Iio (a := (1:ℝ)/2) using 1
      ext u; simp)
  have e1 : jointLaw c S x P m = (((pool S)[|Fits c S x P m]).prod seedLaw).map (seen S x) := Measure.map_prod_map _ _ h1 h2
  have h3 : Measurable (seen S x) := (h1.comp measurable_fst).prodMk (h2.comp measurable_snd)
  unfold freeMean
  rw [e1, integral_map h3.aemeasurable hf.aestronglyMeasurable, integral_indicator (hA.prod .univ), ← Measure.prod_restrict, Measure.restrict_univ,
    ProbabilityTheory.cond, Measure.prod_smul_left, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

theorem mean_measurable (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) {f : (S → ℝ) × Bool → ℝ} (hf : Measurable f) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => freeMean c S f z.1 P z.2 := by
  have := seed_prob
  have e : (fun z : PalmSample × MosaicMarks => freeMean c S f z.1 P z.2) = fun z => (pool S (Fits c S z.1 P z.2)).toReal⁻¹ *
      ∫ w, (Fits c S z.1 P z.2 ×ˢ univ).indicator (fun w => f (seen S z.1 w)) w ∂(pool S).prod seedLaw := funext fun z => mean_eq hS hf z.1 P z.2
  rw [e]
  refine (measurable_measure_prodMk_left (fits_measurable hS P)).ennreal_toReal.inv.mul ?_
  have h1 : MeasurableSet {q : (PalmSample × MosaicMarks) × ((S → ℝ) × ℝ) | q.2.1 ∈ Fits c S q.1.1 P q.1.2} := by
    have h : Measurable fun q : (PalmSample × MosaicMarks) × ((S → ℝ) × ℝ) => (q.1,q.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact h (fits_measurable hS P)
  have h2 : Measurable fun q : (PalmSample × MosaicMarks) × ((S → ℝ) × ℝ) => f (seen S q.1.1 q.2) := by
    have h : Measurable fun q : (PalmSample × MosaicMarks) × ((S → ℝ) × ℝ) => (q.1.1,q.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact hf.comp ((seen_measurable hS).comp h)
  have h3 := (h2.indicator h1).stronglyMeasurable.integral_prod_right' (ν := (pool S).prod seedLaw)
  convert h3.measurable using 1
  funext z
  refine integral_congr_ae (.of_forall fun w => ?_)
  by_cases h : w.1 ∈ Fits c S z.1 P z.2 <;> simp [Set.indicator, h]

theorem mean_le (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) {f : (S → ℝ) × Bool → ℝ} (hb : ∀ y, |f y| ≤ 1) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : |freeMean c S f x P m| ≤ 1 := by
  have := seed_prob
  have := fair_prob
  have h0 : jointLaw c S x P m univ ≤ 1 := by
    unfold jointLaw
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := fairCoin), mul_one]
    have h1 : Measurable fun (r : S → ℝ) (e : S) => seedLabel x e.1.1 (r e) := measurable_pi_iff.2 fun e => by
      have h : Measurable fun r : S → ℝ => (x,r e) := measurable_const.prodMk (measurable_pi_apply e)
      exact (label_measurable (hS _ e.2)).comp h
    rw [Measure.map_apply h1 .univ]; exact prob_le_one
  have hfin : IsFiniteMeasure (jointLaw c S x P m) := ⟨h0.trans_lt ENNReal.one_lt_top⟩
  have h1 := norm_integral_le_of_norm_le_const (f := f) (μ := jointLaw c S x P m) (C := 1) (.of_forall hb)
  refine h1.trans ?_
  rw [one_mul, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])

end CriticalFK.P2164
