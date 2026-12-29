import CriticalFK.P38RadiusPowerTail
import CriticalFK.P38PointProbability
import CriticalFK.P38PointRadius
import CriticalFK.P1093Cylinders
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-! A fixed number of fresh point-branch steps has a uniformly positive
relative inradius outside an arbitrarily small exceptional event. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P38
open S10 P1093

def ShortRadius (n : ℕ) (δ : ℝ) (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  pointRadius U c 0 n k < δ * conformalRadius U 0

theorem measurable_shortRadius (hF : TwoValuedFamilySpec twoValuedFamily)
    (n : ℕ) (δ : ℝ) : MeasurableLocalProperty (ShortRadius n δ) := by
  intro W
  have hr := measurable_conformalRadius.comp
    ((measurable_ambientPoint hF W n).fst.prodMk (measurable_const (a := (0 : ℂ))))
  have hh0 : Measurable (fun p : Window × ℝ × Fld W => (p.1, (0 : ℂ))) :=
    measurable_fst.prodMk measurable_const
  have h0 := measurable_conformalRadius.comp hh0
  convert (measurable_fst (Lib.N25_1.measurableSet_le_window W)).inter
    (measurableSet_lt hr (h0.const_mul δ)) using 1
  ext p
  by_cases hp : p.1 ≤ W
  · simp only [mem_inter_iff, mem_preimage, Function.comp_apply, mem_ofPred_eq, hp, true_and, ShortRadius, pointRadius,
      ambientPoint_spec hp]
  · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hp, false_and]

theorem shortRadius_one_probability (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (hz : (0 : ℂ) ∈ points U) (c δ : ℝ) :
    (gffLaw U (fun _ => c)) {k | ShortRadius 1 δ U c k} =
      (gffLaw U (fun _ => c))
        {k | SmallPointCell U (rootLayer U c k) 0 (δ * conformalRadius U 0)} := by
  apply measure_congr
  filter_upwards [ae_pointAddress_valid h.1 hU c hz] with k hk
  have he := pointRadius_succ_event (n := 0) (hk 1).2 (δ * conformalRadius U 0)
  have hzero : pointState U c k 0 0 = (U, c) := rfl
  rw [hzero, P202.restrict_self] at he
  exact propext he.symm

theorem finite_product_drop {X : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ)
    (hsmall : X m < δ ^ m * X 0) :
    ∃ i : Fin m, X (i.val + 1) < δ * X i.val := by
  by_contra hn
  have hs : ∀ i < m, δ * X i ≤ X (i + 1) := by
    intro i hi
    exact le_of_not_gt (fun hh => hn ⟨⟨i, hi⟩, hh⟩)
  have hh : ∀ n ≤ m, δ ^ n * X 0 ≤ X n := by
    intro n hnm
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        δ ^ (n + 1) * X 0 = δ * (δ ^ n * X 0) := by ring
        _ ≤ δ * X n := mul_le_mul_of_nonneg_left (ih (by omega)) hδ
        _ ≤ X (n + 1) := hs n (by omega)
  exact not_lt_of_ge (hh m le_rfl) hsmall

theorem finite_radius_probability_le (h : S43.U6_1a) {δ : ℝ} (hδ : 0 ≤ δ)
    {u : ℝ≥0∞}
    (hfresh : ∀ V : Window, S43.BoundedDisk V → (0 : ℂ) ∈ points V → ∀ d : ℝ,
      (gffLaw V (fun _ => d)) {k | ShortRadius 1 δ V d k} ≤ u)
    (m : ℕ) {U : Window} (hU : S43.BoundedDisk U) (hz : (0 : ℂ) ∈ points U) (c : ℝ) :
    (gffLaw U (fun _ => c)) {k | ShortRadius m (δ ^ m) U c k} ≤ (m : ℝ≥0∞) * u := by
  let T := fun (V : Window) (_ : ℝ) (_ : Fld V) => True
  have hT : MeasurableLocalProperty T := by
    intro W
    simpa only [T, and_true, preimage_setOf_eq] using
      (measurable_fst (Lib.N25_1.measurableSet_le_window W) :
        MeasurableSet {p : Window × ℝ × Fld W | p.1 ≤ W})
  have hj (j : ℕ) : (gffLaw U (fun _ => c))
      (pointEvent (ShortRadius 1 δ) 0 j U c) ≤ u := by
    have he := point_event_measure_le h.1 (measurable_shortRadius h.1 1 δ) hT 1 u
      (B := U) (fun V hV _ hzV d => by
        letI := P202.isProbability_gff (P201.adm hV.2) d
        simpa only [one_mul, T, ofPred_true, measure_univ, mul_one] using hfresh V hV hzV d)
      hU le_rfl c hz j
    letI := P202.isProbability_gff (P201.adm hU.2) c
    simpa only [one_mul, pointEvent, T, ofPred_true, measure_univ, mul_one] using he
  have he (j : ℕ) : pointEvent (ShortRadius 1 δ) 0 j U c =
      {k | pointRadius U c 0 (j + 1) k < δ * pointRadius U c 0 j k} := by
    ext k
    simp only [pointEvent, ShortRadius, pointRadius, mem_ofPred_eq, ← pointState_add,
      Nat.add_comm 1 j]
  calc
    _ ≤ (gffLaw U (fun _ => c)) (⋃ i : Fin m, pointEvent (ShortRadius 1 δ) 0 i.val U c) := by
      apply measure_mono
      intro k hk
      obtain ⟨i, hi⟩ := finite_product_drop (X := fun n => pointRadius U c 0 n k) hδ m hk
      exact mem_iUnion.2 ⟨i, by rwa [he]⟩
    _ ≤ ∑' i : Fin m, (gffLaw U (fun _ => c)) (pointEvent (ShortRadius 1 δ) 0 i.val U c) :=
      measure_iUnion_le _
    _ ≤ ∑' _i : Fin m, u := ENNReal.tsum_le_tsum fun i => hj i.val
    _ = (m : ℝ≥0∞) * u := by simp

theorem exists_fresh_radius_lower (h : S43.U6_1a) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ V : Window, S43.BoundedDisk V → (0 : ℂ) ∈ points V → ∀ c : ℝ,
      (gffLaw V (fun _ => c)) {k | ShortRadius m d V c k} ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, α, hα, htail⟩ := exists_root_radius_power_tail h
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : Tendsto (fun n : ℕ => C * (1 / ((n : ℝ) + 1)) ^ α) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hα.ne', mul_zero] using
      (((Real.continuous_rpow_const hα.le).tendsto 0).comp ht).const_mul C
  obtain ⟨n, hn, hn'⟩ := ((ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 64)).and
    (hp.eventually_lt_const (show 0 < ε / ((m : ℝ) + 1) by positivity))).exists
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ ^ m, pow_pos hδ m, ?_⟩
  intro V hV hz c
  apply (finite_radius_probability_le h hδ.le (u := ENNReal.ofReal (ε / ((m : ℝ) + 1)))
    (fun W hW hzW e => ?_) m hV hz c).trans
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    apply ENNReal.ofReal_le_ofReal
    have hmn : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    calc
      (m : ℝ) * (ε / ((m : ℝ) + 1)) = ε * ((m : ℝ) / ((m : ℝ) + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hmn hε.le
      _ = ε := mul_one _
  · rw [shortRadius_one_probability h hW hzW]
    exact (htail W hW 0 hzW e δ hδ hn).trans (ENNReal.ofReal_le_ofReal hn'.le)

#print axioms exists_fresh_radius_lower
end CriticalFK.P38
