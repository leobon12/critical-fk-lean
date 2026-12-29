import CriticalFK.P38CrossingDefs
import CriticalFK.P38PointProbability

/-! Transfer a fresh-field inequality through the first conformal-radius
crossing. All earlier radius tests remain in the exploration record. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P38
open S10 P1022 P1093

theorem pointChild_probability_le (hF : TwoValuedFamilySpec twoValuedFamily)
    {R S : (V : Window) → ℝ → Fld V → Prop}
    (hR : MeasurableLocalProperty R) (hS : MeasurableLocalProperty S)
    (p : ℝ≥0∞)
    (hp : ∀ V : Window, P25.BoundedDisk V → (0 : ℂ) ∈ points V → ∀ d : ℝ,
      (gffLaw V (fun _ => d)) {k | R V d k} ≤
        p * (gffLaw V (fun _ => d)) {k | S V d k})
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) (hz : (0 : ℂ) ∈ points U) :
    (gffLaw U (fun _ => c)) {k | PointChild R 0 U c k} ≤
      p * (gffLaw U (fun _ => c)) {k | PointChild S 0 U c k} := by
  have he := point_event_measure_le hF hR hS 1 p (B := U)
    (fun V hV _ hz d => by simpa only [one_mul] using hp V hV hz d) hU le_rfl c hz 1
  have hc (T : (V : Window) → ℝ → Fld V → Prop) :
      (gffLaw U (fun _ => c)) (pointEvent T 0 1 U c) =
        (gffLaw U (fun _ => c)) {k | PointChild T 0 U c k} := by
    apply measure_congr
    filter_upwards [ae_pointAddress_valid hF hU c hz] with k hk
    exact propext (pointChild_iff (hk 1).2).symm
  simpa only [one_mul, hc] using he

theorem firstHit_probability_le (hF : TwoValuedFamilySpec twoValuedFamily)
    (a : ℝ) {R S : (V : Window) → ℝ → Fld V → Prop}
    (hR : MeasurableLocalProperty R) (hS : MeasurableLocalProperty S)
    (p : ℝ≥0∞)
    (hp : ∀ V : Window, P25.BoundedDisk V → (0 : ℂ) ∈ points V → ∀ d : ℝ,
      conformalRadius V 0 ≤ a →
      (gffLaw V (fun _ => d)) {k | R V d k} ≤
        p * (gffLaw V (fun _ => d)) {k | S V d k})
    (j : ℕ) {U : Window} (hU : P25.BoundedDisk U) (c : ℝ)
    (hz : (0 : ℂ) ∈ points U) :
    (gffLaw U (fun _ => c)) {k | FirstHit a R j U c k} ≤
      p * (gffLaw U (fun _ => c)) {k | FirstHit a S j U c k} := by
  induction j generalizing U c with
  | zero =>
    by_cases hr : conformalRadius U 0 ≤ a
    · simpa only [FirstHit, hr, true_and] using hp U hU hz c hr
    · simp only [FirstHit, hr, false_and, ofPred_false, measure_empty, mul_zero, le_refl]
  | succ j ih =>
    by_cases hr : a < conformalRadius U 0
    · simp only [FirstHit, hr, true_and]
      exact pointChild_probability_le hF (measurable_firstHit hF a hR j)
        (measurable_firstHit hF a hS j) p (fun V hV hzV d => ih hV d hzV) hU c hz
    · simp only [FirstHit, hr, false_and, ofPred_false, measure_empty, mul_zero, le_refl]

theorem crossing_probability_le (hF : S43.U6_1a) {a : ℝ} (ha : 0 < a)
    {R : (V : Window) → ℝ → Fld V → Prop} (hR : MeasurableLocalProperty R)
    (p : ℝ≥0∞)
    (hp : ∀ V : Window, P25.BoundedDisk V → (0 : ℂ) ∈ points V → ∀ d : ℝ,
      conformalRadius V 0 ≤ a → (gffLaw V (fun _ => d)) {k | R V d k} ≤ p)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) (hz : (0 : ℂ) ∈ points U) :
    (gffLaw U (fun _ => c)) {k |
      R (pointState U c k 0 (radiusStop a U c k)).1
        (pointState U c k 0 (radiusStop a U c k)).2
        (restrictField (pointState U c k 0 (radiusStop a U c k)).1 k)} ≤ p := by
  let μ := gffLaw U (fun _ => c)
  let T := fun (V : Window) (_ : ℝ) (_ : Fld V) => True
  have hT : MeasurableLocalProperty T := by
    intro W
    simpa only [T, and_true, preimage_setOf_eq] using
      (measurable_fst (Lib.N25_1.measurableSet_le_window W) :
        MeasurableSet {p : Window × ℝ × Fld W | p.1 ≤ W})
  let A := fun j => {k : Fld U | FirstHit a R j U c k}
  let B := fun j => {k : Fld U | FirstHit a T j U c k}
  have hv := ae_pointAddress_valid hF.1 hU c hz
  have hc := ae_crossing_exists hF ha hU c hz
  have hB (j : ℕ) : MeasurableSet (B j) :=
    localProperty_at (measurable_firstHit hF.1 a hT j) U c
  have hdis : Pairwise (fun i j => AEDisjoint μ (B i) (B j)) := by
    intro i j hij
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hv] with k hk hboth
    exact hij (crossing_unique
      ((firstHit_iff a T i (fun n => (hk n).2)).1 hboth.1).1
      ((firstHit_iff a T j (fun n => (hk n).2)).1 hboth.2).1)
  have hprob (j : ℕ) : μ (A j) ≤ p * μ (B j) := by
    apply firstHit_probability_le hF.1 a hR hT p _ j hU c hz
    intro V hV hzV d hr
    letI := P202.isProbability_gff (P202.admissible_of_dirichlet (Or.inl hV)) d
    simpa only [T, ofPred_true, measure_univ, mul_one] using hp V hV hzV d hr
  have hsum : (∑' j, μ (B j)) ≤ 1 := by
    letI := P202.isProbability_gff (P202.admissible_of_dirichlet (Or.inl hU)) c
    rw [← measure_iUnion₀ hdis (fun j => (hB j).nullMeasurableSet)]
    exact prob_le_one
  have hread : μ {k | R (pointState U c k 0 (radiusStop a U c k)).1
      (pointState U c k 0 (radiusStop a U c k)).2
      (restrictField (pointState U c k 0 (radiusStop a U c k)).1 k)} = μ (⋃ j, A j) := by
    apply measure_congr
    filter_upwards [hv, hc] with k hk he
    apply propext
    simp only [mem_ofPred_eq, mem_iUnion, A]
    simp_rw [firstHit_iff a R _ (fun n => (hk n).2), crossing_iff_stop he]
    constructor
    · intro hr
      exact ⟨radiusStop a U c k, rfl, hr⟩
    · rintro ⟨j, hj, hr⟩
      rwa [← hj] at hr
  rw [hread]
  calc
    μ (⋃ j, A j) ≤ ∑' j, μ (A j) := measure_iUnion_le _
    _ ≤ ∑' j, p * μ (B j) := ENNReal.tsum_le_tsum hprob
    _ = p * ∑' j, μ (B j) := ENNReal.tsum_mul_left
    _ ≤ p * 1 := mul_le_mul le_rfl hsum bot_le bot_le
    _ = p := mul_one _

#print axioms crossing_probability_le
end CriticalFK.P38
