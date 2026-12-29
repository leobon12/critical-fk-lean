import CriticalFK.P163PrefixObservations
import CriticalFK.P163CornerDensity
import CriticalFK.P163Boxes

/-! Products of finitely many surviving observations reduce to one surviving
prefix, at the largest cut that actually occurs in the product. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08

lemma stopVector_stopVector {h H : ℝ≥0} (hh : h ≤ H) (p : VectorPath) :
    stopVector h (stopVector H p) = stopVector h p := by
  ext t i
  simp only [P162.stopVector_eval, min_assoc, min_eq_left hh]

lemma compact_of_stop {p : VectorPath} {h : ℝ≥0} {δ M : ℝ}
    (hb : CompactSurvival h δ M (stopVector h p)) : CompactSurvival h δ M p := by
  apply compact_of_values
  intro t ht i
  have hh := hb t ht i
  have he : (stopVector h p) t i ∈ Icc δ M := ⟨hh.1, hh.2.1⟩
  simpa only [P162.stopVector_eval, min_eq_left ht] using he

lemma rawStopped_ae_stop_continuous (h1 : S07.L5_1) (z : ℝ × ℝ) (H h : ℝ≥0) :
    ∀ᵐ p ∂(rawLimitLaw z).map (stopVector H), ContinuousAt (stopVector h) p := by
  rw [← rawStoppedLaw]
  apply (ae_map_iff (measurable_rawStopped _ _).aemeasurable
    (measurableSet_of_continuousAt (stopVector h))).mpr
  filter_upwards [F04.Markov.raw_ae_continuousAt h1.1 (min h H)] with w hw
  apply continuousAt_stopVector
  have he : (fun t => rawStopped z H w t) =
      fun t => P162.pairVector (z + w.val (min t H)) := by
    funext t
    rw [P162.vector_eq_pair, rawStopped_eval]
  rw [he]
  have hm : ContinuousAt (fun t : ℝ≥0 => min t H) h :=
    continuousAt_id.min continuousAt_const
  have hc := hw.comp (f := fun t : ℝ≥0 => min t H) hm
  exact P162.continuous_pairVector.continuousAt.comp
    (continuousAt_const.add hc)

def jointTest {ι : Type*} (I : Finset ι) (h : ι → ℝ≥0)
    (F : ι → VectorPath → ℝ) (k : ι → ℕ) (p : VectorPath) : ℝ :=
  ∏ i ∈ I, F i (stopVector (h i) p) ^ k i

lemma measurable_jointTest {ι : Type*} (I : Finset ι) (h : ι → ℝ≥0)
    {F : ι → VectorPath → ℝ} (hF : ∀ i, Measurable (F i)) (k : ι → ℕ) :
    Measurable (jointTest I h F k) :=
  Finset.measurable_prod I fun i _ =>
    ((hF i).comp (P162.measurable_stopVector _)).pow_const _

lemma jointTest_mem {ι : Type*} (I : Finset ι) (h : ι → ℝ≥0)
    {F : ι → VectorPath → ℝ} (hF : ∀ i x, F i x ∈ Icc 0 1) (k : ι → ℕ)
    (p : VectorPath) : jointTest I h F k p ∈ Icc 0 1 := by
  constructor
  · exact Finset.prod_nonneg fun i _ => pow_nonneg (hF i _).1 _
  · exact Finset.prod_le_one₀ (fun i _ => pow_nonneg (hF i _).1 _)
      (fun i _ => pow_le_one₀ (hF i _).1 (hF i _).2)

lemma jointTest_support {ι : Type*} [DecidableEq ι] {I : Finset ι} {h : ι → ℝ≥0}
    {F : ι → VectorPath → ℝ} {k : ι → ℕ} {j : ι} (hj : j ∈ I) (hk : k j ≠ 0)
    {δ M : ℝ} (hs : ∀ x, F j x ≠ 0 → CompactSurvival (h j) δ M x)
    {p : VectorPath} (hp : jointTest I h F k p ≠ 0) : CompactSurvival (h j) δ M p := by
  apply compact_of_stop
  apply hs
  intro he
  apply hp
  apply Finset.prod_eq_zero hj
  simp [he, hk]

lemma peelingObservation_prod {ι : Type*} [DecidableEq ι]
    {I : Finset ι} {h : ι → ℝ≥0} (F : ι → VectorPath → ℝ) (k : ι → ℕ)
    {j : ι} (hj : j ∈ I) (hk : k j ≠ 0) (hmax : ∀ i ∈ I, h i ≤ h j)
    {P : ℝ} (hP : 1 < P) (b : SideLengths) (w : PeelingSequence) :
    (∏ i ∈ I, peelingObservation P b (h i) (F i) w ^ k i) =
      peelingObservation P b (h j) (jointTest I h F k) w := by
  have hle : ∀ i ∈ I, ⌊F05.peelingTime P * (h i : ℝ)⌋₊ ≤
      ⌊F05.peelingTime P * (h j : ℝ)⌋₊ := fun i hi =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hmax i hi) (clock_pos hP).le)
  by_cases hw : w ∈ survives ⌊F05.peelingTime P * (h j : ℝ)⌋₊
  · rw [peelingObservation, indicator_of_mem hw]
    apply Finset.prod_congr rfl
    intro i hi
    rw [peelingObservation, indicator_of_mem (survives_mono (hle i hi) hw),
      stopVector_stopVector (hmax i hi)]
  · rw [peelingObservation, indicator_of_notMem hw]
    apply Finset.prod_eq_zero hj
    simp [peelingObservation, indicator_of_notMem hw, hk]

lemma cornerObservation_prod {ι : Type*} [DecidableEq ι]
    {I : Finset ι} {h : ι → ℝ≥0} (F : ι → VectorPath → ℝ) (k : ι → ℕ)
    {j : ι} (hj : j ∈ I) (hk : k j ≠ 0) (hmax : ∀ i ∈ I, h i ≤ h j)
    (v : S07.CornerPath) :
    (∏ i ∈ I, cornerObservation (h i) (F i) v ^ k i) =
      cornerObservation (h j) (jointTest I h F k) v := by
  by_cases hv : v ∈ {v : S07.CornerPath | (h j : ℝ≥0∞) < v.1}
  · rw [cornerObservation, indicator_of_mem hv]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' : v ∈ {v : S07.CornerPath | (h i : ℝ≥0∞) < v.1} :=
      (ENNReal.coe_le_coe.mpr (hmax i hi)).trans_lt hv
    rw [cornerObservation, indicator_of_mem hi', stopVector_stopVector (hmax i hi)]
  · rw [cornerObservation, indicator_of_notMem hv]
    apply Finset.prod_eq_zero hj
    simp [cornerObservation, indicator_of_notMem hv, hk]

#print axioms peelingObservation_prod
#print axioms rawStopped_ae_stop_continuous
end CriticalFK.P163
