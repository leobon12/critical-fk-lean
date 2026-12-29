import CriticalFK.P145Stopped
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-! A single increasing family of compact tests for each terminal size.
The thresholds and horizon are allowed to depend on the error. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P145
open S07

def positiveBox (n : ℕ) : Set (ℝ × ℝ) :=
  Ioo (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ
    Ioo (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)

def smallTest (δ : ℝ) (n : ℕ) : JumpTest where
  horizon := n + 1
  threshold := 1 / ((n : ℝ) + 1)
  preSet := positiveBox n
  postSet := positiveBox n ∩ {p | p.1 + p.2 < δ}
  sizeSet := univ
  side := .left

theorem closure_positiveBox_subset (n : ℕ) :
    closure (positiveBox n) ⊆
      Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ
        Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
  apply closure_minimal
  · exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  · exact isClosed_Icc.prod isClosed_Icc

theorem smallTest_admissible (δ : ℝ) (n : ℕ) : AdmissibleTest (smallTest δ n) := by
  have hc : IsCompact (closure (positiveBox n)) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_positiveBox_subset n)
  have hs : closure ((smallTest δ n).postSet) ⊆ closure (positiveBox n) :=
    closure_mono inter_subset_left
  have hp : closure (positiveBox n) ⊆ F04.positiveQuadrant := by
    intro p hp
    obtain ⟨h1, h2⟩ := closure_positiveBox_subset n hp
    exact ⟨lt_of_lt_of_le (by positivity) h1.1, lt_of_lt_of_le (by positivity) h2.1⟩
  exact ⟨by dsimp [smallTest]; positivity, isOpen_Ioo.prod isOpen_Ioo,
    (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt (continuous_fst.add continuous_snd)
      continuous_const), isOpen_univ, hc, hc.of_isClosed_subset isClosed_closure hs, hp,
    hs.trans hp⟩

theorem positiveBox_mono : Monotone positiveBox := by
  intro n m h p hp
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnm : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  have hi := one_div_le_one_div_of_le hn hnm
  exact ⟨⟨hi.trans_lt hp.1.1, hp.1.2.trans_le hnm⟩,
    ⟨hi.trans_lt hp.2.1, hp.2.2.trans_le hnm⟩⟩

theorem eventually_positiveBox {p : ℝ × ℝ} (hp : p ∈ F04.positiveQuadrant) :
    ∀ᶠ n in atTop, p ∈ positiveBox n := by
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (max p.1 p.2)
  filter_upwards [h0.eventually (gt_mem_nhds hp.1), h0.eventually (gt_mem_nhds hp.2),
    eventually_ge_atTop N] with n h1 h2 hn
  have hu : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨⟨h1, by linarith [le_max_left p.1 p.2]⟩,
    ⟨h2, by linarith [le_max_right p.1 p.2]⟩⟩

theorem smallTest_selected_mono (δ : ℝ) (v : CornerPath) {n m : ℕ} (hnm : n ≤ m)
    {t : ℝ≥0} (ht : Selected (smallTest δ n) v t) : Selected (smallTest δ m) v t := by
  have hbox := positiveBox_mono hnm
  have hi : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  refine ⟨ht.1.trans ?_, ht.2.1, hi.trans_lt ht.2.2.1,
    ⟨hbox ht.2.2.2.1.1, ht.2.2.2.1.2⟩, hbox ht.2.2.2.2.1, mem_univ _⟩
  change (n : ℝ≥0) + 1 ≤ (m : ℝ≥0) + 1
  exact_mod_cast Nat.add_le_add_right hnm 1

theorem smallTest_event_iff (δ : ℝ) (n : ℕ) (v : CornerPath) :
    (selectedStop (smallTest δ n) v < v.1 ∧
      perimeter v (selectedStop (smallTest δ n) v).toNNReal < δ) ↔
    ∃ t, Selected (smallTest δ n) v t := by
  constructor
  · intro h
    exact ((selectedStop_lt_iff _ _ _).1 h.1).imp fun _ ht => ht.1
  · intro h
    have hs : selectedStop (smallTest δ n) v < v.1 :=
      (selectedStop_lt_iff _ _ _).2 (h.imp fun t ht => ⟨ht, ht.2.1.2.1⟩)
    have ht := selectedStop_spec _ _ (smallTest_admissible δ n).1 hs
    refine ⟨hs, ?_⟩
    simpa [smallTest, F04.translatedPath, perimeter] using ht.2.2.2.1.2

theorem eventually_smallTest_selected {v : CornerPath} (hv : CornerRegular v)
    {t : ℝ≥0} (ht : IsJump v (t, .left)) {δ : ℝ} (hδ : perimeter v t < δ) :
    ∀ᶠ n in atTop, Selected (smallTest δ n) v t := by
  have hpre : Function.leftLim v.2.val t ∈ F04.positiveQuadrant := by
    rw [leftLim_pair]
    exact ⟨hv.2.2.2.2.1 .left t ht.1 ht.2.1,
      hv.2.2.2.2.1 .right t ht.1 ht.2.1⟩
  obtain ⟨N, hN⟩ := exists_nat_ge t
  filter_upwards [eventually_positiveBox hpre,
    eventually_positiveBox (hv.2.2.2.1 t ht.2.1),
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (abs_pos.2 ht.2.2)), eventually_ge_atTop N] with n hp hpost hsize hn
  refine ⟨?_, ht, hsize, ⟨?_, ?_⟩, hp, mem_univ _⟩
  · change t ≤ (n : ℝ≥0) + 1
    have hn' : (N : ℝ≥0) ≤ n := by exact_mod_cast hn
    exact hN.trans (hn'.trans (le_add_of_nonneg_right zero_le))
  · change (0 : ℝ × ℝ) + v.2.val t ∈ positiveBox n
    simpa only [zero_add] using hpost
  · simpa [F04.translatedPath, perimeter] using hδ

/-- Reduction of the fourth clause to actual small post-perimeter jumps.
This lemma is measure-theoretic; its jump-existence input is proved separately. -/
theorem smallTest_exhaustion {Q : Measure CornerPath} [IsProbabilityMeasure Q]
    (hreg : ∀ᵐ v ∂Q, CornerRegular v) {δ : ℝ}
    (hj : ∀ᵐ v ∂Q, ∃ t, IsJump v (t, .left) ∧ perimeter v t < δ)
    {η : ℝ} (hη : 0 < η) :
    ∃ q, AdmissibleTest q ∧ Q {v | selectedStop q v < v.1 ∧
      perimeter v (selectedStop q v).toNNReal < δ} > 1 - ENNReal.ofReal η := by
  let A : ℕ → Set CornerPath := fun n => {v | selectedStop (smallTest δ n) v < v.1 ∧
    perimeter v (selectedStop (smallTest δ n) v).toNNReal < δ}
  have hm : ∀ n, MeasurableSet (A n) := fun n =>
    measurable_selectedSmall _ (smallTest_admissible δ n) δ
  have ha : Monotone A := by
    intro n m h v hv
    obtain ⟨t, ht⟩ := (smallTest_event_iff δ n v).1 hv
    exact (smallTest_event_iff δ m v).2 ⟨t, smallTest_selected_mono δ v h ht⟩
  have hfull : Q (⋃ n, A n) = 1 := by
    rw [← measure_univ (μ := Q)]
    apply (ae_iff_measure_eq (MeasurableSet.iUnion hm).nullMeasurableSet).1
    filter_upwards [hreg, hj] with v hv ⟨t, ht, hδ⟩
    obtain ⟨n, hn⟩ := (eventually_smallTest_selected hv ht hδ).exists
    exact mem_iUnion.2 ⟨n, (smallTest_event_iff δ n v).2 ⟨t, hn⟩⟩
  have hsup : (⨆ n, Q (A n)) = 1 := by rw [← ha.measure_iUnion]; exact hfull
  have hlt : 1 - ENNReal.ofReal η < (1 : ℝ≥0∞) :=
    ENNReal.sub_lt_self ENNReal.one_ne_top (by norm_num) ((ENNReal.ofReal_pos.2 hη).ne')
  have hlt' : 1 - ENNReal.ofReal η < ⨆ n, Q (A n) := by simpa only [hsup] using hlt
  rw [lt_iSup_iff] at hlt'
  obtain ⟨n, hn⟩ := hlt'
  exact ⟨smallTest δ n, smallTest_admissible δ n, hn⟩

#print axioms smallTest_exhaustion
end CriticalFK.P145
