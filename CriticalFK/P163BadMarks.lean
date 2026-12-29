import CriticalFK.P163MarkLocalization
import CriticalFK.P163JumpIntensity
import CriticalFK.P163Ratios

/-! Uniform control of every macroscopic positive mark in a finite surviving
word. The union bound is paid for by the finite-window Lévy intensity. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

def ringTail (P a d ε : ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, if sizeWindow P a d k then ringLaw S03.f k (ringBad ε k) else 0

lemma ringTail_bound (P a d ε : ℝ) (k : ℕ) (hk : sizeWindow P a d k) :
    ringLaw S03.f k (ringBad ε k) ≤ ringTail P a d ε := by
  unfold ringTail
  apply le_iSup_of_le k
  rw [if_pos hk]

lemma ringTail_zero (h : S08.L5_10d) {P : ℕ → ℝ} (hP : ∀ n, 0 < P n)
    (ht : Tendsto P atTop atTop) {a d ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    Tendsto (fun n => ringTail (P n) a d ε) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.2.1 ε hε).eventually_le_const hη)
  filter_upwards [ht.eventually_ge_atTop ((N : ℝ) / a)] with n hn
  refine iSup_le fun k => ?_
  split_ifs with hk
  · apply hN
    have hk' := (lt_div_iff₀ (hP n)).mp hk.1
    have hn' := (div_le_iff₀ ha).mp hn
    exact_mod_cast (show (N : ℝ) ≤ k by nlinarith)
  · exact zero_le

abbrev finiteBad (P δ M a d ε : ℝ) (b : SideLengths) (N : ℕ) : Set (Fin N → Step) :=
  {w | endpointBox P δ M b ((List.ofFn w).map forgetStep) ∧
    ∃ i : Fin N, faceTest (sizeWindow P a d) (ringBad ε) (w i)}

def sequenceBad (P δ M a d ε : ℝ) (b : SideLengths) (h : ℝ≥0) : Set PeelingSequence :=
  let N := ⌊F05.peelingTime P * (h : ℝ)⌋₊
  wordRead N ⁻¹' finiteBad P δ M a d ε b N ∩ survives N

lemma measurableSet_sequenceBad (P δ M a d ε : ℝ) (b : SideLengths) (h : ℝ≥0) :
    MeasurableSet (sequenceBad P δ M a d ε b h) := by
  exact ((measurable_wordRead _) MeasurableSet.of_discrete).inter (measurableSet_survives _)

lemma sequenceBad_law (h1 : S08.L5_10b) (P δ M a d ε : ℝ) (b : SideLengths) (h : ℝ≥0) :
    peelingSequenceLaw b (sequenceBad P δ M a d ε b h) =
      peelWordLaw b ⌊F05.peelingTime P * (h : ℝ)⌋₊
        (finiteBad P δ M a d ε b ⌊F05.peelingTime P * (h : ℝ)⌋₊) := by
  rw [← surviving_word_law (h1.2.2.1 b), Measure.map_apply (measurable_wordRead _)
    MeasurableSet.of_discrete, Measure.restrict_apply
      ((measurable_wordRead _) MeasurableSet.of_discrete)]
  rfl

lemma finiteBad_bound (h1 : S08.E5_1) (h2 : S08.L5_10d)
    {P a d : ℝ} (hP : 0 < P) (ha : 0 < a) (δ M C : ℝ) (b : SideLengths)
    (hc : ∀ e : SideLengths, (e.left : ℝ) / P ∈ Icc δ M →
      (e.right : ℝ) / P ∈ Icc δ M → S03.f e.perimeter / S03.f b.perimeter ≤ C)
    (N : ℕ) (ε : ℝ) :
    peelWordLaw b N (finiteBad P δ M a d ε b N) ≤
      ringTail P a d ε * ENNReal.ofReal C *
        ((N : ℝ≥0∞) * rawMoveLaw S03.cStar S03.f S03.gTilde
          {x | (x.2 : ℝ) / P ∈ Ioo a d}) := by
  have he : finiteBad P δ M a d ε b N = ⋃ i : Fin N,
      {w | endpointBox P δ M b ((List.ofFn w).map forgetStep) ∧
        faceTest (sizeWindow P a d) (ringBad ε) (w i)} := by
    ext w; simp only [finiteBad, mem_setOf_eq, mem_iUnion]; aesop
  rw [he]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin N, ringTail P a d ε * (ENNReal.ofReal C *
        rawMoveLaw S03.cStar S03.f S03.gTilde {x | (x.2 : ℝ) / P ∈ Ioo a d}) :=
      Finset.sum_le_sum fun i _ => localized_mark_bound h1 h2 hP ha δ M C b hc N i
        (ringTail_bound P a d ε)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring

theorem sequenceBad_zero (h1 : S08.E5_1) (h2 : S08.L5_10e)
    (h3 : S08.L5_10b) (h4 : S08.L5_10d)
    {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} (hs : ConvergingStarts P b z)
    (h : ℝ≥0) {δ M a d ε : ℝ} (hδ : 0 < δ) (hM : δ < M)
    (ha : 0 < a) (had : a < d) (hε : 0 < ε) :
    Tendsto (fun n => peelingSequenceLaw (b n)
      (sequenceBad (P n) δ M a d ε (b n) h)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := bounded_likelihoods_of h2 P b z hs δ M hδ hM
  obtain ⟨D, hD, hd⟩ := reference_count_bound h1 h2 hs.1 hs.2.1 h ha had
  have hr := ringTail_zero h4 (d := d) (fun n => zero_lt_one.trans (hs.1 n)) hs.2.1 ha hε
  have ht := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal C * D) hr (Or.inr
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD))
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hc 1 zero_lt_one, hd] with n hn hd
  rw [sequenceBad_law h3]
  refine (finiteBad_bound h1 h4 (zero_lt_one.trans (hs.1 n)) ha δ M C (b n)
    (fun e hl hr => (hn e hl hr).1) _ ε).trans ?_
  calc
    _ ≤ ringTail (P n) a d ε * ENNReal.ofReal C * D := by gcongr
    _ = _ := mul_assoc _ _ _

#print axioms sequenceBad_zero
end CriticalFK.P163
