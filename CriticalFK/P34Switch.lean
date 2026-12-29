import CriticalFK.P34LogTail
import CriticalFK.P161
import CriticalFK.S08StatementsCauchy
import CriticalFK.S09StatementsSwitches

/-! Page 77, `S09.U5_14a`, from the two statements which describe the peeling walk:
the exact law (through the disk equation `S03.E3_3`) and the logarithmic tails `S08.L5_10e`. -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.P34

/-- The increment of the coordinate `a`: zero when the other side moves. -/
def sideStep (a : F14.Side) (x : S08.RawMove) : ℤ := if x.1 = a then x.2 else 0

lemma coord_eq {n : ℕ} (w : Fin n → S08.RawMove) (a : F14.Side) (k : ℕ) :
    S09.rawCoordinate w a k = ((F05.wordPrefix (fun i => sideStep a (w i)) k : ℤ) : ℝ) := by
  unfold F05.wordPrefix
  push_cast
  cases a
  · change (S08.wordVector w k).1 = _
    rw [S08.wordVector, Prod.fst_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h : w i with ⟨_ | _, d⟩ <;> split_ifs <;> simp [S08.rawVector, sideStep]
  · change (S08.wordVector w k).2 = _
    rw [S08.wordVector, Prod.snd_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h : w i with ⟨_ | _, d⟩ <;> split_ifs <;> simp [S08.rawVector, sideStep]

lemma coord_seq (w : ℕ → S08.RawMove) (a : F14.Side) {k N : ℕ} (h : k ≤ N) :
    S09.rawCoordinate (fun i : Fin N => w i) a k =
      ((∑ i ∈ Finset.range k, sideStep a (w i) : ℤ) : ℝ) := by
  rw [coord_eq]
  congr 1
  unfold F05.wordPrefix
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then sideStep a (w i) else 0) N,
    ← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

abbrev sw : ℤ → ℝ := S08.sideWeight S03.cStar S03.f S03.gTilde
abbrev moveLaw : Measure S08.RawMove := S08.rawMoveLaw S03.cStar S03.f S03.gTilde

lemma sw_nonneg (hr : S03.E3_3) (d : ℤ) : 0 ≤ sw d := by
  have hc := P75.cStar_pos
  unfold sw S08.sideWeight
  split_ifs
  · exact mul_nonneg (by positivity) (P161.f_pos hr _).le
  · refine div_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)) (by norm_num)
    exact ENNReal.toReal_nonneg

lemma measurable_sideStep (a : F14.Side) : Measurable (sideStep a) := measurable_of_countable _

/-- The law of one step of the coordinate `a`. -/
lemma exists_stepPMF (hr : S03.E3_3) (a : F14.Side) : ∃ p : PMF ℤ,
    p.toMeasure = moveLaw.map (sideStep a) ∧ ∀ d ≠ 0, (p d).toReal = sw d := by
  have := P161.rawMove_probability hr
  have : IsProbabilityMeasure (moveLaw.map (sideStep a)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sideStep a).aemeasurable).2 inferInstance
  refine ⟨(moveLaw.map (sideStep a)).toPMF, Measure.toPMF_toMeasure _, fun d hd => ?_⟩
  rw [Measure.toPMF_apply, Measure.map_apply (measurable_sideStep a) (measurableSet_singleton d)]
  have e : sideStep a ⁻¹' {d} = {(a, d)} := by
    ext ⟨s, x⟩
    simp only [mem_preimage, mem_singleton_iff, sideStep, Prod.mk.injEq]
    split_ifs with h
    · simp [h]
    · simp [h, Ne.symm hd]
  rw [e, P161.rawMove_singleton]
  exact ENNReal.toReal_ofReal (sw_nonneg hr d)

lemma word_map (hr : S03.E3_3) (a : F14.Side) {p : PMF ℤ}
    (hp : p.toMeasure = moveLaw.map (sideStep a)) (n : ℕ) :
    (S09.rawCriticalWordLaw n).map (fun w i => sideStep a (w i)) = F05.wordMeasure p n := by
  have := P161.rawMove_probability hr
  have hP : IsProbabilityMeasure (moveLaw.map (sideStep a)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sideStep a).aemeasurable).2 inferInstance
  have (_ : Fin n) : SigmaFinite (moveLaw.map (sideStep a)) := inferInstance
  unfold F05.wordMeasure
  rw [hp]
  exact Measure.pi_map_pi (μ := fun _ : Fin n => moveLaw) (f := fun _ => sideStep a)
    fun _ => (measurable_sideStep a).aemeasurable

/-- **`S09.U5_14a`**, page 77, from the law of the peeling walk. -/
theorem U5_14a_of (hr : S03.E3_3) (h2 : S08.L5_10e) : S09.U5_14a := by
  obtain ⟨hseq, hmarg, htail, ⟨C₀, -, hmean⟩, -⟩ := h2
  constructor
  · intro η hη
    have one (a : F14.Side) : ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
        (S09.rawCriticalWordLaw n {w | S09.survivesAtTop w a}).toReal ≤
          C * (n : ℝ) ^ (-(1 / 2 : ℝ) + η) := by
      obtain ⟨p, hp, hpd⟩ := exists_stepPMF hr a
      have hratio (sign : Bool) : Tendsto (fun j : ℕ =>
          (p (if sign then (j : ℤ) else -(j : ℤ))).toReal / (Real.log j / (j : ℝ) ^ 2)) atTop
          (𝓝 (1 / Real.pi ^ 2)) := by
        have h := (htail sign).const_mul (1 / Real.pi ^ 2)
        rw [mul_one] at h
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with j hj
        have hj' : (1 : ℝ) < j := by exact_mod_cast hj
        have hl := (Real.log_pos hj').ne'
        have hπ := Real.pi_pos.ne'
        rw [hpd _ (by split_ifs <;> omega)]
        field_simp
      have hm : ∃ C : ℝ, ∀ K : ℕ,
          |∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * (p d).toReal| ≤ C := by
        refine ⟨C₀, fun K => ?_⟩
        rw [Finset.sum_congr rfl fun (d : ℤ) _ => show (d : ℝ) * (p d).toReal = (d : ℝ) * sw d by
          rcases eq_or_ne d 0 with rfl | hd
          · simp
          · rw [hpd d hd]]
        exact (hmean K).1
      obtain ⟨C, hC, H⟩ := log_tail_survival p (1 / Real.pi ^ 2) (by positivity) (by simpa using hratio true)
        (by simpa using hratio false) hm η hη
      refine ⟨C, hC, fun n hn => ?_⟩
      refine le_trans (le_of_eq ?_) (H n hn)
      rw [← word_map hr a hp, Measure.map_apply (measurable_of_countable _)
        (Set.to_countable _).measurableSet]
      congr 2
      ext w
      simp only [mem_preimage, mem_ofPred_eq, S09.survivesAtTop]
      exact forall₂_congr fun k _ => by rw [coord_eq]; exact Int.cast_nonneg_iff
    obtain ⟨C₁, h1, H1⟩ := one .left
    obtain ⟨C₂, h2, H2⟩ := one .right
    refine ⟨C₁ + C₂, by positivity, fun a n hn => ?_⟩
    have hx : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) + η) := by positivity
    change _ ≤ (C₁ + C₂) * (n : ℝ) ^ (-(1 / 2 : ℝ) + η)
    cases a
    · exact (H1 n hn).trans (mul_le_mul_of_nonneg_right (by linarith) hx)
    · exact (H2 n hn).trans (mul_le_mul_of_nonneg_right (by linarith) hx)
  · -- a first step of size `-2` is an unsuccessful loss
    have hprob := P161.rawMove_probability hr
    have hδ : 0 < sw (-2) := by
      have hc := P75.cStar_pos
      have e : sw (-2) = S03.cStar⁻¹ ^ 2 * S03.f 0 := rfl
      rw [e]; exact mul_pos (by positivity) (P161.f_pos hr 0)
    refine ⟨min (sw (-2)) (1 / 2), lt_min hδ (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun a => ?_⟩
    let μ := S08.rawSequenceLaw
    let π (n : ℕ) (w : S08.RawSequence) : Fin n → S08.RawMove := fun i => w i
    have hπ (n : ℕ) : Measurable (π n) := Measurable.of_eval fun i => measurable_pi_apply _
    let E (n : ℕ) : Set (Fin (n + 1) → S08.RawMove) := {w |
      S09.rawCoordinate w a (n + 1) = -1 ∧ ∀ k ≤ n, 0 ≤ S09.rawCoordinate w a k}
    have hE (n : ℕ) : MeasurableSet (E n) := (Set.to_countable _).measurableSet
    have hmass (n : ℕ) : S09.rawCriticalWordLaw (n + 1) (E n) = μ (π (n + 1) ⁻¹' E n) := by
      rw [← Measure.map_apply (hπ _) (hE n)]
      exact congrArg (fun ν => ν (E n)) (hmarg (n + 1)).symm
    have hmem (n : ℕ) (w : S08.RawSequence) (hw : w ∈ π (n + 1) ⁻¹' E n) :
        (((∑ i ∈ Finset.range (n + 1), sideStep a (w i) : ℤ) : ℝ) = -1) ∧
          ∀ k ≤ n, 0 ≤ ((∑ i ∈ Finset.range k, sideStep a (w i) : ℤ) : ℝ) := by
      obtain ⟨h1, h3⟩ : S09.rawCoordinate (π (n + 1) w) a (n + 1) = -1 ∧
        ∀ k ≤ n, 0 ≤ S09.rawCoordinate (π (n + 1) w) a k := hw
      refine ⟨by rw [← coord_seq w a le_rfl]; exact h1, fun k hk => ?_⟩
      rw [← coord_seq w a (show k ≤ n + 1 by omega)]; exact h3 k hk
    have hdisj : Pairwise (Function.onFun Disjoint fun n => π (n + 1) ⁻¹' E n) := by
      have key {n m : ℕ} (h : n < m) : Disjoint (π (n + 1) ⁻¹' E n) (π (m + 1) ⁻¹' E m) := by
        refine Set.disjoint_left.2 fun w h1 h3 => ?_
        have h4 := (hmem n w h1).1
        have h5 := (hmem m w h3).2 (n + 1) h
        linarith
      intro n m hnm
      rcases lt_or_gt_of_ne hnm with h | h
      · exact key h
      · exact (key h).symm
    let B : Set S08.RawSequence := π 1 ⁻¹' {fun _ => (a, -2)}
    have hB : μ B = ENNReal.ofReal (sw (-2)) := by
      rw [← Measure.map_apply (hπ 1) (measurableSet_singleton _)]
      refine (congrArg (fun ν => ν {fun _ => (a, (-2 : ℤ))}) (hmarg 1)).trans ?_
      rw [S08.rawWordLaw, Measure.pi_singleton, Fin.prod_univ_one, P161.rawMove_singleton]
      rfl
    have hBm : MeasurableSet B := hπ 1 (measurableSet_singleton _)
    have hsub : (⋃ n, π (n + 1) ⁻¹' E n) ⊆ Bᶜ := by
      refine iUnion_subset fun n w hw hwB => ?_
      have h0 : w 0 = (a, -2) := congrFun (show π 1 w = fun _ => (a, -2) from hwB) 0
      have h1 : sideStep a (w 0) = -2 := by simp [h0, sideStep]
      obtain ⟨h3, h4⟩ := hmem n w hw
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Finset.sum_range_one, h1] at h3; norm_num at h3
      · have := h4 1 hn
        rw [Finset.sum_range_one, h1] at this; norm_num at this
    calc _ = ∑' n, μ (π (n + 1) ⁻¹' E n) := tsum_congr hmass
      _ = μ (⋃ n, π (n + 1) ⁻¹' E n) := (measure_iUnion hdisj fun n => hπ _ (hE n)).symm
      _ ≤ μ Bᶜ := measure_mono hsub
      _ = ENNReal.ofReal (1 - sw (-2)) := by
          rw [prob_compl_eq_one_sub hBm, hB, ENNReal.ofReal_sub _ hδ.le, ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by have := min_le_left (sw (-2)) (1 / 2); linarith)

end CriticalFK.P34
