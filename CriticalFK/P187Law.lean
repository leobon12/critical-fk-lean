import CriticalFK.P187Same
import CriticalFK.P187Words
import CriticalFK.P165Coupling
import CriticalFK.P160Explore
import CriticalFK.P160Chain
import CriticalFK.P160Slots

/-! Laws of finite prefixes and of one filling, given the exposed word. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P187
open S08 S09 P165 F14

lemma before_run {b : SideLengths} {w : PeelingSequence} : ∀ {m : ℕ} (a : Fin m → Step),
    (∀ i : Fin m, w i = some (a i)) → beforeLengths b w m = runLengths b (List.ofFn a) := by
  intro m
  induction m with
  | zero => intro a _; rfl
  | succ m ih =>
    intro a h
    rw [before_succ, ih (fun i => a i.castSucc) fun i => h i.castSucc, List.ofFn_succ_last,
      P160.run_append]
    have := h (Fin.last m)
    simp only [Fin.val_last] at this
    rw [this]
    refine Option.bind_congr fun c _ => ?_
    simp [runLengths]

lemma alive_letter {b : SideLengths} {w : PeelingSequence} {N j : ℕ} (h : Alive b w N)
    (hj : j < N) : w j = some ((w j).getD (.face .left [])) := by
  obtain ⟨c, c', a, _, ha, _⟩ := alive_succ (alive_mono hj h)
  rw [ha]; rfl

/-- Almost every word is legal. -/
theorem legal_ae {b : SideLengths} {μ : Measure PeelingSequence} (h : IsPeelingSequenceLaw b μ) :
    ∀ᵐ w ∂μ, Legal b w := by
  have := countable_step
  have h1 : ∀ᵐ w ∂μ, ∀ (n : ℕ) (a : Fin n → Step), peelWordMass b (List.ofFn a) = 0 →
      ¬ ∀ i : Fin n, w i = some (a i) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun a => ?_
    by_cases h0 : peelWordMass b (List.ofFn a) = 0
    · have h2 := h.2.2 n a
      rw [h0] at h2
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with w hw _ using hw
    · exact Eventually.of_forall fun w h => absurd h h0
  filter_upwards [h.2.1, h1] with w h2 h3
  refine ⟨h2, fun i c act hc ha => ?_⟩
  by_contra hn
  have hal : Alive b w i := by simp [Alive, hc]
  refine h3 (i + 1) (fun j => (w j).getD (.face .left [])) ?_ fun j => ?_
  · refine P160.mass_inadmissible _ _ ?_
    rw [← before_run (w := w)]
    · rw [before_succ, hc, ha]; exact hn
    · intro j
      rcases Nat.lt_or_ge j i with h4 | h4
      · exact alive_letter hal h4
      · have : (j : ℕ) = i := by omega
        rw [this, ha]; rfl
  · rcases Nat.lt_or_ge j i with h4 | h4
    · exact alive_letter hal h4
    · have : (j : ℕ) = i := by omega
      rw [this, ha]; rfl

/-- Events of a surviving prefix. -/
theorem prefix_le {b : SideLengths} {μ : Measure PeelingSequence} (h : IsPeelingSequenceLaw b μ)
    (N : ℕ) (T : Set (Fin N → RawMove)) :
    μ {w | Alive b w N ∧ pre w N ∈ T} ≤ peelingIncrementLaw b N T := by
  have := countable_step
  let S : Set (Fin N → Step) := {a | (fun i => forgetStep (a i)) ∈ T}
  have h1 : {w : PeelingSequence | Alive b w N ∧ pre w N ∈ T} ⊆
      ⋃ a ∈ S, {w | ∀ i : Fin N, w i = some (a i)} := by
    rintro w ⟨hal, hw⟩
    have h2 : ∀ i : Fin N, w i = some ((w i).getD (.face .left [])) := fun i => alive_letter hal i.2
    simp only [mem_iUnion]
    refine ⟨fun i => (w i).getD (.face .left []), ?_, h2⟩
    have e : (fun i : Fin N => forgetStep ((w i).getD (.face .left []))) = pre w N := by
      funext i
      simp only [pre, sequenceMove]
      rw [h2 i]; rfl
    show (fun i : Fin N => forgetStep ((w i).getD (.face .left []))) ∈ T
    rw [e]; exact hw
  refine (measure_mono h1).trans ((measure_biUnion_le _ (to_countable S) _).trans ?_)
  have h3 : MeasurableSet T := (to_countable T).measurableSet
  have h4 : Measurable fun (w : Fin N → Step) i => forgetStep (w i) := measurable_of_countable _
  rw [peelingIncrementLaw, Measure.map_apply h4 h3, peelWordLaw,
    Measure.sum_apply _ (h4 h3), ← tsum_subtype_eq_of_support_subset (s := S)]
  · refine ENNReal.tsum_le_tsum fun a => ?_
    rw [h.2.2 N a, Measure.smul_apply, Measure.dirac_apply' _ (h4 h3)]
    have : (a : Fin N → Step) ∈ (fun (w : Fin N → Step) i => forgetStep (w i)) ⁻¹' T := a.2
    simp [this]
  · intro a ha
    by_contra hn
    refine ha ?_
    beta_reduce
    rw [Measure.smul_apply, Measure.dirac_apply' _ (h4 h3)]
    have : a ∉ (fun (w : Fin N → Step) i => forgetStep (w i)) ⁻¹' T := hn
    simp [this]

/-! One filling. -/

def mkE (b : SideLengths) {N : ℕ} (w : Fin N → Step)
    (d : Fin (childPerimeters b (List.ofFn w)).length → Filling) : FiniteExploration :=
  ⟨b, List.ofFn w, fun i => if h : i < (childPerimeters b (List.ofFn w)).length
    then some (d ⟨i, h⟩) else none⟩

lemma measurable_mkE (b : SideLengths) {N : ℕ} (w : Fin N → Step) : Measurable (mkE b w) := by
  refine measurable_comap_iff.2 ?_
  refine (measurable_const (a := b.left)).prodMk ((measurable_const (a := b.right)).prodMk
      ((measurable_const (a := List.ofFn w)).prodMk (measurable_pi_iff.2 fun i => ?_)))
  simp only [mkE]
  split_ifs with h
  · exact (Measurable.of_discrete (f := (some : Filling → Option Filling))).comp
      (measurable_pi_apply _)
  · exact measurable_const

lemma measurable_word : Measurable fun r : FiniteExploration => r.word := by
  have hcomp : Measurable fun r : FiniteExploration =>
      (r.initial.left, r.initial.right, r.word, r.payload) := comap_measurable _
  exact hcomp.snd.snd.fst

lemma measurable_payload (i : ℕ) : Measurable fun r : FiniteExploration => r.payload i := by
  have hcomp : Measurable fun r : FiniteExploration =>
      (r.initial.left, r.initial.right, r.word, r.payload) := comap_measurable _
  exact (measurable_pi_apply i).comp hcomp.snd.snd.snd

lemma exploration_apply (b : SideLengths) (N : ℕ) {Z : Set FiniteExploration}
    (hZ : MeasurableSet Z) : finiteExplorationLaw b N Z = ∑' w : Fin N → Step,
      peelWordMass b (List.ofFn w) *
        fillingsLaw (childPerimeters b (List.ofFn w)) (mkE b w ⁻¹' Z) := by
  have := countable_step
  rw [finiteExplorationLaw, Measure.bind_apply hZ (measurable_of_countable _).aemeasurable,
    peelWordLaw, lintegral_sum_measure]
  refine tsum_congr fun w => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  congr 1
  exact Measure.map_apply (measurable_mkE b w) hZ

/-- A pinch of one filling, given the exposed word. -/
theorem pay_le (hc : ∀ p, IsProbabilityMeasure (S03.criticalDisk p)) (b : SideLengths) (N κ : ℕ)
    (S : Set (List Step)) {A ε : ℝ} {η : ℝ≥0∞}
    (h : ∀ p : ℕ, A ≤ (p : ℝ) → S03.criticalDisk p (pinchEvent p ε) ≤ η) :
    finiteExplorationLaw b N {ρ | ρ.word ∈ S ∧ ∃ E, ρ.payload κ = some E ∧ A ≤ (E.1 : ℝ) ∧
      E.2 ∈ pinchEvent E.1 ε} ≤ η * finiteExplorationLaw b N {ρ | ρ.word ∈ S} := by
  have hS : MeasurableSet {ρ : FiniteExploration | ρ.word ∈ S} :=
    measurable_word MeasurableSet.of_discrete
  have hZ : MeasurableSet {ρ : FiniteExploration | ρ.word ∈ S ∧ ∃ E, ρ.payload κ = some E ∧
      A ≤ (E.1 : ℝ) ∧ E.2 ∈ pinchEvent E.1 ε} :=
    hS.inter (measurable_payload κ (MeasurableSet.of_discrete
      (s := {x : Option Filling | ∃ E, x = some E ∧ A ≤ (E.1 : ℝ) ∧ E.2 ∈ pinchEvent E.1 ε})))
  rw [exploration_apply b N hZ, exploration_apply b N hS, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  set ps := childPerimeters b (List.ofFn w)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hmp : Measurable fun (d : ∀ i : Fin ps.length, S03.Disk (ps.get i)) i =>
      (⟨ps.get i, d i⟩ : Filling) := measurable_of_countable _
  by_cases hw : List.ofFn w ∈ S
  swap
  · have : mkE b w ⁻¹' {ρ : FiniteExploration | ρ.word ∈ S ∧ ∃ E, ρ.payload κ = some E ∧
        A ≤ (E.1 : ℝ) ∧ E.2 ∈ pinchEvent E.1 ε} = ∅ := by
      ext d; simp [mkE, hw]
    rw [this]; simp
  have h1 : fillingsLaw ps (mkE b w ⁻¹' {ρ | ρ.word ∈ S}) = 1 := by
    have : mkE b w ⁻¹' {ρ : FiniteExploration | ρ.word ∈ S} = univ := by ext d; simp [mkE, hw]
    rw [this, fillingsLaw, Measure.map_apply hmp MeasurableSet.univ, preimage_univ, measure_univ]
  rw [h1, mul_one]
  by_cases hk : κ < ps.length
  swap
  · have : mkE b w ⁻¹' {ρ : FiniteExploration | ρ.word ∈ S ∧ ∃ E, ρ.payload κ = some E ∧
        A ≤ (E.1 : ℝ) ∧ E.2 ∈ pinchEvent E.1 ε} = ∅ := by
      ext d
      simp only [mkE, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      rintro - ⟨E, hE, -⟩
      rw [dite_eq_right hk] at hE; cases hE
    rw [this]; simp
  rw [fillingsLaw, Measure.map_apply hmp (measurable_mkE b w hZ)]
  by_cases hA : A ≤ (ps.get ⟨κ, hk⟩ : ℝ)
  · refine le_trans (measure_mono (t := Function.eval (⟨κ, hk⟩ : Fin ps.length) ⁻¹'
      pinchEvent (ps.get ⟨κ, hk⟩) ε) ?_) ?_
    · rintro d ⟨-, E, hE, -, hp⟩
      simp only [mkE] at hE
      rw [dite_eq_left hk] at hE
      obtain rfl := Option.some.inj hE
      exact hp
    · rw [(measurePreserving_eval (fun i : Fin ps.length => S03.criticalDisk (ps.get i))
        ⟨κ, hk⟩).measure_preimage (MeasurableSet.of_discrete).nullMeasurableSet]
      exact h _ hA
  · refine le_trans (le_of_eq ?_) zero_le
    convert measure_empty (μ := Measure.pi fun i : Fin ps.length => S03.criticalDisk (ps.get i))
    refine eq_empty_of_forall_notMem ?_
    rintro d ⟨-, E, hE, h2, -⟩
    simp only [mkE] at hE
    rw [dite_eq_left hk] at hE
    obtain rfl := Option.some.inj hE
    exact hA h2

lemma children_get (w : List Step) : ∀ (b : SideLengths), peelWordMass b w ≠ 0 → ∀ {i : ℕ}
    {a : Step}, w[i]? = some a → ∃ h : i < (childPerimeters b w).length,
      (childPerimeters b w).get ⟨i, h⟩ = a.child := by
  induction w with
  | nil => intro b _ i a h; simp at h
  | cons x w ih =>
    intro b hb i a h
    simp only [peelWordMass] at hb
    split at hb
    · exact absurd rfl hb
    · rename_i c hc
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨by simp [childPerimeters], by simp [childPerimeters]⟩
      | succ i =>
        obtain ⟨h1, h2⟩ := ih c (right_ne_zero_of_mul hb) (by simpa using h)
        refine ⟨by simp [childPerimeters, hc, h1], ?_⟩
        simpa [childPerimeters, hc] using h2

/-- The detached filling of a bridge is recorded, with its perimeter. -/
theorem payload_null (b : SideLengths) (N : ℕ) :
    finiteExplorationLaw b N {ρ | ∃ i s j, ρ.word[i]? = some (Step.bridge s j) ∧
      ¬ ∃ E : S03.Disk j, ρ.payload i = some ⟨j, E⟩} = 0 := by
  have hZ : MeasurableSet {ρ : FiniteExploration | ∃ i s j,
      ρ.word[i]? = some (Step.bridge s j) ∧ ¬ ∃ E : S03.Disk j, ρ.payload i = some ⟨j, E⟩} := by
    have := countable_side
    have e : {ρ : FiniteExploration | ∃ i s j,
        ρ.word[i]? = some (Step.bridge s j) ∧ ¬ ∃ E : S03.Disk j, ρ.payload i = some ⟨j, E⟩} =
        ⋃ i : ℕ, ⋃ s : Side, ⋃ j : ℕ, ({ρ | ρ.word[i]? = some (Step.bridge s j)} ∩
          {ρ | ¬ ∃ E : S03.Disk j, ρ.payload i = some ⟨j, E⟩}) := by
      ext ρ; simp only [mem_iUnion]; rfl
    rw [e]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun j =>
      (measurable_word (MeasurableSet.of_discrete
        (s := {l : List Step | l[i]? = some (Step.bridge s j)}))).inter
      (measurable_payload i (MeasurableSet.of_discrete
        (s := {x : Option Filling | ¬ ∃ E : S03.Disk j, x = some ⟨j, E⟩})))
  rw [exploration_apply b N hZ, ENNReal.tsum_eq_zero]
  intro w
  by_cases h0 : peelWordMass b (List.ofFn w) = 0
  · rw [h0, zero_mul]
  have hmp : Measurable fun (d : ∀ i : Fin (childPerimeters b (List.ofFn w)).length,
      S03.Disk ((childPerimeters b (List.ofFn w)).get i)) i =>
      (⟨(childPerimeters b (List.ofFn w)).get i, d i⟩ : Filling) := measurable_of_countable _
  rw [fillingsLaw, Measure.map_apply hmp (measurable_mkE b w hZ)]
  convert mul_zero _
  convert measure_empty (μ := Measure.pi fun i : Fin (childPerimeters b (List.ofFn w)).length =>
    S03.criticalDisk ((childPerimeters b (List.ofFn w)).get i))
  refine eq_empty_of_forall_notMem ?_
  rintro d ⟨i, s, j, h1, h2⟩
  obtain ⟨h3, h4⟩ := children_get _ b h0 h1
  refine h2 ?_
  have h4 : (childPerimeters b (List.ofFn w)).get ⟨i, h3⟩ = j := h4
  subst h4
  exact ⟨d ⟨i, h3⟩, by simp only [mkE]; rw [dite_eq_left h3]⟩

end CriticalFK.P187
