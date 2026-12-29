import CriticalFK.P160Orient

/-! The exact joint law of a finite exploration and its fillings. No hypothesis. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P160
open S08 F14

theorem children_length (b : SideLengths) (w : List Step) (h : peelWordMass b w ≠ 0) :
    (childPerimeters b w).length = w.length + 1 := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    simp only [peelWordMass, childPerimeters] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i c hc
      simp only [List.length_cons, ih c (right_ne_zero_of_mul h)]

theorem lintegral_pi_prod {n : ℕ} {E : Fin n → Type} [∀ i, MeasurableSpace (E i)]
    (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)] (f : ∀ i, E i → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : Measurable fun x : ∀ i, E i => ∏ i, f i (x i) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp hm]
    simp only [Fin.prod_univ_succ]
    have : ∀ q : E 0 × ∀ i, E (Fin.succ i),
        f 0 ((MeasurableEquiv.piFinSuccAbove E 0).symm q 0) *
          ∏ i : Fin n, f i.succ ((MeasurableEquiv.piFinSuccAbove E 0).symm q i.succ) =
        f 0 q.1 * ∏ i : Fin n, f i.succ (q.2 i) := by
      intro q; rfl
    refine (lintegral_congr this).trans ?_
    have hg : Measurable fun x : ∀ i, E (Fin.succ i) => ∏ i : Fin n, f i.succ (x i) :=
      Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply i)
    have key := lintegral_prod_mul (μ := μ 0) (ν := Measure.pi fun i : Fin n => μ i.succ)
      (hf 0).aemeasurable hg.aemeasurable
    rw [ih (fun i => μ i.succ) (fun i => f i.succ) fun i => hf _] at key
    exact key

theorem payload_prod {m n : ℕ} (hm : m = n) (G : Filling → ℝ≥0∞) (d : Fin m → Filling) :
    (∏ i : Fin n, match (if h : i.val < m then some (d ⟨i, h⟩) else none) with
      | none => 0 | some d => G d) = ∏ i, G (d i) := by
  subst hm
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [i.isLt]

theorem exploration_law (b : SideLengths) (n : ℕ) (F : (Fin n → Step) → ℝ≥0∞)
    (G : Filling → ℝ≥0∞) :
    (∫⁻ r, F (fun i => r.word[i]?.getD (.face .left [])) *
      (∏ i : Fin (n + 1), match r.payload i with | none => 0 | some d => G d)
      ∂finiteExplorationLaw b n) =
    ∫⁻ w, F w * ∏ i : Fin (childPerimeters b (List.ofFn w)).length,
      (∫⁻ d, G ⟨(childPerimeters b (List.ofFn w)).get i, d⟩
        ∂S03.criticalDisk ((childPerimeters b (List.ofFn w)).get i)) ∂peelWordLaw b n := by
  have hcomp : Measurable fun r : FiniteExploration =>
      (r.initial.left, r.initial.right, r.word, r.payload) := comap_measurable _
  have hword : Measurable fun r : FiniteExploration => r.word := hcomp.snd.snd.fst
  have hpay : Measurable fun r : FiniteExploration => r.payload := hcomp.snd.snd.snd
  have hH : Measurable fun r : FiniteExploration =>
      F (fun i => r.word[i]?.getD (.face .left [])) *
      (∏ i : Fin (n + 1), match r.payload i with | none => 0 | some d => G d) := by
    refine Measurable.mul ?_ (Finset.measurable_prod _ fun i _ => ?_)
    · exact (Measurable.of_discrete (f := fun w : List Step =>
        F (fun i => w[i]?.getD (.face .left [])))).comp hword
    · exact (Measurable.of_discrete (f := fun o : Option Filling =>
        (match o with | none => 0 | some d => G d : ℝ≥0∞))).comp
          ((measurable_pi_apply i.val).comp hpay)
  rw [finiteExplorationLaw, Measure.lintegral_bind (measurable_of_countable _).aemeasurable
    hH.aemeasurable, peelWordLaw, lintegral_sum_measure, lintegral_sum_measure]
  refine tsum_congr fun w => ?_
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  by_cases h0 : peelWordMass b (List.ofFn w) = 0
  · rw [h0, zero_smul, zero_smul]
  have hl : (childPerimeters b (List.ofFn w)).length = n + 1 := by
    rw [children_length b _ h0, List.length_ofFn]
  congr 1
  set ps := childPerimeters b (List.ofFn w)
  have hmk : Measurable fun d : Fin ps.length → Filling =>
      (⟨b, List.ofFn w, fun i => if h : i < ps.length then some (d ⟨i, h⟩) else none⟩ :
        FiniteExploration) := by
    refine measurable_comap_iff.2 ?_
    have hp : Measurable fun (d : Fin ps.length → Filling) (i : ℕ) =>
        if h : i < ps.length then some (d ⟨i, h⟩) else none := by
      refine measurable_pi_iff.2 fun i => ?_
      split_ifs with h
      · exact (Measurable.of_discrete (f := (some : Filling → Option Filling))).comp
          (measurable_pi_apply _)
      · exact measurable_const
    exact (measurable_const (a := b.left)).prodMk ((measurable_const (a := b.right)).prodMk
      ((measurable_const (a := List.ofFn w)).prodMk hp))
  rw [lintegral_map hH hmk]
  have hF : (fun i : Fin n => (List.ofFn w)[i]?.getD (.face .left [])) = w := by
    funext i; simp
  simp only [hF, payload_prod hl G]
  have hG : Measurable fun d : Fin ps.length → Filling => ∏ i, G (d i) :=
    Finset.measurable_prod _ fun i _ => Measurable.of_discrete.comp (measurable_pi_apply i)
  rw [lintegral_const_mul _ hG, fillingsLaw, lintegral_map hG (measurable_of_countable _)]
  congr 1
  exact lintegral_pi_prod (fun i : Fin ps.length => S03.criticalDisk (ps.get i))
    (fun i d => G ⟨ps.get i, d⟩) fun i => measurable_of_countable _

end CriticalFK.P160
