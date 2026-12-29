import CriticalFK.P1892Count
import CriticalFK.P1406First
import Mathlib.MeasureTheory.Integral.Marginal

/-! P1892: the retained case. The first stage of a block carries free durations, so a window which leaves few
values of one retained duration, given all the others, has small probability. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1892
open I01 P1298 P1431

theorem raw_window (s t : ℕ) (P : ℝ) (hP : 1 < P) (i : Fin s) (E : (Fin s → ℕ) → Prop) (N κ : ℝ≥0∞)
    (hE : ∀ l, ∑' m : ℕ, (if E (Function.update l i m) then (1 : ℝ≥0∞) else 0) ≤ N)
    (hκ : N ≤ κ * ENNReal.ofReal (F05.peelingTime P / 2 * Real.exp (-1))) :
    ∑' a : S13.RawReferenceStage StepDecoration s t,
        (if E a.1.1 then S13.rawReferenceMass stepDecorationMass P a else 0) ≤
      κ * ∑' a : S13.RawReferenceStage StepDecoration s t,
          S13.rawReferenceMass stepDecorationMass P a := by
  set T := F05.peelingTime P with hTdef
  have hT : 1 < T := one_lt_peeling hP
  let dw (a : Σ lengths : Fin s → ℕ,
      ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration) (j : Fin s) : ℝ≥0∞ :=
    ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.2 j k).1) *
        stepDecorationMass (a.2 j k).1 (a.2 j k).2
  let cw (a : Σ _ : Fin t → ℕ, Fin t → List ℕ) : ℝ≥0∞ :=
    ∏ j, S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)
  have e1 : ∀ a : S13.RawReferenceStage StepDecoration s t,
      (if E a.1.1 then S13.rawReferenceMass stepDecorationMass P a else 0) =
        (if E a.1.1 then ∏ j, S13.positiveCountMass T (a.1.1 j) * dw a.1 j else 0) * cw a.2 := by
    intro a
    split_ifs
    · rfl
    · rw [zero_mul]
  have e2 : ∀ a : S13.RawReferenceStage StepDecoration s t,
      S13.rawReferenceMass stepDecorationMass P a =
        (∏ j, S13.positiveCountMass T (a.1.1 j) * dw a.1 j) * cw a.2 := fun a => rfl
  have e3 : (∑' a : Σ lengths : Fin s → ℕ, ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration,
      if E a.1 then ∏ j, S13.positiveCountMass T (a.1 j) * dw a j else 0) =
      ∑' l : Fin s → ℕ, if E l then ∏ j, S13.positiveCountMass T (l j) else 0 := by
    rw [ENNReal.tsum_sigma']
    refine tsum_congr fun l => ?_
    by_cases hl : E l
    · simp only [hl, ite_true]
      refine (P562.tsum_fin_dependent_prod
        (fun i (w : Fin (l i) → S08.RawMove × StepDecoration) => S13.positiveCountMass T (l i) *
          ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (w k).1) *
            stepDecorationMass (w k).1 (w k).2)).trans ?_
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ENNReal.tsum_mul_left,
        P309.tsum_fin_prod (l i) (fun _ (z : S08.RawMove × StepDecoration) =>
          ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde z.1) *
            stepDecorationMass z.1 z.2)]
      simp only [P562.decorated_step_sum raw_law, Finset.prod_const_one, mul_one]
    · simp only [hl, ite_false, tsum_zero]
  rw [tsum_congr e1, tsum_congr e2, ENNReal.tsum_prod', ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [e3, show (∑' a, ∏ j, S13.positiveCountMass T (a.1 j) * dw a j) = _ from
      decorated_sum s fun _ n => S13.positiveCountMass T n, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  refine (split_sum i E (fun _ n => S13.positiveCountMass T n) N fun l =>
    (ENNReal.tsum_le_tsum fun m => ?_).trans (hE l)).trans ?_
  · split_ifs
    · exact pcm_le_one T m
    · exact le_rfl
  · rw [Fintype.prod_eq_mul_prod_subtype_ne (fun _ : Fin s => ∑' n, S13.positiveCountMass T n) i,
      ← mul_assoc]
    refine mul_le_mul' (hκ.trans (mul_le_mul_right (count_lower T hT) _)) (le_of_eq ?_)
    congr!

/-- Lengths of one block. -/
theorem block_window (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (hP : 1 < P)
    (i : Fin (compiledLayout c b).sweeps.length)
    (E : (Fin (compiledLayout c b).sweeps.length → ℕ) → Prop) (N κ : ℝ≥0∞)
    (hE : ∀ l, ∑' m : ℕ, (if E (Function.update l i m) then (1 : ℝ≥0∞) else 0) ≤ N)
    (hκ : N ≤ κ * ENNReal.ofReal (F05.peelingTime P / 2 * Real.exp (-1))) :
    referenceBlockLaw c b P {z | E z.1.1.1.1} ≤ κ :=
  (le_of_eq (reference_first (chartReferenceRecipe c b) P {a | E a.1.1})).trans
    (P1406.first_of_mass c b P hP {a | E a.1.1} κ
      (fun a a' h _ ha => by change E a'.1.1; rw [← h]; exact ha) (raw_window _ _ P hP i E N κ hE hκ))

/-- One factor of a product of laws on countable spaces decides. -/
theorem pi_slice {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)]
    [∀ i, Countable (X i)] [∀ i, MeasurableSingletonClass (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (S : Set (∀ i, X i)) (b : ι) (κ : ℝ≥0∞)
    (h : ∀ a, μ b {z | Function.update a b z ∈ S} ≤ κ) : Measure.pi μ S ≤ κ := by
  have hS : MeasurableSet S := (Set.to_countable _).measurableSet
  have hf : Measurable (S.indicator (1 : (∀ i, X i) → ℝ≥0∞)) := measurable_of_countable _
  have hne : Nonempty (∀ i, X i) := by
    by_contra hn
    have h1 : IsEmpty (∀ i, X i) := not_nonempty_iff.1 hn
    have h2 : Measure.pi μ univ = 1 := measure_univ
    rw [univ_eq_empty_iff.2 h1, measure_empty] at h2
    exact zero_ne_one h2
  obtain ⟨x⟩ := hne
  rw [← lintegral_indicator_one hS, lintegral_eq_lmarginal_univ x,
    lmarginal_erase' _ hf (Finset.mem_univ b)]
  have h1 : ∀ a, ∫⁻ z, S.indicator (1 : (∀ i, X i) → ℝ≥0∞) (Function.update a b z) ∂μ b ≤ κ := by
    intro a
    have hm : MeasurableSet {z | Function.update a b z ∈ S} := (Set.to_countable _).measurableSet
    refine le_trans (le_of_eq ?_) (h a)
    rw [← lintegral_indicator_one hm]
    rfl
  refine (lmarginal_mono (μ := μ) (s := Finset.univ.erase b) (f := _) (g := fun _ => κ) h1 x).trans ?_
  rw [lmarginal, lintegral_const, measure_univ, mul_one]

end CriticalFK.P1892
