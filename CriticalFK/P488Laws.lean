import CriticalFK.P488Coupling
import CriticalFK.P488Tape
import CriticalFK.P71Disks
import CriticalFK.P75SpectralIdentification
import CriticalFK.S48StatementsFinite

/-! P488: the law of the record of a finite disk, with probability measures for all pieces. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical unitInterval
namespace CriticalFK.P488
open S48 S08

lemma critical_spec (p : ℕ) : IsProbabilityMeasure (S03.criticalDisk p) ∧ ∀ D : S03.Disk p, S03.criticalDisk p {D} ≠ 0 := by
  have hX : 0 < S03.X := by unfold S03.X; positivity
  obtain ⟨-, h2, h3, h4⟩ := P71.boltzmann_probability_of (P75.U3_criticalDisk_of recursion) p S03.X hX le_rfl
  exact ⟨h3, fun D => by
    change S03.boltzmannDisk p S03.X {D} ≠ 0
    rw [h4]; exact (ENNReal.div_pos (P71.weight_pos hX D).ne' h2).ne'⟩

def fillLaw (p : ℕ) : Measure Filling := (S03.criticalDisk p).map (Sigma.mk p : S03.Disk p → Filling)
instance (p : ℕ) : IsProbabilityMeasure (S03.criticalDisk p) := (critical_spec p).1
instance (p : ℕ) : IsProbabilityMeasure (fillLaw p) := by unfold fillLaw; infer_instance
instance (p : ℕ) : IsProbabilityMeasure (finiteLaw p) := by
  change IsProbabilityMeasure ((fillLaw p).prod tapeLaw); infer_instance

lemma fillLaw_perimeter (p : ℕ) : ∀ᵐ D ∂fillLaw p, D.1 = p :=
  (ae_map_iff (Measurable.of_discrete).aemeasurable (.of_discrete)).2 (.of_forall fun _ => rfl)

lemma finiteLaw_perimeter (p : ℕ) : ∀ᵐ x ∂finiteLaw p, x.1.1 = p :=
  Measure.quasiMeasurePreserving_fst.ae (fillLaw_perimeter p)

/-- Every single disk has positive mass. -/
lemma finiteLaw_atom (C : Filling) : finiteLaw C.1 {x | x.1 = C} ≠ 0 := by
  have e : {x : FDisk | x.1 = C} = {C} ×ˢ univ := by ext x; simp
  change ((fillLaw C.1).prod tapeLaw) _ ≠ 0
  rw [e, Measure.prod_prod, measure_univ, mul_one, fillLaw, Measure.map_apply .of_discrete .of_discrete]
  refine ne_bot_of_le_ne_bot ((critical_spec C.1).2 C.2) (measure_mono ?_)
  rintro _ rfl; rfl

lemma measurable_splitOf (k : ℕ) : Measurable (splitOf k) := by
  have h1 : Measurable fun u : I => ⌊(u : ℝ) * ((k - 1 : ℕ) : ℝ)⌋₊ :=
    Nat.measurable_floor.comp (measurable_subtype_coe.mul_const _)
  exact (Measurable.of_discrete (f := fun m : ℕ => (⟨min m (k - 2), k - 2 - min m (k - 2)⟩ : SideLengths))).comp h1

instance (k : ℕ) : IsProbabilityMeasure (wordLaw k) := by
  have := P163.countable_step
  have := P163.countable_lengths
  constructor
  have hs : Measurable fun b : SideLengths => (peelingSequenceLaw b).map fun s => (b, stopWord s) := .of_discrete
  rw [wordLaw, Measure.bind_apply .univ hs.aemeasurable]
  simp

/-- The laws of the pieces, always probability measures. -/
def pl (q : Word) : ℕ → Measure FDisk :=
  if ∀ i, IsProbabilityMeasure (pieceLaw q i) then pieceLaw q else fun _ => finiteLaw 0

instance (q : Word) (i : ℕ) : IsProbabilityMeasure (pl q i) := by
  unfold pl; split_ifs with h
  · exact h i
  · infer_instance

/-- Word and pieces. -/
def recLaw (k : ℕ) : Measure (Word × (ℕ → FDisk)) :=
  (wordLaw k).bind fun q => (Measure.infinitePi (pl q)).map fun f => (q, f)

def recOf (x : FDisk) : Word × (ℕ → FDisk) := (((record x).1, (record x).2.1), (record x).2.2)

lemma kernel_measurable {Y : Type} [MeasurableSpace Y] (κ : Word → Measure Y) : Measurable κ := by
  have := P163.countable_step
  have := P163.countable_lengths
  exact .of_discrete

theorem good_words (h : FiniteFresh) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᵐ q ∂wordLaw k, ∀ i, IsProbabilityMeasure (pieceLaw q i) := by
  have := P163.countable_step
  have := P163.countable_lengths
  obtain ⟨h1, h2⟩ := h k hk
  have h3 : ((finiteLaw k).map record) univ = 1 := measure_univ
  rw [h2, Measure.bind_apply .univ (kernel_measurable _).aemeasurable] at h3
  set G : Set Word := {q | ∀ i, IsProbabilityMeasure (pieceLaw q i)}
  have h4 : ∀ q : Word, ((Measure.infinitePi (pieceLaw q)).map fun f => (q.1, q.2, f)) univ ≤ G.indicator 1 q := by
    intro q
    rw [Measure.map_apply (by fun_prop) .univ, preimage_univ]
    by_cases hq : q ∈ G
    · have : ∀ i, IsProbabilityMeasure (pieceLaw q i) := hq
      simp [hq]
    · have : Measure.infinitePi (pieceLaw q) = 0 := by
        rw [Measure.infinitePi]; exact dite_eq_right hq
      simp [this]
  have h5 : 1 ≤ wordLaw k G := by
    rw [← h3, ← lintegral_indicator_one (.of_discrete)]
    exact lintegral_mono h4
  exact (prob_compl_eq_zero_iff (.of_discrete)).2 (le_antisymm prob_le_one h5)

theorem recLaw_eq (h : FiniteFresh) {k : ℕ} (hk : 2 ≤ k) :
    AEMeasurable recOf (finiteLaw k) ∧ (finiteLaw k).map recOf = recLaw k := by
  have := P163.countable_step
  have := P163.countable_lengths
  obtain ⟨h1, h2⟩ := h k hk
  let A : SideLengths × List F14.Step × (ℕ → FDisk) → Word × (ℕ → FDisk) := fun y => ((y.1, y.2.1), y.2.2)
  have hA : Measurable A := by fun_prop
  refine ⟨hA.comp_aemeasurable h1, ?_⟩
  change (finiteLaw k).map (A ∘ record) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hA.aemeasurable h1, h2]
  ext S hS
  rw [Measure.map_apply hA hS, Measure.bind_apply (hA hS) (kernel_measurable _).aemeasurable, recLaw,
    Measure.bind_apply hS (kernel_measurable _).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [good_words h hk] with q hq
  rw [Measure.map_apply (by fun_prop) (hA hS), Measure.map_apply (by fun_prop) hS, pl, ite_eq_left hq]
  rfl

lemma childLaw (h : FiniteFresh) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᵐ q ∂wordLaw k, ∀ i, i ≠ q.2.length → pl q i = finiteLaw (childAt q i) := by
  filter_upwards [good_words h hk] with q hq i hi
  rw [pl, ite_eq_left hq, pieceLaw, ite_eq_right hi]; rfl

end CriticalFK.P488
#print axioms CriticalFK.P488.recLaw_eq
#print axioms CriticalFK.P488.childLaw
