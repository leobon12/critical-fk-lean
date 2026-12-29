import CriticalFK.S13StatementsFiniteReference
import CriticalFK.P73Proofs
import CriticalFK.P75DiskRecursion
import CriticalFK.P71Disks

/-! Exact terminal fillings, including the degree-zero point disk. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace CriticalFK.P308

instance taggedDisk_measurableSingleton : MeasurableSingletonClass S13.TaggedDisk :=
  ⟨fun D => MeasurableSpace.measurableSet_iInf.mpr fun p => by
    change MeasurableSet ((Sigma.mk p) ⁻¹' {D})
    exact .of_discrete⟩

lemma criticalDisk_probability (p : ℕ) : IsProbabilityMeasure (S03.criticalDisk p) := by
  obtain ⟨hpos, hfin, -⟩ :=
    P75.critical_finite_positive_of_recursion P73.E3_3_of p
  constructor
  change S03.boltzmannDisk p S03.X univ = 1
  rw [P71.boltzmann_univ, ENNReal.inv_mul_cancel hpos.ne' hfin]

lemma taggedDisk_singleton (p : ℕ) (D : S13.TaggedDisk) :
    ((S03.criticalDisk p).map (Sigma.mk p)) {D} =
      S13.terminalAtomMass (some p) D := by
  rcases D with ⟨q, D⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  by_cases h : p = q
  · subst q
    have he : (Sigma.mk p) ⁻¹' {⟨p, D⟩} = {D} := by
      ext E
      simp
    rw [he]
    simp [S13.terminalAtomMass, S03.criticalDisk, P71.boltzmann_atom]
  · have he : (Sigma.mk p) ⁻¹' {⟨q, D⟩} = ∅ := by
      ext E
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hEq
      exact h (congrArg Sigma.fst hEq)
    simp [he, S13.terminalAtomMass, h]

lemma terminal_atomic_product (t : ℕ) (degree : Fin t → ℕ) :
    S13.atomicLaw (fun ds : Fin t → S13.TaggedDisk =>
      ∏ j, S13.terminalAtomMass (some (degree j)) (ds j)) =
    Measure.pi (fun j => (S03.criticalDisk (degree j)).map (Sigma.mk (degree j))) := by
  have : ∀ p, IsProbabilityMeasure (S03.criticalDisk p) := criticalDisk_probability
  apply Measure.ext_of_singleton
  intro ds
  rw [S13.atomicLaw, Measure.sum_smul_dirac_singleton, Measure.pi_singleton]
  simp only [taggedDisk_singleton]

theorem D7_14_terminals_of : CriticalFK.S13.D7_14_terminals := by
  intro t degree
  have : ∀ p, IsProbabilityMeasure (S03.criticalDisk p) := criticalDisk_probability
  rw [terminal_atomic_product]
  simp [S13.normalizeOr]

end CriticalFK.P308
