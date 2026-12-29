import CriticalFK.P661Survival

/-! P661: the node spaces carry their Borel sigma algebras (the instances are too deep for one search). -/
noncomputable section
open Set MeasureTheory TopologicalSpace
open scoped ENNReal NNReal
namespace CriticalFK.P661
open S12

theorem borel_prod {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α] [BorelSpace β]
    [SecondCountableTopology α] [SecondCountableTopology β] : BorelSpace (α × β) ∧ SecondCountableTopology (α × β) := ⟨inferInstance, inferInstance⟩

theorem borel_two {ι : Type} [Countable ι] : BorelSpace ((ι → Unit ⊕ ℝ) × (ι → Unit ⊕ ℕ)) ∧
    SecondCountableTopology ((ι → Unit ⊕ ℝ) × (ι → Unit ⊕ ℕ)) := by
  have a1 : SecondCountableTopology (Unit ⊕ ℝ) := inferInstance
  have a2 : SecondCountableTopology (Unit ⊕ ℕ) := inferInstance
  have a3 : BorelSpace (Unit ⊕ ℝ) := sum_borel
  have a4 : BorelSpace (Unit ⊕ ℕ) := sum_borel
  have a5 : BorelSpace (ι → Unit ⊕ ℝ) := Pi.borelSpace
  have a6 : BorelSpace (ι → Unit ⊕ ℕ) := Pi.borelSpace
  exact borel_prod

theorem borel_tail {ι : Type} [Countable ι] : BorelSpace (SidePath × (ι → Unit ⊕ ℝ) × (ι → Unit ⊕ ℕ)) ∧
    SecondCountableTopology (SidePath × (ι → Unit ⊕ ℝ) × (ι → Unit ⊕ ℕ)) := by
  obtain ⟨a1, a2⟩ := borel_two (ι := ι)
  exact borel_prod

theorem borel_add {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α]
    [SecondCountableTopology α] (h : BorelSpace β ∧ SecondCountableTopology β) : BorelSpace (α × β) ∧ SecondCountableTopology (α × β) := by
  obtain ⟨a1, a2⟩ := h; exact borel_prod

theorem borel_cylinder (k : ℕ) : BorelSpace (CylinderNode k) ∧ SecondCountableTopology (CylinderNode k) :=
  borel_add (borel_add (borel_add (borel_add (borel_add borel_tail))))
theorem borel_node : BorelSpace PrimaryNode ∧ SecondCountableTopology PrimaryNode :=
  borel_add (borel_add (borel_add (borel_add (borel_add (borel_add borel_tail)))))

instance (k : ℕ) : BorelSpace (CylinderNode k) := (borel_cylinder k).1
instance : BorelSpace PrimaryNode := borel_node.1

theorem borel_slot (k : ℕ) : BorelSpace (Unit ⊕ CylinderNode k) ∧ SecondCountableTopology (Unit ⊕ CylinderNode k) := by
  obtain ⟨a1, a2⟩ := borel_cylinder k
  exact ⟨sum_borel, instSecondCountableTopologySum⟩

/-- The target of the readouts of number `k`. -/
abbrev ReadSpace (k : ℕ) := (Fin (k + 1) → Unit ⊕ CylinderNode (k + 1)) × (Fin (k + 1) → ℝ≥0∞) × (Fin (k + 1) → ℝ)

theorem borel_read (k : ℕ) : BorelSpace (ReadSpace k) := by
  obtain ⟨a1, a2⟩ := borel_slot (k + 1)
  have a3 : BorelSpace (Fin (k + 1) → Unit ⊕ CylinderNode (k + 1)) := Pi.borelSpace
  have a4 : SecondCountableTopology (Fin (k + 1) → Unit ⊕ CylinderNode (k + 1)) := instSecondCountableTopologyForallOfCountable
  exact borel_prod.1

end CriticalFK.P661
