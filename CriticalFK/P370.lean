import CriticalFK.P370Growth

/-! P370, assembly: E9.1, U9.traversal, E9.2 and Lemma 9.3 (growth). No hypotheses. -/

example : CriticalFK.S17.E9_1 := CriticalFK.P370.E9_1_of
example : CriticalFK.S17.U9_traversal := CriticalFK.P370.U9_traversal_of
example : CriticalFK.S17.E9_2 := CriticalFK.P370.E9_2_of
example : CriticalFK.S17.L9_3_growth_repaired := CriticalFK.P370.L9_3_growth_repaired_of

/-- L9.3 in its final form, for the assembly. -/
theorem CriticalFK.P370.L9_3_repaired_of : CriticalFK.S17.L9_3_repaired :=
  ⟨CriticalFK.P370.L9_3_growth_repaired_of, CriticalFK.P370.E9_2_of⟩

#print axioms CriticalFK.P370.E9_1_of
#print axioms CriticalFK.P370.U9_traversal_of
#print axioms CriticalFK.P370.E9_2_of
#print axioms CriticalFK.P370.L9_3_growth_repaired_of
#print axioms CriticalFK.P370.L9_3_repaired_of
