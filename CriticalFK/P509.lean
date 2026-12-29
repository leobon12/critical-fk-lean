import CriticalFK.P509Admissible

/-! P509: the four statements on the actual experiment of Section 11, no hypotheses. -/

example : CriticalFK.I01.MainProbability := CriticalFK.P509.MainProbability_of
example : CriticalFK.I01.MainRawDomination := CriticalFK.P509.MainRawDomination_of
example : CriticalFK.I01.MainRawAdmissible := CriticalFK.P509.MainRawAdmissible_of
example : CriticalFK.I01.E10_1_actual := CriticalFK.P509.E10_1_actual_of

#print axioms CriticalFK.P509.MainProbability_of
#print axioms CriticalFK.P509.MainRawDomination_of
#print axioms CriticalFK.P509.MainRawAdmissible_of
#print axioms CriticalFK.P509.E10_1_actual_of
