import CriticalFK.P512Core

/-! Lemma 10.12, joint main component (pp. 182-183), without hypotheses. -/

namespace CriticalFK.P512

/-- The four clauses for the same joint experiment: extraction and stationarity from P511,
absolute continuity and core from `P512Abs`, `P512Core`. -/
theorem L10_12_main_of : CriticalFK.I01.L10_12_main :=
  CriticalFK.I01.L10_12_main_of
    (CriticalFK.P511.MainTangentExtractionExists_of CriticalFK.P509.MainRawAdmissible_of)
    L10_12_absoluteContinuity_actual_of CriticalFK.P511.L10_12_stationarity_actual_of
    L10_12_core_actual_of

end CriticalFK.P512

#print axioms CriticalFK.P512.L10_12_absoluteContinuity_actual_of
#print axioms CriticalFK.P512.L10_12_core_actual_of
#print axioms CriticalFK.P512.L10_12_main_of
