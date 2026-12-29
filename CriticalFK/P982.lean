import CriticalFK.P982Samples

/-! Strict-prefix centered lengths, using the earlier target-list statement. -/
namespace CriticalFK.P982

/-- R_lists is an earlier named statement; the geometric fork supplies its
unseparated-target premise at every strict earlier quantum time. -/
theorem Gap3_of (hl : CriticalFK.S44.R_lists) : CriticalFK.P933.Gap3 :=
  Gap3_reduction pairCompatible_of forkUnseparated_of hl

end CriticalFK.P982
