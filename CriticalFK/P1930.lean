import CriticalFK.P1930Stage

noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1930
open I01 P579 P1488

theorem source_lt_own {e : PassageCase} {r : ℝ} {y : TargetedSample} {q : Charge}
    (h : (targetedView e r y).charge = some q) : y.source < (y.offspring e r).1 := by
  unfold targetedView at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, E, hE, h⟩ := h
  split_ifs at h with h0
  exact not_le.1 h0

theorem GapOrdinary_of : CriticalFK.P1488.GapOrdinary := by
  intro e d he hh
  obtain ⟨L, hL⟩ := GapOrdinary_sourced e d he hh
  refine ⟨L, fun r P hr hP red y hy hR J hJ => ?_⟩
  obtain ⟨q, h⟩ := raw_of he.1 hh hy
  exact hL r P hr hP red y hy (source_lt_own h.charge) hR J hJ

end CriticalFK.P1930
#print axioms CriticalFK.P1930.GapOrdinary_of
