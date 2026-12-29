import CriticalFK.P1405Tight

/-! `P1299.Gap4`: the discrepancies are asymptotically invariant under a shift by √P. -/
namespace CriticalFK.P1405

theorem Gap4_of : CriticalFK.P1299.Gap4 :=
  Gap4_of_tight fun c hc P hP => params_tight c hc P hP

end CriticalFK.P1405
