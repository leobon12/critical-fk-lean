import CriticalFK.T11
import CriticalFK.P266Setup

/-! Theorem 1.1 of the paper (page 4), in the final form `ST4.T1_1_final`: the italic theorem and the guarantee that the subcritical circle averages in it are real integrals. -/
namespace CriticalFK

theorem theorem_1_1 : ST4.T1_1_final :=
  T11.assembled P266.Setup.setup_all

end CriticalFK
