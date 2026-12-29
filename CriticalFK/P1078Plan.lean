import CriticalFK.P1078Assembly
import CriticalFK.P1078Bounded

/-! Independent exterior-domain inputs. All record bookkeeping and the
bounded-domain case are already proved. -/
noncomputable section
set_option autoImplicit false
namespace CriticalFK.P1078

/-- Extend the single-cell Gaussian splice to an admissible ambient window.
The exact statement is FibreStep in P1078Interfaces. Adapt P201.fib_fill
(P201FibStep) and P201.splice (P201Splice), replacing bounded-window Green
estimates by P201.Adm in P201Green; use compact support of each test in the
cutoff argument of P201Limit. P1078Analytic already supplies all
prescription measurability. -/
def Gap1 : Prop := FibreStep

/-- Pass from finite cell records to the complete countable record on an
admissible window. The exact statement is StageLimit in P1078Interfaces.
Adapt P201.gv_lim and ident_lim in P201StageLim: obtain admissible Green
additivity and increasing-open-set convergence from P201.Adm.dual_le/dual_ge.
Use P1078Analytic.stage_presc and P1078Kernel.presc_norm for domination.
This does not require the single-cell splice. -/
def Gap2 : Prop := StageLimit

/-- Regularity and bounded traces after filling all cells, including the
exterior cell. The exact statement is FillGeometry in P1078Interfaces.
Use P1078.exists_kernel, P202.dirichlet_cell (P202Cells), and the admissible
restriction-law argument of P202Fibre. P202.ae_bounded_trace (P202Infinity) handles
each filler. For boundedness of the union, separate the unique exterior
cell from cells inside a fixed ball containing the old trace; use P201FillTopo
for regularity. No finite-stage identity is needed. -/
def Gap3 : Prop := FillGeometry

theorem Gap4_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : CriticalFK.P1013.Gap4 :=
  Gap4_from_interfaces h1 h2 h3

#print axioms Gap4_plan
#print axioms bounded_fresh
#print axioms exists_kernel
#print axioms tv_reveals

end CriticalFK.P1078
