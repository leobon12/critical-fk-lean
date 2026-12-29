import CriticalFK.P375Input
import CriticalFK.P375Output
import CriticalFK.P375Owner

/-! P375: all three accounting statements, with no hypotheses. -/
namespace CriticalFK.P375

example : S18.E9_10_accounting := E9_10_accounting_of
example : S18.E9_11_accounting := E9_11_accounting_of
example : S18.Owner_cost_versions := Owner_cost_versions_of

#print axioms E9_10_accounting_of
#print axioms E9_11_accounting_of
#print axioms Owner_cost_versions_of

end CriticalFK.P375
