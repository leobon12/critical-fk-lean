import CriticalFK.P291Match
import CriticalFK.P290Final
import CriticalFK.P284Chain
import CriticalFK.P280Lengths
import CriticalFK.P280Density
import CriticalFK.P289Geom
import CriticalFK.P435C2
import CriticalFK.P435Reflect
import CriticalFK.P434Match
import CriticalFK.P281ChainMain
import CriticalFK.P149BoundaryLaw
import CriticalFK.P459Main
import CriticalFK.P454Main
import CriticalFK.P455Main
import CriticalFK.P453Product
import CriticalFK.P457Final
import CriticalFK.P452Exist
import CriticalFK.P458Canon
import CriticalFK.P458Uniq
import CriticalFK.P451
import CriticalFK.P452Kern
import CriticalFK.P457Same

/-! P608: discharge the available earlier inputs of the square-moment proof. -/

set_option autoImplicit false
noncomputable section
namespace CriticalFK.P608

theorem first_cut : CriticalFK.S41.C1 :=
  P291.C1_of P290.Q6_law_of
    (P284.Q3_chain_of P280.Q3_lengths_of P280.Q3_density_of) P289.Q5_geometry_of

theorem second_cut (h : CriticalFK.S41.Q9_first) : CriticalFK.S41.C2 := by
  have hr := P435.Q9_reflect_of (P281.Q3_reflect_chain_of P149.local_chaos)
  exact P435.C2_of h hr (P434.Q9_match_of h hr)

theorem pair_law (h : CriticalFK.S42.Q11_nest) : CriticalFK.S42.Q12_pair :=
  P459.Q12_pair_of
    (P459.Q11_corner_of P454.Q11_masses_of
      (P455.Q11_bridge_of P453.Q11_product_of)
      (P455.Q11_pair_of P453.Q11_product_of) h P457.Q11_shrink_of P452.Q10_exist_of)
    P458.Q12_canonical_of
    (P458.Q12_unique_of P451.Q10_masses_of (P452.Q10_kernels_of P451.Q10_masses_of))
    P457.Q12_read_of

end CriticalFK.P608

#print axioms CriticalFK.P608.first_cut
#print axioms CriticalFK.P608.second_cut
#print axioms CriticalFK.P608.pair_law
