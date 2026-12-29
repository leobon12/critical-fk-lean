import CriticalFK.P290Law
import CriticalFK.P280Density
import CriticalFK.P283Main
import CriticalFK.P284Chain
import CriticalFK.P285Main
import CriticalFK.P286Q1
import CriticalFK.P286Match
import CriticalFK.P287FinalOne
import CriticalFK.P287FinalTail
import CriticalFK.P288Main

/-! P290, 44: `Q6_pieces` and `Q6_law`, without hypotheses. The steps before them in the map are taken from the modules which prove them. -/

set_option autoImplicit false

namespace CriticalFK.P290

theorem chain_of : S41.Q3_chain := P284.Q3_chain_of P280.Q3_lengths_of P280.Q3_density_of

/-- The steps before Q6. -/
theorem inp : Inp where
  hL := P280.Q3_lengths_of
  hQ := P283.Q3_limit_of
  hC := chain_of
  hCL := P285.Q3_chain_limit_of P280.Q3_lengths_of P283.Q3_limit_of chain_of
  h1 := P286.Q1_of chain_of
  hm := P286.Q1_match_of
  h4 := P287.Q4_one_of P280.Q3_lengths_of P283.Q3_limit_of
  ht := P287.Q4_tail_of P280.Q3_lengths_of P283.Q3_limit_of

/-- **Q6, convergence of the pieces of one disk.** -/
theorem Q6_pieces_of : CriticalFK.S41.Q6_pieces := q6_pieces inp P288.Q5_curves_of

/-- **Q6, (C1) as an identity of measures.** -/
theorem Q6_law_of : CriticalFK.S41.Q6_law := q6_law inp P288.Q5_curves_of

end CriticalFK.P290
