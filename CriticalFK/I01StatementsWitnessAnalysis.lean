import CriticalFK.S21StatementsWitness

/-! General finite-word and probability lemmas. The actual finite tests
must still be proved for the adaptive helper reader; none is inferred from
the main-word limit alone. -/
noncomputable section
namespace CriticalFK.I01

/-- L11.1 general extraction lemma, pp.197--198. from: finite-window
compactness and the explicit TypicalFiniteTests premise. This is an analytic
lemma for any observation sequence, not an assertion of those tests. -/
def SparseWitnessExtraction : Prop := S21.SparseWitnessExtraction.{0}

/-- L11.1 general bad-address specialization, pp.197--198.
from: SparseWitnessExtraction,E10_1. The actual helper specialization is a
separate obligation; its reader must preserve the original labeled bases. -/
def L11_1_general : Prop := S21.L11_1

/-- U11.1 separation, p.198. from: the explicit monotone ring chart and
its stated quantitative lower bound. Deterministic in all finite data. -/
def U11_1_Separation : Prop := S21.U11_1_Separation

/-- U11.1 consumption, p.198. from: the exact S08 slot interpreter,
L3_2. The occurrence is tracked from its original starting depth. -/
def U11_1_Consumption : Prop := S21.U11_1_Consumption

/-- U11.1 tags, p.198. from: finite cardinality of the owner WitnessTag.
No filling time or original position is hidden in a tag. -/
def U11_1_Tags : Prop := S21.U11_1_Tags

theorem L11_1_general_of (h : SparseWitnessExtraction) : L11_1_general := by
  intro X m d hd P E bad o a R k aPlus bMinus C c ha hR haPlus hab hb
    hC hc
  dsimp only
  intro hprob hbase htests
  exact h (X × (Fin d → ℤ)) d hd
    (fun n => S20.badAddressLift (P n) (E n) (bad n) d)
    o a R k aPlus bMinus C c ha hR haPlus hab hb hC hc hprob htests

end CriticalFK.I01
