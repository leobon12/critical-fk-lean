import CriticalFK.S20StatementsEntropy
/-! General analysis and finite counting on the owner-defined laws.
These nodes do not supply an actual chart or enumeration. -/
noncomputable section
namespace CriticalFK.I01
/-- E10.1, p.182. Conditioning on one deterministic interval and then sampling
bad addresses with replacement gives the displayed counting density.
Put h = B' N and t = tau (b-1) N. from: D10_8.
Repair: the zero-mass event is excluded; the interval is fixed before sampling. -/
def E10_1 : Prop := S20.E10_1

/-- U10.3.liftEntropy, pp.181–182. The exact entropy against independent
uniform candidate addresses is log(1/P(E)) + d E log(M/K), hence O(N).
from: E10_1, X-KL. Repetitions do not create independent geometric paths. -/
def U10_3_liftEntropy : Prop := S20.U10_3_liftEntropy

/-- Auxiliary kernels and independent phases preserve the full lift entropy.
from: X-KL. This is a general kernel assertion, including continuous auxiliaries. -/
def CommonKernel_entropy : Prop := S20.CommonKernel_entropy

/-- U10.4.conflicts, p.187. A loop-free finite graph given by at most one
outgoing aperture query per vertex has a three-coloring. from: U10_4_record.
General deterministic form; the application discards self-queries first. -/
def U10_4_conflicts : Prop := S20.U10_4_conflicts

/-- U10.4.entropy, p.188. A richer prior may be forgotten after comparing
the newly queried vector to a kernel depending only on the retained prior.
from: U10_3_liftEntropy, X-KL. The log identity is asserted only with the
integrability needed for real arithmetic; no subtraction of infinities. -/
def U10_4_entropy : Prop := S20.U10_4_entropy

/-- U10.4.binary, p.189. Bounded KL transfers events of vanishing reference
probability; zero-probability events are included. from: U10_4_entropy, X-KL.
This gives null transfer, not bounded density. -/
def U10_4_binary : Prop := S20.U10_4_binary

/-- U10.4.record, pp.185–187. Exact buffered completions and universal finite
witness predicates are measurable on the discrete record space.
from: L10_11, U10_3_aperture, U10_3_ring, U10_3_interference.
Repair: the class is countable, uses both anchors, and may be empty. -/
def U10_4_record : Prop := S20.U10_4_record

end CriticalFK.I01
