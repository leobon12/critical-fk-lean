import CriticalFK.P124Proxy
import CriticalFK.P126Pullback

/-! The random-coordinate proxy comparison used on paper p.55 is already
a named statement. P126 proves this case by an auxiliary automorphism and
Haar measure, without the stronger simultaneous version of Devlin,
arXiv:2603.04640, Theorem 1.1, p.4. -/
noncomputable section
namespace CriticalFK.P146

theorem proxy_pullback : CriticalFK.S06.U4_6_pullback_repaired :=
  P126.U4_6_pullback_repaired_of P124.D4_6_proxy_repaired_of

#print axioms P124.D4_6_proxy_repaired_of
#print axioms P126.U4_6_pullback_repaired_of
#print axioms proxy_pullback

end CriticalFK.P146
