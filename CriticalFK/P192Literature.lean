import CriticalFK.S09DefsPlacements

/-! P192: a placement of ALL finite samples, as a named proposition. It is OPEN: not proved
here, and not used by any theorem of P192 (`CountingExhaustion` gets the placements it needs
from its own premise, see `P192Placed.lean`). Only `P191Placement.lean` uses it.

Uniformization theorem for the finite flag surface of a planar map: compact simply connected
Riemann surfaces are conformally the sphere (Koebe, Poincaré 1907; H. P. de Saint-Gervais,
Uniformization of Riemann Surfaces, EMS 2016, Theorem XII.0.1), for the flat cone
structure of page 3 of the paper. -/
namespace CriticalFK.P192

def FinitePlacement : Prop :=
  ∀ x : S09.FiniteSample, ∃ H : S09.Source x ≃ₜ ST3.Sphere, S09.PositivePlacement x H

end CriticalFK.P192
