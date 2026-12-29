import CriticalFK.P29TurnInversion
import CriticalFK.P29SphereChart

noncomputable section
open Set Topology Filter Metric IGBlueprint

namespace CriticalFK.P29
open S15 IGBlueprint.Lib.SphereTopology

/-- Two holomorphic charts suffice on the sphere. -/
def turnChart : Bool → ST2.Sphere ≃ₜ ST2.Sphere
  | false => Homeomorph.refl _
  | true => invertHomeo

def turnRead (b : Bool) (g : ST2.Sphere → ST2.Sphere) (z : ℂ) : ℂ :=
  (turnChart b (g (pt z))).elim 0 id

theorem turnRead_false (g : ST2.Sphere → ST2.Sphere) :
    turnRead false g = S16.planarVersion g := rfl

theorem turnRead_true (g : ST2.Sphere → ST2.Sphere) :
    turnRead true g = fun z => (turnRead false g z)⁻¹ := by
  funext z
  change (invert (g (pt z))).elim 0 id = ((g (pt z)).elim 0 id)⁻¹
  generalize g (pt z) = p
  cases p using OnePoint.rec with
  | infty =>
    change (invert pole).elim 0 id = (0 : ℂ)⁻¹
    rw [invert_pole]
    simp [pt]
  | coe w =>
    change (invert (pt w)).elim 0 id = w⁻¹
    by_cases hw : w = 0
    · subst w
      rw [invert_pt_zero]
      simp [pole, pt]
    · rw [invert_pt_of_ne hw]
      rfl

theorem exists_turnChart (p : ST2.Sphere) : ∃ b, turnChart b p ≠ pole := by
  by_cases hp : p = pole
  · refine ⟨true, ?_⟩
    rw [hp]
    exact OnePoint.coe_ne_infty 0
  · exact ⟨false, hp⟩

theorem continuousAt_turnRead {g : ST2.Sphere → ST2.Sphere} (hg : Continuous g)
    (b : Bool) {x : ℂ} (hx : turnChart b (g (pt x)) ≠ pole) :
    ContinuousAt (turnRead b g) x := by
  have h : ContinuousAt (fun z : ℂ => turnChart b (g (pt z))) x :=
    ((turnChart b).continuous.comp (hg.comp OnePoint.continuous_coe)).continuousAt
  exact ContinuousAt.comp (f := fun z : ℂ => turnChart b (g (pt z)))
    (x := x) (continuousAt_elim hx) h

theorem turnRead_ne_zero {g : ST2.Sphere → ST2.Sphere} {x : ℂ}
    (h0 : turnChart false (g (pt x)) ≠ pole)
    (h1 : turnChart true (g (pt x)) ≠ pole) : turnRead false g x ≠ 0 := by
  intro he
  have hp := pt_elim h0
  change pt (turnRead false g x) = g (pt x) at hp
  rw [he] at hp
  apply h1
  change invert (g (pt x)) = pole
  rw [← hp, invert_pt_zero]

theorem localTurn_chart_iff {g : ST2.Sphere → ST2.Sphere} (hg : Continuous g)
    {x v : ℂ} (b c : Bool) (hb : turnChart b (g (pt x)) ≠ pole)
    (hc : turnChart c (g (pt x)) ≠ pole) :
    LocalTurn (turnRead b g) x v ↔ LocalTurn (turnRead c g) x v := by
  cases b <;> cases c
  · rfl
  · rw [turnRead_true]
    exact (localTurn_inv_iff (continuousAt_turnRead hg false hb)
      (turnRead_ne_zero hb hc)).symm
  · rw [turnRead_true]
    exact localTurn_inv_iff (continuousAt_turnRead hg false hc) (turnRead_ne_zero hc hb)
  · rfl

/-- The local orientation expressed in either finite holomorphic chart. -/
def SphereLocalTurn (g : ST2.Sphere → ST2.Sphere) (x v : ℂ) : Prop :=
  ∃ b, turnChart b (g (pt x)) ≠ pole ∧ LocalTurn (turnRead b g) x v

theorem sphereLocalTurn_iff {g : ST2.Sphere → ST2.Sphere} (hg : Continuous g)
    {x v : ℂ} (b : Bool) (hb : turnChart b (g (pt x)) ≠ pole) :
    SphereLocalTurn g x v ↔ LocalTurn (turnRead b g) x v := by
  constructor
  · rintro ⟨c, hc, ht⟩
    exact (localTurn_chart_iff hg c b hc hb).mp ht
  · exact fun h => ⟨b, hb, h⟩

end CriticalFK.P29
