import CriticalFK.P439Sphere
import CriticalFK.S49Defs
import IGBlueprint.Lib.N16_1FinMob
import MoT.S16C7A

/-! P612: half-plane changes of coordinates on the whole sphere. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S41 S49 Lib.N16_1Fin

def endMap (c : ℝ) : SphereMap := exchange ∘ translate (c : ℂ) ∘ exchange

theorem endMap_mob (c : ℝ) : Mob (endMap c) :=
  mob_exchange.comp ((mob_translate c).comp mob_exchange)

theorem endMap_cancel (c : ℝ) (z : Sph) : endMap (-c) (endMap c z) = z := by
  simp only [endMap, Function.comp_apply, Lib.N3_2.exchange_exchange]
  have hc := translate_cancel (-(c : ℂ)) (exchange z)
  simp only [neg_neg, Complex.ofReal_neg] at hc ⊢
  rw [hc, Lib.N3_2.exchange_exchange]

theorem mob_conf {F : SphereMap} (h : Mob F) : Conf (localCoord F) hWin hWin := by
  refine ⟨fun z hz => (h.hol z hz).differentiableWithinAt, ?_, fun z hz => (h.at hz).2⟩
  intro z hz w hw he
  apply OnePoint.coe_injective
  apply h.bij.1
  change F (pt z) = F (pt w)
  rw [(h.at hz).1, (h.at hw).1, he]

theorem mob_half_iff {F : SphereMap} (h : Mob F) (z : Sph) : F z ∈ half ↔ z ∈ half := by
  constructor
  · intro hz
    obtain ⟨w, hw, he⟩ := h.half.surjOn hz
    exact h.bij.1 he ▸ hw
  · exact fun hz => h.half.mapsTo hz

theorem mob_closed_iff {F : SphereMap} (h : Mob F) (z : Sph) :
    F z ∈ closure half ↔ z ∈ closure half := by
  have he : h.homeo ⁻¹' half = half := Set.ext fun z => mob_half_iff h z
  have hc : h.homeo ⁻¹' closure half = closure half := by
    rw [h.homeo.preimage_closure, he]
  exact Set.ext_iff.1 hc z

def mobHole (F : SphereMap) (K : Set ℂ) : Set ℂ := flat (F ⁻¹' (pt '' K))

theorem mobHole_closed {F : SphereMap} (h : Mob F) {K : Set ℂ} (hK : IsCompact K) :
    IsClosed (mobHole F K) :=
  (hK.image OnePoint.continuous_coe).isClosed.preimage
    (h.cont.comp OnePoint.continuous_coe)

theorem mobHole_sub {F : SphereMap} (h : Mob F) {K : Set ℂ} (hK : K ⊆ H) :
    mobHole F K ⊆ H := by
  rintro z ⟨w, hw, he⟩
  exact Lib.N6_6.mem_of_pt_mem_half ((mob_half_iff h _).1
    (he ▸ Lib.N6_6.pt_mem_half (hK hw)))

theorem mob_pole_not_hole {F : SphereMap} (h : Mob F) {K : Set ℂ} (hK : K ⊆ H) :
    F pole ∉ pt '' K := by
  rintro ⟨w, hw, he⟩
  have hp := (mob_half_iff h pole).1 (he ▸ Lib.N6_6.pt_mem_half (hK hw))
  exact Lib.N17_2Comp.pole_not_mem_half hp

theorem mob_outside {F : SphereMap} (h : Mob F) (K : Set ℂ) (z : ℂ) :
    F (pt z) ∈ closure half \ (pt '' K) ↔ z ∈ closedH \ mobHole F K := by
  rw [Set.mem_sdiff, mob_closed_iff h, P439.pt_closed]
  rfl

theorem compact_hole {K : Set ℂ} (hc : IsCompact K) (hs : K ⊆ H) :
    P439.hole K = pt '' K := by
  have hs' : K ⊆ closedH := fun z hz => (show 0 < z.im from hs hz).le
  rw [P439.hole, inter_eq_left.2 hs']
  exact (hc.image OnePoint.continuous_coe).isClosed.closure_eq

end CriticalFK.P612
