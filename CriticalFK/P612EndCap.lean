import CriticalFK.P612Cap

/-! P612: the closed-half-plane map after changing the closing marks. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S41 S49 Lib.N16_1Fin

def endSphere (c d : ℝ) (φ : ℂ → ℂ) : SphereMap :=
  endMap (-d) ∘ atInfinity φ ∘ endMap c

theorem endMap_cancel' (c : ℝ) (z : Sph) : endMap c (endMap (-c) z) = z := by
  simpa only [neg_neg] using endMap_cancel (-c) z

theorem endMap_outside_inverse (c : ℝ) {K : Set ℂ} (hs : K ⊆ H) :
    BijOn (endMap (-c)) (closure half \ (pt '' K))
      (closure half \ (pt '' mobHole (endMap c) K)) := by
  have hb := mob_outside_bij (endMap_mob c) hs
  refine ⟨?_, (endMap_mob (-c)).bij.1.injOn, ?_⟩
  · intro z hz
    rw [← mob_preimage_outside (endMap_mob c) hs]
    change endMap c (endMap (-c) z) ∈ closure half \ (pt '' K)
    rwa [endMap_cancel']
  · intro z hz
    exact ⟨endMap c z, hb.mapsTo hz, endMap_cancel c z⟩

theorem endSphere_bij {h k : HField} {K K' : Set ℂ} {φ : ℂ → ℂ}
    (M : OutsideMatch h k K K' φ) (Hh : FineLengths h) (Hk : FineLengths k)
    (hc : IsCompact K) (hs : K ⊆ H) (hc' : IsCompact K') (hs' : K' ⊆ H) (c d : ℝ) :
    BijOn (endSphere c d φ) (closure half \ (pt '' mobHole (endMap c) K))
      (closure half \ (pt '' mobHole (endMap d) K')) :=
  (endMap_outside_inverse d hs').comp
    ((cap_bij M Hh Hk hc hs hc' hs').comp (mob_outside_bij (endMap_mob c) hs))

theorem endSphere_cont {h k : HField} {K K' : Set ℂ} {φ : ℂ → ℂ}
    (M : OutsideMatch h k K K' φ) (Hh : FineLengths h) (Hk : FineLengths k)
    (hc : IsCompact K) (hs : K ⊆ H) (c d : ℝ) :
    ContinuousOn (endSphere c d φ) (closure half \ (pt '' mobHole (endMap c) K)) :=
  (endMap_mob (-d)).cont.comp_continuousOn
    ((cap_continuous M Hh Hk hc hs).comp (endMap_mob c).cont.continuousOn
      (mob_outside_bij (endMap_mob c) hs).mapsTo)

theorem endSphere_left {h k : HField} {K K' : Set ℂ} {φ : ℂ → ℂ}
    (M : OutsideMatch h k K K' φ) (hc : IsCompact K) (hs : K ⊆ H) (c d : ℝ) :
    LeftInvOn (endSphere d c (P439.back K φ)) (endSphere c d φ)
      (closure half \ (pt '' mobHole (endMap c) K)) := by
  intro z hz
  have hz' := (mob_outside_bij (endMap_mob c) hs).mapsTo hz
  rw [← compact_hole hc hs] at hz'
  change endMap (-c) (atInfinity (P439.back K φ)
    (endMap d (endMap (-d) (atInfinity φ (endMap c z))))) = z
  rw [endMap_cancel', P439.cap_left M (fun _ hw => P439.back_left M hw) hz', endMap_cancel]

theorem endSphere_pole (c d : ℝ) (φ : ℂ → ℂ)
    (he : atInfinity φ (endMap c pole) = endMap d pole) : endSphere c d φ pole = pole := by
  change endMap (-d) (atInfinity φ (endMap c pole)) = pole
  rw [he, endMap_cancel]

theorem mobHole_iff {F : SphereMap} (hF : Mob F) (K : Set ℂ) {z : ℂ} (hz : z ∈ H) :
    z ∈ mobHole F K ↔ localCoord F z ∈ K := by
  change F (pt z) ∈ pt '' K ↔ _
  rw [(hF.at hz).1, pt_mem_image]

theorem endSphere_local_eq {h k : HField} {K K' : Set ℂ} {φ : ℂ → ℂ}
    (M : OutsideMatch h k K K' φ) (c d : ℝ) {z : ℂ}
    (hz : z ∈ H \ mobHole (endMap c) K) :
    localCoord (endSphere c d φ) z =
      localCoord (endMap (-d)) (φ (localCoord (endMap c) z)) := by
  change value (endMap (-d) (atInfinity φ (endMap c (pt z)))) = _
  rw [((endMap_mob c).at hz.1).1]
  rfl

theorem endSphere_hol {h k : HField} {K K' : Set ℂ} {φ : ℂ → ℂ}
    (M : OutsideMatch h k K K' φ) (c d : ℝ) :
    DifferentiableOn ℂ (localCoord (endSphere c d φ)) (H \ mobHole (endMap c) K) ∧
      MapsTo (localCoord (endSphere c d φ)) (H \ mobHole (endMap c) K) H := by
  have hf : MapsTo (localCoord (endMap c)) (H \ mobHole (endMap c) K) (H \ K) := by
    intro z hz
    exact ⟨((endMap_mob c).at hz.1).2, fun hn => hz.2 ((mobHole_iff (endMap_mob c) K hz.1).2 hn)⟩
  have hd : DifferentiableOn ℂ (localCoord (endMap (-d)) ∘ φ ∘ localCoord (endMap c))
      (H \ mobHole (endMap c) K) :=
    (mob_conf (endMap_mob (-d))).diff.comp
      (M.conf.1.comp ((mob_conf (endMap_mob c)).diff.mono sdiff_subset) hf)
      (M.conf.2.comp hf)
  refine ⟨hd.congr (fun z hz => endSphere_local_eq M c d hz), ?_⟩
  intro z hz
  rw [endSphere_local_eq M c d hz]
  exact ((endMap_mob (-d)).at (M.conf.2 (hf hz))).2

end CriticalFK.P612
