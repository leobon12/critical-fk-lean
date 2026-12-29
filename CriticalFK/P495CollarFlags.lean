import CriticalFK.P495CollarRegions
import CriticalFK.P495RingLabels
import CriticalFK.P495LoopTransport

/-! P495: small flags pass from the cap to the chosen side of the cut sphere. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P495
open S48 S09 S03 ST3

variable {x : FiniteMarked} {t : ST1.Flag x.1.1} {c : P191.CutCode} {e}
  {side : Bool} {F : Frame (codeDisk c side)} {G : Source x.1 ≃ₜ Sphere}
  {η : SourceLoop x.1 → ParametrizedLoop}

theorem collar_ring_point_near (hc : Collar x c e side F G η) {y : LoopDisk}
    {δ α : ℝ} (hbd : BoundaryNear δ F y)
    (hn : ∀ (i : Fin (c.1.1 + c.1.2)) (m : ℕ), m ≤ 2 →
      dist (OnePoint.some (y.label (((ringSlot c side i + (codeDisk c side).1 - 1 + m) %
        (codeDisk c side).1 : ℕ) / ((codeDisk c side).1 : ℝ))) : Sphere)
        (OnePoint.some (y.label ((ringSlot c side i : ℝ) / (codeDisk c side).1))) < α)
    {u : ST1.Flag x.1.1} {i : Fin (c.1.1 + c.1.2)} {b : Bool}
    (he : e (.inl u) = .inr (i, b)) {p : ST1.Triangle}
    (hp : G (ST1.flagInclusion _ u p) ∈ closedDisc) :
    dist (G (ST1.flagInclusion _ u p))
      (OnePoint.some (y.label ((ringSlot c side i : ℝ) / (codeDisk c side).1))) < δ + α := by
  obtain ⟨m, hm, s, v, hv, q, hq⟩ := hc.2.2.2.2.2.1 u i b p he hp
  dsimp only at hq
  have hd := hbd _ s v hv q (hq.symm ▸ hp)
  rw [hq] at hd
  exact (dist_triangle _ _ _).trans_lt (add_lt_add hd (hn i m hm))

theorem collar_flags_near (hcut : CutDarts x t c e) (hc : Collar x c e side F G η)
    {y : LoopDisk} {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hbd : BoundaryNear δ F y) (hfl : FlagsNear δ ∅ F)
    (hn : ∀ (i : Fin (c.1.1 + c.1.2)) (m : ℕ), m ≤ 2 →
      dist (OnePoint.some (y.label (((ringSlot c side i + (codeDisk c side).1 - 1 + m) %
        (codeDisk c side).1 : ℕ) / ((codeDisk c side).1 : ℝ))) : Sphere)
        (OnePoint.some (y.label ((ringSlot c side i : ℝ) / (codeDisk c side).1))) < α) :
    ∀ u p q, G (ST1.flagInclusion _ u p) ∈ closedDisc →
      G (ST1.flagInclusion _ u q) ∈ closedDisc →
      dist (G (ST1.flagInclusion _ u p)) (G (ST1.flagInclusion _ u q)) < 2 * (δ + α) := by
  intro u p q hp hq
  rcases collar_flag_meets hcut hc hp with hu | hu
  · obtain ⟨a, ha⟩ := hu
    obtain ⟨v, -, hr, -⟩ := hc.2.2.2.2.1 u a ha
    obtain ⟨p', hp'⟩ := hr ▸ (show G (ST1.flagInclusion _ u p) ∈ range
      (fun p => G (ST1.flagInclusion _ u p)) from ⟨p, rfl⟩)
    obtain ⟨q', hq'⟩ := hr ▸ (show G (ST1.flagInclusion _ u q) ∈ range
      (fun p => G (ST1.flagInclusion _ u p)) from ⟨q, rfl⟩)
    dsimp only at hp' hq'
    have hd := (hfl v).resolve_right InsideOne.empty p' q' (hp'.symm ▸ hp) (hq'.symm ▸ hq)
    rw [hp', hq'] at hd
    linarith
  · obtain ⟨⟨i, b⟩, he⟩ := (cut_dart_regions hcut).1 u |>.mp hu
    have hp' := collar_ring_point_near hc hbd hn he hp
    have hq' := collar_ring_point_near hc hbd hn he hq
    rw [dist_comm (G (ST1.flagInclusion _ u q))] at hq'
    linarith [dist_triangle (G (ST1.flagInclusion _ u p))
      (OnePoint.some (y.label ((ringSlot c side i : ℝ) / (codeDisk c side).1)))
      (G (ST1.flagInclusion _ u q))]

theorem chart_flags_near {a ε : ℝ} (H : Sphere ≃ₜ Sphere) {S : Set Sphere}
    (hS : H '' closedDisc = S)
    (hmod : ∀ u v : Sphere, dist u v < a → dist (H u) (H v) < ε)
    (hfl : ∀ u p q, G (ST1.flagInclusion _ u p) ∈ closedDisc →
      G (ST1.flagInclusion _ u q) ∈ closedDisc →
      dist (G (ST1.flagInclusion _ u p)) (G (ST1.flagInclusion _ u q)) < a) :
    ∀ u p q, (G.trans H) (ST1.flagInclusion _ u p) ∈ S →
      (G.trans H) (ST1.flagInclusion _ u q) ∈ S →
      dist ((G.trans H) (ST1.flagInclusion _ u p)) ((G.trans H) (ST1.flagInclusion _ u q)) < ε := by
  intro u p q hp hq
  rw [← hS] at hp hq
  have hp' : G (ST1.flagInclusion _ u p) ∈ closedDisc := H.injective.mem_set_image.mp hp
  have hq' : G (ST1.flagInclusion _ u q) ∈ closedDisc := H.injective.mem_set_image.mp hq
  exact hmod _ _ (hfl u p q hp' hq')

#print axioms collar_flags_near
#print axioms chart_flags_near
end CriticalFK.P495
