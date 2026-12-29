import CriticalFK.P221ShieldHull
import CriticalFK.P221RouteReversal

/-! Intersecting protected hulls have a finite local wall bridge. Only
finite occupied-wall depth is used; no bound on an exterior route is assumed. -/
noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

theorem bridge_to_shield {d : DepthReader} (hd : IsGraphDepth d)
    {J : ExtensionArray} {roots : ℕ → ℕ} {H : SharedShield} (hH : ShieldGeometry J H)
    {U : Set Sph} (hHU : H.comparison ⊆ U) (s : ℕ)
    (hfin : ∀ i, (comparisonWalls (J s) i).isSome →
      d (comparisonWalls (J s)) (roots s) i < ⊤)
    {x : WallPoint} (hx : x.2 ∈ wallTrace (comparisonWalls (J s)) x.1)
    (hxH : x.2 ∈ protectedHull (shieldTrace H) H.comparison) :
    ∃ i y, y ∈ (H.arcs i).trace ∧
      localWallDistance (comparisonWalls (J s)) U x (H.vertex s i, y) < ⊤ := by
  have hocc (i : ℕ) (z : Sph) (hz : z ∈ wallTrace (comparisonWalls (J s)) i) :
      d (comparisonWalls (J s)) (roots s) i < ⊤ := by
    cases hi : comparisonWalls (J s) i with
    | none => simp [wallTrace, hi] at hz
    | some W => exact hfin i (by simp [hi])
  have harc (i : Fin (H.size + 1)) :
      (H.arcs i).trace ⊆ wallTrace (comparisonWalls (J s)) (H.vertex s i) :=
    ((hH.1 s).2 i).1.1
  by_cases hxT : x.2 ∈ shieldTrace H
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hxT
    exact ⟨i, x.2, hi, local_contact_finite _ U _ _ x.2
      (hHU (shieldTrace_subset hH hxT)) hx (harc i hi)⟩
  · let C := connectedComponentIn (shieldTrace H)ᶜ x.2
    have hC : IsOpen C := (shieldTrace_closed H).isOpen_compl.connectedComponentIn
    have hxC : x.2 ∈ C := mem_connectedComponentIn hxT
    have hclosure : closure C ⊆ protectedHull (shieldTrace H) H.comparison :=
      (protectedHull_closed (shieldTrace_closed H)).closure_subset_iff.mpr
        (protectedHull_component hxH hxT)
    have hCU : closure C ⊆ U := hclosure.trans ((shield_hull_subset hH).trans hHU)
    let y := (H.arcs 0).start
    have hyT : y ∈ shieldTrace H := mem_iUnion.mpr ⟨0, P220.curve_start_mem _⟩
    have hy : y ∈ wallTrace (comparisonWalls (J s)) (H.vertex s 0) :=
      harc 0 (P220.curve_start_mem _)
    have hdist := finite_full_distance_of_depth (x := x) (y := (H.vertex s 0, y)) hd hx hy
      (hocc _ _ hx) (hocc _ _ hy)
    obtain ⟨r, hr⟩ := (P220.localWallDistance_lt_top_iff _ _ _ _).mp hdist
    obtain ⟨z, hz, hzx⟩ := route_first_exit hC hr hxC
      (fun hyC => connectedComponentIn_subset _ _ hyC hyT)
    have hzT := frontier_complement_component (shieldTrace_closed H) hxT hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzT
    have hzU : z.2 ∈ U := hCU hz.1
    have hzx' : localWallDistance (comparisonWalls (J s)) U x z < ⊤ :=
      (P220.localWallDistance_mono hCU).trans_lt hzx
    obtain ⟨t, ht⟩ := (P220.localWallDistance_lt_top_iff _ _ _ _).mp hzx
    exact ⟨i, z.2, hi, finite_distance_trans hzx'
      (local_contact_finite _ U _ _ _ hzU (P220.route_endpoints ht).2.2 (harc i hi))⟩

theorem intersecting_shield_bridge {d : DepthReader} (hd : IsGraphDepth d)
    {J : ExtensionArray} {roots : ℕ → ℕ} {A B : SharedShield}
    (hA : ShieldGeometry J A) (hB : ShieldGeometry J B)
    {U : Set Sph} (hAU : A.comparison ⊆ U) (hBU : B.comparison ⊆ U)
    (hproper : U ≠ univ)
    (hinter : (protectedHull (shieldTrace A) A.comparison ∩
      protectedHull (shieldTrace B) B.comparison).Nonempty) (s : ℕ)
    (hfin : ∀ i, (comparisonWalls (J s) i).isSome →
      d (comparisonWalls (J s)) (roots s) i < ⊤) :
    ∃ i j x y, x ∈ (A.arcs i).trace ∧ y ∈ (B.arcs j).trace ∧
      localWallDistance (comparisonWalls (J s)) U (A.vertex s i, x) (B.vertex s j, y) < ⊤ := by
  have hneq : protectedHull (shieldTrace A) A.comparison ∩
      protectedHull (shieldTrace B) B.comparison ≠ univ := by
    intro he
    apply hproper
    apply eq_univ_of_univ_subset
    rw [← he]
    exact inter_subset_left.trans ((shield_hull_subset hA).trans hAU)
  rcases protectedHulls_contact (shieldTrace_closed A) (shieldTrace_closed B) hinter hneq
    with ⟨x, hx, hxB⟩ | ⟨y, hyA, hy⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, y, hy, hd'⟩ := bridge_to_shield (roots := roots) (x := (A.vertex s i, x)) hd hB hBU s hfin
      (((hA.1 s).2 i).1.1 hi) hxB
    exact ⟨i, j, x, y, hi, hy, hd'⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    obtain ⟨i, x, hx, hd'⟩ := bridge_to_shield (roots := roots) (x := (B.vertex s j, y)) hd hA hAU s hfin
      (((hB.1 s).2 j).1.1 hj) hyA
    exact ⟨i, j, x, y, hx, hj, finite_distance_reverse hd'⟩

end CriticalFK.P221
