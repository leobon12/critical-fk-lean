import CriticalFK.P1139Heights
import CriticalFK.P1139Layer

/-! P1139: the geometric clauses at every wall of almost every sample, on both sides. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1139
open S10 P202 P209 P38 P203 P801 P1086

/-- The geometric clauses for one layer on the side `s` of `W`. -/
def LayerFacts (s : Side) (W : Wall) (A : Layer) : Prop :=
  ValidLayer (sideWindow W s) A ∧ volume (A.trace ∩ points (sideWindow W s)) = 0 ∧
    IsConnected (A.trace ∪ (points (sideWindow W s))ᶜ) ∧
    ∀ n, CellIndex (sideWindow W s) A n →
      A.label n = W.datum s - 2 * heightGap ∨ A.label n = W.datum s + 2 * heightGap

namespace Sph1
variable {p : Bool} {x : WallSample} (H : Sph1 p x)
include H

theorem inner_null {W : Wall} (hW : Occurs x.2 W) {s : Side} (hs : pole ∉ W.side s) :
    volume (pt ⁻¹' (W.side s \ hol x.2 W s)) = 0 := by
  obtain ⟨a, ha⟩ := exists_ball (H.noPole W hW)
  obtain ⟨k, hk, κ, h1, h2⟩ := H.loc a
  exact (h1 W ⟨hW, ha a le_rfl⟩ s hs).1

theorem trace_null {W : Wall} (hW : Occurs x.2 W) : volume (pt ⁻¹' W.loop.trace) = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, pole ∈ W.side s := by
    rcases pole_side (valid_of H.valid hW) (H.noPole W hW) .left with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨P, v, hP1, hP2, hP3, hP4⟩ := H.parent hW hs
  refine measure_mono_null (preimage_mono fun z hz => ?_) (H.inner_null hP1.1 (H.not_both hP1.1 hP3))
  exact ⟨hP4.2.1 hz, fun h => (child_off H.valid hP1.1 hP4).le_bot ⟨hz, h⟩⟩

theorem side_null {W : Wall} (hW : Occurs x.2 W) (s : Side) :
    volume (pt ⁻¹' (W.side s \ hol x.2 W s)) = 0 := by
  by_cases hs : pole ∈ W.side s
  · obtain ⟨P, v, hP1, hP2, hP3, hP4⟩ := H.parent hW hs
    have hPv := H.not_both hP1.1 hP3
    refine measure_mono_null (preimage_mono (outer_carpet H.valid H.noPole hs hP1.1 hP4 hPv)) ?_
    rw [preimage_union]
    exact measure_union_null (H.inner_null hP1.1 hPv) (H.trace_null hP1.1)
  · exact H.inner_null hW hs

theorem layerFacts {W : Wall} (hW : Occurs x.2 W) (s : Side) : LayerFacts s W (carpetLayer (x, W) s) := by
  have hWv := valid_of H.valid hW
  have hA := carpetLayer_trace (x := (x, W)) H.valid hW s
  obtain ⟨h1, h2, h3⟩ := layer_geometry H.valid H.noPole hW s hA
  refine ⟨h1, by rw [h3]; exact H.side_null hW s, h2, fun n hn => ?_⟩
  have hx1 : pt (rationalPoint n) ∈ W.side s := by
    have := hn.1.1
    rwa [points_sideWindow hWv] at this
  have hx2 : pt (rationalPoint n) ∈ hol x.2 W s := by
    by_contra h
    refine hn.1.2 ?_
    rw [hA]
    change pt (rationalPoint n) ∈ sideCarpet x.2 W s
    rw [sideCarpet_eq H.valid hW]
    exact ⟨subset_closure hx1, h⟩
  obtain ⟨V, u, hV, hz⟩ := hx2
  obtain ⟨X, v, hX, hXc, hVX⟩ := exists_child H.valid hW hV
  have hex : ∃ q, ChildAt (x, W) s n q := ⟨(X, v), hXc, hX.2.2, hVX hz⟩
  have hlab : (carpetLayer (x, W) s).label n = carpetLabel (x, W) s n := by
    have hc := (P208.sideCarpet_closed H.valid hW (t := s)).preimage OnePoint.continuous_coe
    unfold carpetLayer
    split_ifs with h
    · rfl
    · exact (h hc).elim
  have hq := Classical.choose_spec hex
  rw [hlab, carpetLabel, ite_eq_left hex, carpetChild, dite_eq_left hex]
  exact H.child_mean hW hq.1 hq.2.1

end Sph1

theorem ae_sph1 {p : Bool} {Q : Measure WallSample} (h : Inputs p Q)
    (hL : AEMeasurable (fun x : PalmSample => (x.2, liftAtWall x.1.1 x.2)) (wallCampbell Q)) :
    ∀ᵐ x ∂Q, Sph1 p x := by
  have hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid := by
    refine (P208.ae_wallCampbell_iff Q _).2 ?_
    filter_upwards [h.geometry.valid] with x hx W hW
    exact valid_of hx hW
  have hp : ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace :=
    (P208.ae_wallCampbell_iff Q _).2 h.geometry.avoids_pole
  have hb (t : Side) := (P208.ae_wallCampbell_iff Q _).1
    (lift_boundaryHeight hv hL h.gaussian h.counting.1 hp t)
  filter_upwards [h.geometry.valid, h.geometry.avoids_pole,
    sphere_localFacts h.field_layers h.geometry h.local_limit,
    ae_all_iff.2 fun n : ℕ => surrounded h.field_layers h.stabilization.1 h.geometry h.local_limit
      ((n : ℝ) + 1) (by positivity),
    (P208.ae_wallCampbell_iff Q _).1 h.lift, hb .left, hb .right] with x h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, fun W hW t => by cases t; exacts [h6 W hW, h7 W hW]⟩

end CriticalFK.P1139
