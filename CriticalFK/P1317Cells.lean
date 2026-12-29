import CriticalFK.P1317Core
import CriticalFK.P1211Value

/-! P1317: measurable selection of a child cell and its height. The selected wall
need not be measurable in the child record. The component and its height are. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1317
open S10 P801 P1065

/-- A physical child side is the planar component of the first layer containing
any one of its finite points. This includes child sides containing the pole. -/
theorem child_component {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {W : S10.Wall} (hW : Occurs S W) {s : Side} {n : ℕ} {X : S10.Wall} {u : Side}
    (hX : ChildAt S W s n X u) {z : ℂ} (hz : pt z ∈ X.side u) :
    connectedComponentIn (points (childWindow S W s)) z = points (sideWindow X u) := by
  have hXv := (hS.1 X ⟨n, hX.1⟩).1
  have hzC : z ∈ points (childWindow S W s) := by
    rw [P1211.points_child hS]
    exact ⟨n, X, u, hX, hz⟩
  have hmem := mem_connectedComponentIn hzC
  have hc := isPreconnected_connectedComponentIn (F := points (childWindow S W s)) (x := z)
  refine Subset.antisymm ?_ ?_
  · obtain ⟨m, Y, v, hY, hsub⟩ := P1211.in_one hS hW
      (hc.image pt OnePoint.continuous_coe.continuousOn)
      ⟨pt z, mem_image_of_mem pt hmem⟩ (by
        rintro _ ⟨y, hy, rfl⟩
        have := connectedComponentIn_subset _ _ hy
        rwa [P1211.points_child hS] at this)
    obtain ⟨eX, eu, -⟩ := P1211.child_unique hS hW hX hY hz
      (hsub (mem_image_of_mem pt hmem))
    intro y hy
    rw [P206.points_side, eX, eu]
    exact hsub (mem_image_of_mem pt hy)
  · have he : points (sideWindow X u) = connectedComponentIn (pt ⁻¹' X.loop.trace)ᶜ z := by
      rw [P209.sideWindow_eq hXv hz, P202.points_component]
      exact P209.comp_plane (P209.isClosed_trace _) z
    have hconn : IsPreconnected (points (sideWindow X u)) :=
      he ▸ isPreconnected_connectedComponentIn
    exact hconn.subset_connectedComponentIn (by rwa [P206.points_side]) (child_le hX)

/-- The child-record measurable cell indexed by a rational point. -/
def selectedCell (d : Overlap) (i : ℕ) (ω : d.Ω) : Window :=
  P201.cmp (d.childOpen ω) i

theorem selectedCell_measurable {d : Overlap} {P : Measure d.Ω}
    (hb : IsBase d P) (i : ℕ) : Measurable[d.child] (selectedCell d i) :=
  (P201.meas_cmp i).comp hb.full_child.om

theorem selectedCell_eq {d : Overlap} {P : Measure d.Ω} (hb : IsBase d P) :
    ∀ᵐ ω ∂P, ∀ n X u, ChildAt (d.system ω) (d.wall ω) d.side n X u →
      ∀ i, pt (rationalPoint i) ∈ X.side u → selectedCell d i ω = sideWindow X u := by
  filter_upwards [hb.valid, hb.layer] with ω hv hl n X u hX i hi
  apply TopologicalSpace.Opens.ext
  change connectedComponentIn (points (d.childOpen ω)) (rationalPoint i) = _
  rw [hl.1]
  exact child_component hv.1 hv.2 hX hi

/-- Read the height from the recorded field, without selecting a measurable wall
or assuming that the actual slot height is child-record measurable. -/
def selectedHeight (d : Overlap) (i : ℕ) (ω : d.Ω) : ℝ :=
  P1187.value (d.childMean ω) (rationalPoint i)

theorem measurable_read {Ω : Type} [MeasurableSpace Ω] {g : Ω → PlaneField}
    (hg : Measurable g) (z : ℂ) : Measurable fun ω => P1187.value (g ω) z := by
  unfold P1187.value
  exact Measurable.liminf fun m => @P1187.measurable_ratValue Ω inferInstance ⊤ g hg
    (SimpleFunc.nearestPtInd rationalPoint m z)

theorem selectedHeight_measurable {d : Overlap} {P : Measure d.Ω}
    (hb : IsBase d P) (i : ℕ) : Measurable[d.child] (selectedHeight d i) :=
  @measurable_read d.Ω d.child d.childMean hb.full_child.gm (rationalPoint i)

theorem child_value_eq {d : Overlap} {P : Measure d.Ω} (hb : IsBase d P) :
    ∀ᵐ ω ∂P, ∀ n X u, ChildAt (d.system ω) (d.wall ω) d.side n X u →
      ∀ z ∈ points (sideWindow X u), P1187.value (d.childMean ω) z = d.heights ω n := by
  filter_upwards [hb.valid, hb.mean] with ω hv hm n X u hX z hz
  refine P1187.value_eq (W := sideWindow X u) le_top
    (fun _ _ => InnerProductSpace.harmonicAt_const _) ?_ hz
  intro φ hφ
  have hsub : sideWindow X u ≤ d.U ω := by
    intro y hy
    change y ∈ points (sideWindow X u) at hy
    rw [P206.points_side] at hy
    change y ∈ points (sideWindow (d.wall ω) d.side)
    rw [P206.points_side]
    exact hX.2.2 hy
  rw [(hm φ (hφ.trans hsub)).2]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y ∈ tsupport φ
  · have hyX : pt y ∈ X.side u := by
      have := hφ hy
      rwa [P206.points_side] at this
    rw [P1211.value_cell hv.1 hv.2 hX hyX]
  · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]

theorem selectedHeight_eq {d : Overlap} {P : Measure d.Ω} (hb : IsBase d P) :
    ∀ᵐ ω ∂P, ∀ n X u, ChildAt (d.system ω) (d.wall ω) d.side n X u →
      ∀ i, pt (rationalPoint i) ∈ X.side u → selectedHeight d i ω = d.heights ω n := by
  filter_upwards [child_value_eq hb] with ω h n X u hX i hi
  exact h n X u hX _ (by rwa [P206.points_side])

#print axioms child_component
#print axioms selectedCell_measurable
#print axioms selectedCell_eq
#print axioms selectedHeight_measurable
#print axioms selectedHeight_eq

end CriticalFK.P1317
