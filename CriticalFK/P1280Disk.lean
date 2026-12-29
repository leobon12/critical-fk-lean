import CriticalFK.P1205Lift
import CriticalFK.P1199Disk

/-! P1280: in a disk, the first layer of the normalized field in the bounded side of a wall: its cells
are the bounded sides of the direct children, it has no area, and its labels are the datum plus or minus
twice the height gap. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1280
open S10 P202 P209 P38 P203 P1139 P1167

/-- The first layer of `k` in `V` (with height `d`) describes the direct children of `W` on its
bounded side. -/
structure SideGeo (S : WallSystem) (W : Wall) (V : Window) (d : ℝ) (k : Fld V) : Prop where
  level : Level P1223.good V d k
  cells : ∀ z, z ∈ points V \ (rootLayer V d k).trace ↔
    ∃ X, DirectChild S W (innerSide W) X ∧ z ∈ points (inner X)
  null : volume ((rootLayer V d k).trace ∩ points V) = 0
  label : ∀ X, DirectChild S W (innerSide W) X → ∃ v : ℝ,
    (v = d + 2 * heightGap ∨ v = d - 2 * heightGap) ∧
      ∀ z ∈ points (inner X), layerMean V (rootLayer V d k) z = v

/-- For every wall inside the ball some lift has the geometry; it is the normalized one. -/
def LocalGeo (n : ℕ) (J : LocalAuxiliaryField (fieldBall n)) (S : WallSystem) : Prop :=
  ∀ W ∈ locW n S, ∃ g : Fld (fieldBall n), reduceField commonPeriod g = J ∧
    SideGeo S W (inner W) (innerDatum W) (restrictField (inner W) g)

theorem points_inner {W : Wall} (hW : W.Valid) : points (inner W) = pt ⁻¹' W.side (innerSide W) := by
  unfold P1167.inner
  rw [P202.sw_eq hW, P209.points_sideWindow hW]

theorem layerMean_height {V : Window} {a d : ℝ} {k : Fld V} (h : HeightCompatible d V a k) {z : ℂ}
    {i : ℕ} (hz : z ∈ points (cell V (rootLayer V a k) i)) :
    layerMean V (rootLayer V (a + d) (fieldHeightEquiv V d k)) z = (rootLayer V a k).label i + d := by
  rw [layerMean_of_mem (n := i) (by rw [cell_of_trace_eq V h.1]; exact hz)]
  exact h.2 i (index_of_mem hz)

theorem LocalGeo.congr {p : Bool} {n : ℕ} {S S' : WallSystem} (hS : ValidSystem p S)
    (h : locW n S = locW n S')
    {J : LocalAuxiliaryField (fieldBall n)} (hJ : LocalGeo n J S) : LocalGeo n J S' := by
  intro W hW
  have hW' : W ∈ locW n S := h.ge hW
  obtain ⟨g, hg, H⟩ := hJ W hW'
  have hs := inner_sub_disk (valid_of hS hW'.1) hW'.2 (P1205.innerSide_noPole W)
  have e : ∀ X, DirectChild S W (innerSide W) X ↔ DirectChild S' W (innerSide W) X := fun X =>
    ⟨child_congr h hs, child_congr h.symm hs⟩
  exact ⟨g, hg, H.level, fun z => by simp only [← e]; exact H.cells z, H.null,
    fun X hX => H.label X ((e X).2 hX)⟩

section disk
variable {p : Bool} {U : Window} {c : ℝ} {k : Fld U} (G : Good p U c k)
include G

theorem inner_node {s : List ℕ} (hs : s ≠ []) (ha : ActiveNode U c k s) :
    inner (nodeWall U c k s) = (nodeState U c k s).1 := by
  unfold P1167.inner
  rw [P202.sw_eq (valid_of G.valid (Good.occ hs ha))]
  exact G.window_eq hs ha (P1205.innerSide_noPole _)

theorem localGeo_of_good
    (hcomp : ∀ j : ℤ, ∀ s, ActiveNode U c k s → HeightCompatible ((j : ℝ) * commonPeriod)
      (nodeState U c k s).1 (nodeState U c k s).2 (restrictField (nodeState U c k s).1 k))
    (hlev : ∀ s, ActiveNode U c k s → Level P1223.good (nodeState U c k s).1 (nodeState U c k s).2
      (restrictField (nodeState U c k s).1 k)) {n : ℕ} (hn : fieldBall n ≤ U) :
    LocalGeo n (reduceField commonPeriod (restrictField (fieldBall n) k)) (signedDiskSystem U c k) := by
  rintro W ⟨hW, hWn⟩
  obtain ⟨s, hs, ha, rfl⟩ := (occurs_signedDiskSystem U c k W).1 hW
  have ht := P1205.innerSide_noPole (nodeWall U c k s)
  have hle : inner (nodeWall U c k s) ≤ fieldBall n :=
    P1167.inner_le_ball (valid_of G.valid hW) (G.noPole _ hW) hWn
  obtain ⟨i₀, s₀, rfl⟩ := List.exists_cons_of_ne_nil hs
  obtain ⟨j, hj⟩ := G.heights ha
  have hd : innerDatum (nodeWall U c k (i₀ :: s₀)) =
      (nodeState U c k (i₀ :: s₀)).2 + ((-j : ℤ) : ℝ) * commonPeriod := by
    rw [(hj _ ht).1]; unfold innerDatum; push_cast; ring
  have hres : restrictField (inner (nodeWall U c k (i₀ :: s₀)))
      (fieldHeightEquiv (fieldBall n) (((-j : ℤ) : ℝ) * commonPeriod) (restrictField (fieldBall n) k)) =
      fieldHeightEquiv (inner (nodeWall U c k (i₀ :: s₀))) (((-j : ℤ) : ℝ) * commonPeriod)
        (restrictField (inner (nodeWall U c k (i₀ :: s₀))) k) := by
    rw [restrict_fieldHeightEquiv hle, P202.restrict_restrict hn hle]
  refine ⟨fieldHeightEquiv (fieldBall n) (((-j : ℤ) : ℝ) * commonPeriod) (restrictField (fieldBall n) k),
    (Lib.N21_2Fin.reduce_eq_iff.2 ⟨-j, rfl⟩).symm, ?_⟩
  rw [hres, hd, inner_node G hs ha]
  have hc := hcomp (-j) _ ha
  have hoff : ∀ i, ActiveNode U c k (i :: i₀ :: s₀) →
      inner (nodeWall U c k (i :: i₀ :: s₀)) = cell (nodeState U c k (i₀ :: s₀)).1
        (rootLayer (nodeState U c k (i₀ :: s₀)).1 (nodeState U c k (i₀ :: s₀)).2
          (restrictField (nodeState U c k (i₀ :: s₀)).1 k)) i := fun i hi =>
    inner_node G (List.cons_ne_nil _ _) hi
  have hchild : ∀ X, DirectChild (signedDiskSystem U c k) (nodeWall U c k (i₀ :: s₀))
      (innerSide (nodeWall U c k (i₀ :: s₀))) X →
      ∃ i, ActiveNode U c k (i :: i₀ :: s₀) ∧ X = nodeWall U c k (i :: i₀ :: s₀) := by
    intro X hX
    obtain ⟨r, hr, hb, rfl⟩ := (occurs_signedDiskSystem U c k X).1 hX.1
    obtain ⟨i, rfl⟩ := G.child_node hs ha hr hb ht hX
    exact ⟨i, hb, rfl⟩
  refine ⟨(hlev _ ha).shift _, fun z => ?_, ?_, fun X hX => ?_⟩
  · rw [hc.1]
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := P202.exists_cell hz
      have hai : ActiveNode U c k (i :: i₀ :: s₀) := ⟨ha, P202.index_of_mem hi⟩
      exact ⟨_, P1199.node_child G hs ht hai, by rw [hoff i hai]; exact hi⟩
    · rintro ⟨X, hX, hz⟩
      obtain ⟨i, hai, rfl⟩ := hchild X hX
      rw [hoff i hai] at hz
      exact P201.mem_off.1 (P201.cel_le _ _ (P201.mem_cell.1 hz))
  · rw [hc.1]; exact (G.reg _ ha).2.2.1
  · obtain ⟨i, hai, rfl⟩ := hchild X hX
    refine ⟨_, ?_, fun z hz => layerMean_height hc (i := i) (by rw [← hoff i hai]; exact hz)⟩
    obtain ⟨m, e, he, h1, h2⟩ := G.lat i _ hai
    have h3 : (rootLayer (nodeState U c k (i₀ :: s₀)).1 (nodeState U c k (i₀ :: s₀)).2
        (restrictField (nodeState U c k (i₀ :: s₀)).1 k)).label i =
        (nodeState U c k (i :: i₀ :: s₀)).2 := rfl
    rw [h3, h2, h1]
    rcases he with rfl | rfl
    · left; push_cast; ring
    · right; push_cast; ring

end disk

theorem sphere_geo (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample} (hg : SphereGeometry p Q)
    (hl : LocalDiskLimit p Q) : ∀ᵐ x ∂Q, ∀ n, LocalGeo n (localField (fieldBall n) x.1) x.2 := by
  refine ae_all_iff.2 fun n => ?_
  have h1 := transfer hF hg hl n (LocalGeo n) (by
    filter_upwards [eventually_ge_atTop n] with R hR
    refine ae_mixed hF p R (Φ := fun x =>
      LocalGeo n (reduceField commonPeriod (restrictField (fieldBall n) x.1)) x.2) fun e => ?_
    filter_upwards [ae_good hF (fieldBall_boundedDisk R) p e,
      ae_all_iff.2 fun j : ℤ => s43_ae_node_heightCompatible hF (fieldBall_boundedDisk R)
        (diskBoundary p e) ((j : ℝ) * commonPeriod),
      ae_all_node_properties hF.1 (measurableLocal_level P1223.measurable_good)
        (fun V hV c => ae_level P1223.ae_good hV c) (fieldBall_boundedDisk R) (diskBoundary p e)]
      with k G hc hlev
    exact localGeo_of_good G hc hlev (fieldBall_mono hR))
  filter_upwards [h1] with x hx
  obtain ⟨S, hS, he, hΦ⟩ := hx
  exact hΦ.congr hS he

end CriticalFK.P1280
