import CriticalFK.P231CallersOf
import CriticalFK.P1862Main
import CriticalFK.P1862Transfer

/-! P1901, deterministic part. A side of a wall which lies properly inside the region of a present node misses the full layer of the node, if the
node is live (`live_off`). And from the layer of the node to the cells of the disk (`in_cell`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1901
open S10 S11 P214 P223 P202 P231

/-- **A live node with its base mean.** Its full layer misses every side of a wall inside the node which is strictly inside the base. -/
theorem live_off {J : AuxiliaryField} (hJ : Fair J) {W X : Wall} (hW : Occurs (walls false J) W) (hX : Occurs (walls false J) X) (hne : W.loop ≠ X.loop)
    {s u : Side} (hs : X.side u ⊆ W.side s) {a : List ℕ} (hl : Live (swp J W s a)) (he : Even a.length)
    (hf : SideFine (swp J W s a).domain ((swp J W s a).mean * heightGap) (swp J W s a).field)
    (hin : points (sideWindow X u) ⊆ points (swp J W s a).domain) :
    Disjoint (points (sideWindow X u)) (fullLayer (swp J W s a).domain (swp J W s a).mean (swp J W s a).field).trace := by
  obtain ⟨z, hz⟩ := P211.mean_int W s
  have hm := (live_mean hJ hW s a hl).1 he
  have hO := (hf z (by rw [hm, hz])).1
  have hN : swp J W s a = ⟨(swp J W s a).domain, baseMean W s, (swp J W s a).field, true, true⟩ := by
    obtain ⟨h1, h2⟩ := hl
    revert h1 h2 hm
    generalize swp J W s a = N
    rcases N with ⟨D, m, h, p, b⟩
    rintro h1 rfl rfl
    simp only at h1; subst h1; rfl
  rw [disjoint_left]
  intro x hx hxl
  obtain ⟨k, hk, hks⟩ := P201.exists_bl (sideWindow X u).isOpen hx
  obtain ⟨n, b, -, hb, y, hy, hyk⟩ := hO k (hks.trans hin) ⟨x, by rw [← hz, ← hm]; exact hxl, hk⟩
  have e : from' (z : ℝ) (swp J W s a).domain z (swp J W s a).field b = swp J W s (a ++ b) := by
    rw [swp_append, ← hz]
    unfold from'
    rw [← hN]
  rw [e] at hb hy
  exact disjoint_left.1 (drawn_miss hJ.good hW hX hne hs (a ++ b) hb) (hks hyk) hy

/-- A side of a wall inside a region which lies in a side of a wall. -/
theorem side_in {J : AuxiliaryField} (hJ : Fair J) {W X : Wall} (hW : Occurs (walls false J) W) (hX : Occurs (walls false J) X) {s u : Side}
    {R : Set Sph} (hR : IsOpen R) (hRW : pt ⁻¹' R ⊆ points (sideWindow W s)) (hI : X.side u ⊆ R) (hne : X.side u ≠ R) :
    X.side u ⊆ W.side s ∧ W.loop ≠ X.loop := by
  have hS := hJ.good.valid false
  have hWv := valid_of hS hW
  have hXv := valid_of hS hX
  rw [P209.points_sideWindow hWv] at hRW
  have hX2 := P209.sides hXv u
  obtain ⟨x, hx⟩ := hX2.connA.nonempty
  obtain ⟨_, hz, ⟨z, rfl⟩⟩ := _root_.mem_closure_iff.1 ((OnePoint.denseRange_coe (X := ℂ)) x) _ (P209.side_open hXv u) hx
  have hd : Disjoint (X.side u) W.loop.trace := by
    rw [disjoint_left]
    intro x hx hxW
    cases x using OnePoint.rec with
    | infty => exact (hJ.good.ok W hW).1 hxW
    | coe z => exact (side_disj hWv s).le_bot ⟨hRW (hI hx), hxW⟩
  have h1 : X.side u ⊆ W.side s := sub_side hWv hX2.connA.isPreconnected hd ⟨_, hz, hRW (hI hz)⟩
  refine ⟨h1, fun h => hne ?_⟩
  have h2 : W.side s ⊆ X.side u :=
    sub_side hXv (P209.sides hWv s).connA.isPreconnected (h ▸ side_disj hWv s) ⟨_, h1 hz, hz⟩
  have e := Subset.antisymm h1 h2
  refine Subset.antisymm hI fun y hy => ?_
  rw [e]
  cases y using OnePoint.rec with
  | coe z => exact hRW hy
  | infty =>
    have h3 : (OnePoint.infty : Sph) ∈ closure (W.side s) := by
      rw [_root_.mem_closure_iff]
      intro O hO hxO
      obtain ⟨_, hz, ⟨z, rfl⟩⟩ := _root_.mem_closure_iff.1 ((OnePoint.denseRange_coe (X := ℂ)) OnePoint.infty) _ (hO.inter hR) ⟨hxO, hy⟩
      exact ⟨_, hz.1, hRW hz.2⟩
    rw [(P209.sides hWv s).closureA] at h3
    exact h3.resolve_right (hJ.good.ok W hW).1

end CriticalFK.P1901
