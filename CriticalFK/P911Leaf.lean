import CriticalFK.P911Data
import CriticalFK.P911Turn
import CriticalFK.P491PlacedLoops

/-! P911: the predicate of the induction, the disks at the leaves, and the sources of all callers. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical
namespace CriticalFK.P911
open S48 I01 S03 P658

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- For all large disks the caller at `a` has a frame which is fine to the depth `e`. -/
def Good (Φ : FanSpace T Z) (X : ℕ → FanInput) (w : ℕ → Window) (z : Z) (a : List ℕ) (e : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∃ J, joinedDisk (X n).1.2 = some J ∧ ∃ c, fanFrom J (X n).2 (w n) a = some c ∧
    ∃ F : Frame c.disk.filling, Fine Φ z a e ε (seeded J (X n).2) c c.disk.dart F (Φ.rooted z a)

variable {Φ : FanSpace T Z} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z}

theorem rooted_same (a : List ℕ) : (Φ.rooted z a).1.1 = (T.disk (Φ.node z a)).1.1 ∧ (Φ.rooted z a).2 = (T.disk (Φ.node z a)).2 := by
  unfold FanSpace.rooted
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- Nothing is known inside of the closed disc. -/
theorem space_leaf (hcap : S48.CapSphere) {D : S08.Filling} {F : Frame D} {y : LoopDisk} (hy : RegularDisk y) {ε : ℝ} (hε : 0 < ε)
    {K : Set (Set ℂ)} (hK : closedBall 0 1 ∈ K) (hb : BoundaryNear ε F y) : SpatialNear ε K F y := by
  have hin : ∀ S ⊆ closedDisc, InsideOne ε K S := fun S hS => ⟨_, hK, fun q hq => by
    obtain ⟨v, hv, rfl⟩ := hS hq
    exact ⟨v, hv, by rw [dist_self]; exact hε⟩⟩
  refine ⟨hb, fun t => .inr (hin _ inter_subset_right), ∅, ∅, Equiv.equivOfIsEmpty _ _, fun h => h.elim, fun i => i.2.elim, ?_, ?_⟩
  · exact fun i _ hi => .inr (hin _ (P491.frame_trace_disc hcap F hi))
  · exact fun j _ => .inr (hin _ ((hy.2.2.2.2.2 j).trans (image_mono ball_subset_closedBall)))

theorem good_leaf (hcap : S48.CapSphere) (hR : Regular Φ z) {d : ℕ} (h : LeafConvergence Φ X w z d) {a : List ℕ} (ha : a.length = d) :
    Good Φ X w z a 0 := by
  intro ε hε
  filter_upwards [(h a ha).2 ε hε] with n ⟨J, hJ, c, hc, F, hF⟩
  refine ⟨J, hJ, c, hc, F, space_leaf hcap (hR.2.2.1 a) hε ⟨[], rfl, (image_id _).symm⟩ hF, fun b hb _ => ?_⟩
  obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hb)
  exact ⟨c, rfl, id, fun _ => rfl, sits_self hcap F hε⟩

/-- The disk of a child, with the root of the finite disk, is the piece of the parent. -/
theorem rooted_child (hR : Regular Φ z) {a : List ℕ} {i : ℕ}
    (hy : RegularDisk (T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a)))) :
    Φ.rooted z (a ++ [i]) = T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a)) := by
  unfold FanSpace.rooted
  rw [hR.2.1 a i]
  unfold FanSpace.given
  dsimp only
  split_ifs with h
  · have h1 := turn_label hy (Φ.marks z (a ++ [i]) 0) (-Φ.marks z (a ++ [i]) 0)
    rw [add_neg_cancel] at h1
    have h2 : (T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a))).label 0 = _ := P114.label_zero _ _
    rw [h2] at h1
    change ((_, (turn _ _).label _), _) = _
    rw [h1]
    rfl
  · rfl

/-- The numbers give a positive perimeter. -/
theorem perimeter_pos (hR : Regular Φ z) {d : ℕ} (hN : NumberConvergence Φ X w z d) {a : List ℕ} (ha : a.length ≤ d) :
    ∀ᶠ n in atTop, ∀ J c, joinedDisk (X n).1.2 = some J → fanFrom J (X n).2 (w n) a = some c → 0 < c.disk.filling.1 := by
  filter_upwards [hN a ha _ (hR.2.2.2.1 a)] with n ⟨J, hJ, c, hc, hn⟩ J' c' hJ' hc'
  obtain rfl := Option.some.inj (hJ.symm.trans hJ')
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  by_contra h0
  have h1 := hn.1
  rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, zero_div, zero_sub, abs_neg] at h1
  exact absurd (le_abs_self _) (not_le.2 h1)

#print axioms good_leaf
#print axioms rooted_child
#print axioms perimeter_pos
end CriticalFK.P911
