import CriticalFK.P1947Side
import CriticalFK.P1699Cells
import CriticalFK.P1637Seen
import CriticalFK.K13Same

/-! P1947: the closed cells of the glued sphere: the late descendants of a cell fill it, and `K13.placed`, `K13.core` are the cell. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1947
open I01 S48 S08 P1637

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem shut_continuous (e : SphereClosureMap) : ContinuousOn (closureExtension e) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine e.continuous.congr fun z => ?_
  exact (show closureExtension e z.1 = _ from dite_eq_left z.2).symm

/-- The chart of a cell on the sphere. -/
def onto (Φ : FanSpace T Z) (z : Z) (e : SphereClosureMap) (a : List ℕ) (w : ℂ) : ST1.Sphere := closureExtension e (Φ.view z a w)

theorem onto_continuous {z : Z} (h : ∀ a, P660.GoodStep T (Φ.node z a)) (e : SphereClosureMap) (a : List ℕ) :
    ContinuousOn (onto Φ z e a) (closedBall 0 1) :=
  (shut_continuous e).comp (P1699.view_continuous h a []) (P660.view_maps h a [])

/-- The closure of the image of the open disk. -/
theorem closure_image {X : Type} [TopologicalSpace X] [T2Space X] {f : ℂ → X} (hf : ContinuousOn f (closedBall 0 1)) :
    closure (f '' ball 0 1) = f '' closedBall 0 1 := by
  apply subset_antisymm
  · exact closure_minimal (image_mono ball_subset_closedBall) ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hf).isClosed
  · have e : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
    rw [← e] at hf ⊢
    exact hf.image_closure

theorem cell_onto (q : ℝ × (Bool → Z)) (e : Bool → SphereClosureMap) (A : S12.Address) : gluedCell Φ q e A =
    onto Φ (q.2 (P661.sideOf A).1) (e (P661.sideOf A).1) (P661.sideOf A).2 '' closedBall 0 1 := image_image _ _ _

theorem side_below (a k : S12.Address) : P661.sideOf (K13.below' a k) = ((P661.sideOf a).1,(P661.sideOf a).2 ++ k) := by
  match a, k with
  | [], [] => rfl
  | [], i :: k => rfl
  | 0 :: a, k => rfl
  | (i + 1) :: a, k => rfl

variable {q : ℝ × (Bool → Z)} (hg : ∀ b a, P660.GoodStep T (Φ.node (q.2 b) a)) (ho : ∀ b, P660.Onto Φ (q.2 b))
include hg

theorem cell_closed (e : Bool → SphereClosureMap) (A : S12.Address) : IsClosed (gluedCell Φ q e A) := by
  rw [cell_onto]
  exact ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (onto_continuous (hg _) _ _)).isClosed

theorem cell_below (e : Bool → SphereClosureMap) (a k : S12.Address) : gluedCell Φ q e (K13.below' a k) ⊆ gluedCell Φ q e a := by
  rw [cell_onto, cell_onto, side_below]
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨_, P660.view_maps (hg (P661.sideOf a).1) k (P661.sideOf a).2 hw, ?_⟩
  show closureExtension _ _ = closureExtension _ (Φ.viewFrom _ [] _ w)
  rw [P914.view_append]; rfl

include ho

/-- **The late descendants fill the cell.** -/
theorem late_fill (e : Bool → SphereClosureMap) (a : S12.Address) :
    ⋂ n : ℕ, closure (⋃ k ∈ {k : S12.Address | n ≤ Encodable.encode k}, gluedCell Φ q e (K13.below' a k)) = gluedCell Φ q e a := by
  apply subset_antisymm
  · exact (iInter_subset _ 0).trans (closure_minimal (iUnion₂_subset fun k _ => cell_below hg e a k) (cell_closed hg e a))
  refine subset_iInter fun n => ?_
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ k : S12.Address, Encodable.encode k < n → k.length < d := by
    have hf : {k : S12.Address | Encodable.encode k < n}.Finite := (finite_Iio n).preimage Encodable.encode_injective.injOn
    obtain ⟨M, hM⟩ := (hf.image List.length).bddAbove
    exact ⟨M + 1, fun k hk => Nat.lt_succ_of_le (hM ⟨k, hk, rfl⟩)⟩
  have hc := onto_continuous (hg (P661.sideOf a).1) (e (P661.sideOf a).1) (P661.sideOf a).2
  rw [cell_onto, ← closure_image hc]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨w, hw, rfl⟩
  refine mem_closure_iff.2 fun V hV hVw => ?_
  obtain ⟨k, hk, u, hu, hku⟩ := P660.dense_cells (hg (P661.sideOf a).1) (ho (P661.sideOf a).1) d (P661.sideOf a).2 _
    ((hc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hV) ⟨w, ⟨hw, hVw⟩, hw⟩
  refine ⟨_, hku.2, mem_iUnion₂.2 ⟨k, not_lt.1 fun hlt => absurd (hd k hlt) (by omega), ?_⟩⟩
  rw [cell_onto, side_below]
  refine ⟨u, ball_subset_closedBall hu, ?_⟩
  show closureExtension _ (Φ.viewFrom _ [] _ u) = closureExtension _ _
  rw [P914.view_append]; rfl

omit ho in
theorem placed_eq {t : S12.PrimaryInput} {E : EmbeddedPart} {e : Bool → SphereClosureMap}
    (hE : ∀ A i, E.2 A i = decide (gluedCell Φ q e A ∩ ballUnion i).Nonempty) (a : S12.Address) :
    K13.placed (t,E) a = gluedCell Φ q e a := by
  refine Eq.trans ?_ (code_closed (cell_closed hg e a))
  ext z
  exact forall_congr' fun i => imp_congr_right fun _ => by rw [← hE a i]

theorem core_eq {t : S12.PrimaryInput} {E : EmbeddedPart} (ht : ∀ a, (K13.nodeAt (t,E) a).isSome = true)
    {e : Bool → SphereClosureMap} (hE : ∀ A i, E.2 A i = decide (gluedCell Φ q e A ∩ ballUnion i).Nonempty) (a : S12.Address) :
    K13.core (t,E) a = K13.frame E.1.1.1 '' gluedCell Φ q e a := by
  unfold K13.core
  rw [← late_fill hg ho e a]
  have hs : ∀ n : ℕ, {k : S12.Address | n ≤ Encodable.encode k ∧ (K13.nodeAt (t,E) (K13.below' a k)).isSome = true} =
      {k : S12.Address | n ≤ Encodable.encode k} := fun n => by
    ext k; exact and_iff_left (ht _)
  simp only [hs, placed_eq hg hE]

end CriticalFK.P1947
