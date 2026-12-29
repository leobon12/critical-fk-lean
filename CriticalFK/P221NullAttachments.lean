import CriticalFK.P221FullWallBalls
import CriticalFK.P215Compact

/-! Closedness of finite-distance balls in a null family of walls.
Only compact traces and the macroscopic-loop bound are needed. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

def WallNullFamily (S : WallSystem) : Prop :=
  ∀ r > 0, {i | ∃ W, S i = some W ∧ r ≤ W.loop.diameter}.Finite

theorem wallTrace_closed (S : WallSystem) (i : ℕ) : IsClosed (wallTrace S i) := by
  cases h : S i with
  | none => simpa [wallTrace, h] using isClosed_empty (X := Sph)
  | some W => simpa [wallTrace, h] using (P215.loop_trace_compact W.loop).isClosed

theorem attached_wall_union_closed (S : WallSystem) (hS : WallNullFamily S)
    (A : Set Sph) (hA : IsClosed A) :
    IsClosed (A ∪ ⋃ i, ⋃ (_ : (wallTrace S i ∩ A).Nonempty), wallTrace S i) := by
  rw [← isOpen_compl_iff, ST3.spherical_open_iff]
  intro x hx
  have hxA : x ∉ A := fun h => hx (Or.inl h)
  obtain ⟨e, he, hball⟩ := (ST3.spherical_open_iff Aᶜ).mp hA.isOpen_compl x hxA
  let r := e / 3
  have hr : 0 < r := div_pos he (by norm_num)
  let F := {i | (wallTrace S i ∩ A).Nonempty ∧
    ∃ W, S i = some W ∧ r ≤ W.loop.diameter}
  have hF : F.Finite := (hS r hr).subset fun _ h => h.2
  have hclosed : IsClosed (⋃ i ∈ F, wallTrace S i) :=
    hF.isClosed_biUnion fun i _ => wallTrace_closed S i
  have hxF : x ∉ ⋃ i ∈ F, wallTrace S i := by
    intro h
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp h
    exact hx (Or.inr (mem_iUnion₂.mpr ⟨i, hi.1, hxi⟩))
  obtain ⟨δ, hδ, hlarge⟩ := (ST3.spherical_open_iff _).mp hclosed.isOpen_compl x hxF
  refine ⟨min r δ, lt_min hr hδ, fun y hxy hy => ?_⟩
  have hxy' : sdist x y < r := hxy.trans_le (min_le_left _ _)
  rcases hy with hy | hy
  · exact hball y (by dsimp [r] at hxy'; linarith) hy
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
    cases hw : S i with
    | none => simpa [wallTrace, hw] using hyi
    | some W =>
      by_cases hsize : r ≤ W.loop.diameter
      · exact hlarge y (hxy.trans_le (min_le_right _ _))
          (mem_iUnion₂.mpr ⟨i, ⟨hi, W, hw, hsize⟩, hyi⟩)
      · obtain ⟨z, hzi, hzA⟩ := hi
        have hyW : y ∈ W.loop.trace := by simpa [wallTrace, hw] using hyi
        have hzW : z ∈ W.loop.trace := by simpa [wallTrace, hw] using hzi
        have hd : sdist y z ≤ W.loop.diameter :=
          Metric.dist_le_diam_of_mem (P215.loop_trace_compact W.loop).isBounded hyW hzW
        have htri : sdist x z ≤ sdist x y + sdist y z := dist_triangle x y z
        apply hball z _ hzA
        dsimp [r] at hxy' hsize
        linarith

theorem fullWallBall_closed (S : WallSystem) (hS : WallNullFamily S)
    (root n : ℕ) : IsClosed (fullWallBall S root n) := by
  induction n with
  | zero => exact wallTrace_closed S root
  | succ n ih => exact attached_wall_union_closed S hS _ ih

theorem comparisonWalls_null (J : AuxiliaryField)
    (h : ∀ p, ValidSystem p (walls p J)) : WallNullFamily (comparisonWalls J) := by
  intro r hr
  let E := {i | ∃ W, walls true J i = some W ∧ r ≤ W.loop.diameter}
  let O := {i | ∃ W, walls false J i = some W ∧ r ≤ W.loop.diameter}
  have hE : E.Finite := (h true).2.2.1 r hr
  have hO : O.Finite := (h false).2.2.1 r hr
  apply ((hE.image (fun i => 2 * i)).union (hO.image (fun i => 2 * i + 1))).subset
  rintro i ⟨W, hi, hsize⟩
  by_cases he : i % 2 = 0
  · apply Or.inl
    refine ⟨i / 2, ⟨W, ?_, hsize⟩, by dsimp only; omega⟩
    simpa [comparisonWalls, he] using hi
  · apply Or.inr
    refine ⟨i / 2, ⟨W, ?_, hsize⟩, by dsimp only; omega⟩
    simpa [comparisonWalls, he] using hi

theorem full_depth_ball_closed {d : DepthReader} (hd : IsGraphDepth d)
    (J : AuxiliaryField) (h : ∀ p, ValidSystem p (walls p J)) (root n : ℕ) :
    IsClosed (⋃ i, ⋃ (_ : d (comparisonWalls J) root i ≤ (n : ℕ∞)),
      wallTrace (comparisonWalls J) i) := by
  rw [← fullWallBall_eq_depth hd]
  exact fullWallBall_closed _ (comparisonWalls_null J h) root n

end CriticalFK.P221
