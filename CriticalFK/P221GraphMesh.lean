import CriticalFK.P221WallRawMesh
import CriticalFK.P221RawShift

/-! A bounded raw hierarchy supplies a local barrier for global wall balls.
Only inclusion of the representative drawing is used for the mesh cutoff. -/
noncomputable section
open Set Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem fullWallBall_subset_of_root_subset (S : WallSystem) (root base m : ℕ)
    (h : wallTrace S base ⊆ fullWallBall S root m) (n : ℕ) :
    fullWallBall S base n ⊆ fullWallBall S root (m + n) := by
  induction n with
  | zero => simpa only [Nat.add_zero, fullWallBall] using h
  | succ n ih =>
    rintro x (hx | hx)
    · exact fullWallBall_mono S root (by omega) (ih hx)
    · obtain ⟨i, ⟨y, hyi, hy⟩, hxi⟩ := mem_iUnion₂.mp hx
      exact fullWallBall_attach ⟨y, hyi, ih hy⟩ hxi

theorem fullWallBall_subset_of_depth {d : DepthReader} (hd : IsGraphDepth d)
    (S : WallSystem) (root base : ℕ) (hfin : d S root base < ⊤) (n : ℕ) :
    fullWallBall S base n ⊆ fullWallBall S root ((d S root base).toNat + n) := by
  apply fullWallBall_subset_of_root_subset
  rw [fullWallBall_eq_depth hd]
  intro z hz
  refine mem_iUnion₂.mpr ⟨base, ?_, hz⟩
  rw [ENat.natCast_toNat (ne_of_lt hfin)]

/-- One representative raw mesh excludes every late global complementary
component crossing the observation buffer, even if that component started
from another base side. -/
theorem graph_components_eventually_internal (S : WallSystem) (root base m : ℕ)
    (R : HalfNode) (hb : Bornology.IsBounded (points R.domain))
    (hf : ∀ ε > 0,
      {a : List ℕ | ε ≤ diam (closure (points (sweepNode R.domain R.mean R.field a).domain))}.Finite)
    (hdraw : ∀ n, pt '' rawDrawing R.domain R.mean R.field n ⊆ fullWallBall S base n)
    (hbase : wallTrace S base ⊆ fullWallBall S root m)
    (z : ℂ) (r t : ℝ) (hrt : r < t) (hball : ball z t ⊆ points R.domain) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ (pt ⁻¹' fullWallBall S root n)ᶜ ∩ closedBall z r,
      closure (connectedComponentIn (pt ⁻¹' fullWallBall S root n)ᶜ x) ⊆ ball z t := by
  obtain ⟨k, hk⟩ := raw_components_eventually_internal R hb hf z r t hrt
  refine ⟨m + k, ?_⟩
  intro n hn x hx
  let B := pt ⁻¹' fullWallBall S root n
  let T := rawDrawing R.domain R.mean R.field k
  let D := connectedComponentIn Bᶜ x
  have hTB : T ∩ ball z t ⊆ B := by
    rintro y ⟨hy, _⟩
    exact fullWallBall_mono S root hn
      (fullWallBall_subset_of_root_subset S root base m hbase k (hdraw k ⟨y, hy, rfl⟩))
  have hxO : x ∈ ball z t := closedBall_subset_ball hrt hx.2
  have hxT : x ∈ (points R.domain \ T) ∩ closedBall z r :=
    ⟨⟨hball hxO, fun h => hx.1 (hTB ⟨h, hxO⟩)⟩, hx.2⟩
  exact internal_of_drawing_contains (points R.domain) T B D (ball z t)
    R.domain.isOpen isClosed_closure isOpen_ball isPreconnected_connectedComponentIn
    (fun _ h => hball h.2) hTB
    (disjoint_compl_left.mono_left (connectedComponentIn_subset Bᶜ x))
    (mem_connectedComponentIn hx.1) hxO (hk k le_rfl x hxT)

/-- A finite set of entire relative sublevel histories transfers the mesh
times before the callers are considered. Negative offsets are harmless. -/
theorem uniform_graph_internal_of_finite_histories {I : Type*}
    (F : I → ℤ → Set ℂ) (K O : Set ℂ) (hKO : K ⊆ O)
    (ho : ∀ i n, IsOpen (F i n ∩ O))
    (hf : (range (fun i n => F i n ∩ O)).Finite)
    (hm : ∀ i, ∃ N : ℤ, ∀ n ≥ N, ∀ x ∈ F i n ∩ K,
      closure (connectedComponentIn (F i n) x) ⊆ O) :
    ∃ N : ℤ, ∀ i n, N ≤ n → ∀ x ∈ F i n ∩ K,
      closure (connectedComponentIn (F i n) x) ⊆ O := by
  obtain ⟨reps, hreps⟩ := finite_range_representatives _ hf
  choose cutoff hcutoff using hm
  obtain ⟨N, hN⟩ := (reps.finite_toSet.image cutoff).bddAbove
  refine ⟨N, ?_⟩
  intro i n hn x hx
  obtain ⟨j, hj, he⟩ := hreps i
  have he' := congrFun he n
  have hxO : x ∈ F j n ∩ O := by
    rw [← he']
    exact ⟨hx.1, hKO hx.2⟩
  have hxj : x ∈ F j n ∩ K := ⟨hxO.1, hx.2⟩
  have hc := hcutoff j n ((hN ⟨j, hj, rfl⟩).trans hn) x hxj
  have hcl : closure (connectedComponentIn (F i n ∩ O) x) ⊆ O := by
    rw [he']
    exact (closure_mono (connectedComponentIn_mono x inter_subset_left)).trans hc
  rw [← internal_component_eq (F i n ∩ O) (F i n) O (ho i n) rfl
    ⟨hx.1, hKO hx.2⟩ hcl] at hcl
  exact hcl

end CriticalFK.P221
