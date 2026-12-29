import CriticalFK.F06GridFaceGeometry
import CriticalFK.F06EmbeddedRectangles

/-! # The rectangular grid, together with its exterior, is a sphere tiling -/

namespace CriticalFK.F06.Grid

open Set Function Metric Topology MoT.Top.Moore

abbrev FaceIndex (n : ℕ) := Option (Cell n)

def face {Y : Type*} [TopologicalSpace Y] {n : ℕ} (ψ : ℂ → Y) (a h : ℝ) :
    FaceIndex n → Set Y
  | none => (closure (ψ '' outerRect n a h))ᶜ
  | some c => ψ '' cellFace a h c

def faceBoundary {n : ℕ} (a h : ℝ) : FaceIndex n → Set ℂ
  | none => frontier (outerRect n a h)
  | some c => frontier (cellFace a h c)

def faceEdges {n : ℕ} : FaceIndex n → Set (Edge n)
  | none => outerEdges
  | some c => cellEdges c

theorem face_isFace {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : SphereLike Y) {ψ : ℂ → Y} (hψ : IsOpenEmbedding ψ)
    {n : ℕ} (hn : 0 < n) (a : ℝ) {h : ℝ} (hh : 0 < h) (f : FaceIndex n) :
    IsFace (face ψ a h f) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  cases f with
  | none => exact (exterior_face hY (isFace_embedded_rect hψ
      (by nlinarith : a < a+h*n) (by nlinarith : a < a+h*n))).1
  | some c => exact isFace_embedded_rect hψ (by linarith) (by linarith)

theorem face_frontier {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : SphereLike Y) {ψ : ℂ → Y} (hψ : IsOpenEmbedding ψ)
    {n : ℕ} (hn : 0 < n) (a : ℝ) {h : ℝ} (hh : 0 < h) (f : FaceIndex n) :
    frontier (face ψ a h f) = ψ '' faceBoundary a h f := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  cases f with
  | none =>
    change frontier (closure (ψ '' openRect a (a+h*n) a (a+h*n)))ᶜ = _
    rw [(exterior_face hY (isFace_embedded_rect hψ
      (by nlinarith : a < a+h*n) (by nlinarith : a < a+h*n))).2.1]
    exact frontier_embedded_rect hψ (by nlinarith) (by nlinarith)
  | some c => exact frontier_embedded_rect hψ (by linarith) (by linarith)

theorem faceBoundary_edges {n : ℕ} (hn : 0 < n) (a : ℝ) {h : ℝ}
    (hh : 0 < h) (f : FaceIndex n) :
    faceBoundary a h f = ⋃ e ∈ faceEdges f, edgeSet a h e := by
  cases f with
  | none => exact outerRect_frontier hn a hh
  | some c => exact cellFace_frontier a hh c

theorem faceBoundary_injective {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    Injective (faceBoundary (n := n) a h) := by
  intro f g he
  cases f with
  | none =>
    cases g with
    | none => rfl
    | some c => exact (cellFrontier_ne_outer hn a hh c he.symm).elim
  | some c =>
    cases g with
    | none => exact (cellFrontier_ne_outer hn a hh c he).elim
    | some d => exact congrArg some (cellFrontier_injective a hh he)

theorem face_disjoint {Y : Type*} [TopologicalSpace Y] {ψ : ℂ → Y}
    (hψ : IsOpenEmbedding ψ) {n : ℕ} (a : ℝ) {h : ℝ} (hh : 0 < h)
    {f g : FaceIndex n} (hfg : f ≠ g) : Disjoint (face ψ a h f) (face ψ a h g) := by
  have hext : ∀ c : Cell n, Disjoint (face (n := n) ψ a h none) (face ψ a h (some c)) := by
    intro c
    apply disjoint_left.2
    intro y hy hc
    exact hy (subset_closure (image_mono (cellFace_subset_outer a hh c) hc))
  cases f with
  | none => cases g with
    | none => exact (hfg rfl).elim
    | some c => exact hext c
  | some c => cases g with
    | none => exact (hext c).symm
    | some d =>
      apply disjoint_left.2
      rintro y ⟨x,hx,rfl⟩ ⟨z,hz,he⟩
      have he' := hψ.injective he
      subst z
      exact disjoint_left.1 (cellFace_disjoint a hh (fun h => hfg (congrArg some h))) hx hz

theorem exists_grid_tiling {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hY : SphereLike Y) {ψ : ℂ → Y} (hψ : IsOpenEmbedding ψ)
    {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ T : Tiling Y, T.faces = range (face (n := n) ψ a h) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hface := face_isFace hY hψ hn0 a hh
  have hfi : Injective (face (n := n) ψ a h) := by
    intro f g he
    apply faceBoundary_injective hn a hh
    apply hψ.injective.image_injective
    rw [← face_frontier hY hψ hn0 a hh f, ← face_frontier hY hψ hn0 a hh g, he]
  refine ⟨{
    faces := range (face (n := n) ψ a h)
    finite := finite_range _
    face := ?_
    disj := ?_
    cover := ?_
    two := ?_ }, rfl⟩
  · rintro _ ⟨f,rfl⟩
    exact hface f
  · rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩ he
    exact face_disjoint hψ a hh (fun h => he (congrArg _ h))
  · apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ closure (ψ '' outerRect n a h)
    · have hcl : closure (ψ '' outerRect n a h) = ψ '' closure (outerRect n a h) :=
        closure_image_of_compact hψ.continuous
          (by rw [outerRect,closure_openRect (by nlinarith) (by nlinarith)]
              exact isCompact_closedRect _ _ _ _)
      rw [hcl] at hy
      obtain ⟨z,hz,rfl⟩ := hy
      rw [closed_cells_cover hn0 a hh] at hz
      obtain ⟨c,hc⟩ := mem_iUnion.1 hz
      exact mem_iUnion₂.2 ⟨face ψ a h (some c),mem_range_self _,
        image_closure_subset_closure_image hψ.continuous ⟨z,hc,rfl⟩⟩
    · exact mem_iUnion₂.2 ⟨face ψ a h none,mem_range_self _,subset_closure hy⟩
  · let c : Cell n := (⟨0,hn0⟩,⟨0,hn0⟩)
    exact ⟨face ψ a h none,mem_range_self _,face ψ a h (some c),mem_range_self _,
      hfi.ne (by simp)⟩

end CriticalFK.F06.Grid
