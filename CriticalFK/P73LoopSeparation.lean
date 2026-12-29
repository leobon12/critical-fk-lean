import CriticalFK.P73LoopSubset
import Mathlib.Data.Fintype.Option

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 SimpleGraph

theorem graph_reachable_map_on {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β)
    (f : α → β) (P : α → Prop)
    (hP : ∀ a b, G.Adj a b → P a → P b)
    (hf : ∀ a b, G.Adj a b → P a → H.Reachable (f a) (f b))
    {a b : α} (hab : G.Reachable a b) (ha : P a) : H.Reachable (f a) (f b) := by
  obtain ⟨w⟩ := hab
  induction w with
  | nil => exact .rfl
  | cons h w ih => exact (hf _ _ h ha).trans (ih (hP _ _ h ha))

def componentLabelEquiv {α β : Type} (G : SimpleGraph α) (v : α → β)
    (hs : Function.Surjective v)
    (h : ∀ a b, G.Reachable a b ↔ v a = v b) : G.ConnectedComponent ≃ β :=
  Equiv.ofBijective (Quot.lift v (fun a b hab => (h a b).mp hab)) ⟨by
    intro c d
    refine c.ind ?_
    intro a
    refine d.ind ?_
    intro b hab
    exact ConnectedComponent.eq.mpr ((h a b).mpr hab), by
    intro b
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨G.connectedComponentMk a, rfl⟩⟩

variable {n : ℕ+}

theorem dual_face_reachable (T : Decorated n) (A : Finset (Edge n)) {a b : Dart n}
    (h : faceOf T.1 a = faceOf T.1 b) :
    (clusterGraph (faceRotation T.1.val) A).Reachable a b := by
  apply graph_transfer (vertexGraph (faceRotation T.1.val)) _ _
    (ConnectedComponent.eq.mp h)
  intro x y hxy
  rcases hxy.2 with hxy | hxy
  · subst y; exact cluster_rotate _ _ _
  · subst x; exact (cluster_rotate _ _ _).symm

theorem loop_dual_reachable (T : Decorated n) (L : TriangleLoop T) {a b : Dart n}
    (ha : inTriangleLoop T L a) (hb : inTriangleLoop T L b) :
    (clusterGraph (faceRotation T.1.val) (loopEdgeSet T L)).Reachable a b := by
  obtain ⟨ha, hLa⟩ := ha
  obtain ⟨hb, hLb⟩ := hb
  apply graph_reachable_map_on (loopGraph T) _ Subtype.val
    (fun x => (loopGraph T).connectedComponentMk x = L) _ _
    (ConnectedComponent.eq.mp (hLa.trans hLb.symm)) hLa
  · intro x y hxy hx
    exact (ConnectedComponent.eq.mpr hxy.reachable).symm.trans hx
  · intro x y hxy hx
    have hmx : x.val.1 ∈ loopEdgeSet T L :=
      (mem_loopEdgeSet T L x.val).mpr ⟨x.property, hx⟩
    have hmy : y.val.1 ∈ loopEdgeSet T L :=
      (mem_loopEdgeSet T L y.val).mpr ⟨y.property,
        (ConnectedComponent.eq.mpr hxy.reachable).symm.trans hx⟩
    rcases hxy.2 with (hf | he) | (hf | he)
    · exact dual_face_reachable T _ hf
    · exact he ▸ cluster_flip _ _ x.val hmx
    · exact (dual_face_reachable T _ hf).symm
    · exact (he ▸ cluster_flip _ _ y.val hmy).symm

def loopDeletionLabel (T : Decorated n) (L : TriangleLoop T) (a : Dart n) :
    Option {f : Face T.1.val // f ∉ loopFaceSet T L} :=
  if h : faceOf T.1 a ∈ loopFaceSet T L then none else some ⟨faceOf T.1 a, h⟩

theorem loopDeletionLabel_eq_of_face (T : Decorated n) (L : TriangleLoop T)
    {a b : Dart n} (h : faceOf T.1 a = faceOf T.1 b) :
    loopDeletionLabel T L a = loopDeletionLabel T L b := by
  simp only [loopDeletionLabel, h]

theorem loopDeletionLabel_flip (T : Decorated n) (L : TriangleLoop T) (a : Dart n)
    (ha : a.1 ∈ loopEdgeSet T L) :
    loopDeletionLabel T L a = loopDeletionLabel T L (edgeFlip n a) := by
  have hm := (mem_loopEdgeSet T L a).mp ha
  have hf := (mem_loopFaceSet T L _).mpr ⟨a, rfl, hm⟩
  have hg := (mem_loopFaceSet T L _).mpr
    ⟨edgeFlip n a, rfl, (inTriangleLoop_flip T L a).mpr hm⟩
  simp [loopDeletionLabel, hf, hg]

theorem loopDeletionLabel_eq_iff (T : Decorated n) (L : TriangleLoop T) (a b : Dart n) :
    loopDeletionLabel T L a = loopDeletionLabel T L b ↔
      (clusterGraph (faceRotation T.1.val) (loopEdgeSet T L)).Reachable a b := by
  constructor
  · intro hab
    unfold loopDeletionLabel at hab
    split_ifs at hab with ha hb hb
    · obtain ⟨x, hxa, hx⟩ := (mem_loopFaceSet T L _).mp ha
      obtain ⟨y, hyb, hy⟩ := (mem_loopFaceSet T L _).mp hb
      exact (dual_face_reachable T _ hxa.symm).trans
        ((loop_dual_reachable T L hx hy).trans (dual_face_reachable T _ hyb))
    · exact dual_face_reachable T _ (congrArg Subtype.val (Option.some.inj hab))
  · apply graph_invariant
    intro x y hxy
    have hs : ∀ x, loopDeletionLabel T L x =
        loopDeletionLabel T L ((faceRotation T.1.val) x) := fun x =>
      loopDeletionLabel_eq_of_face T L
        (ConnectedComponent.eq.mpr (permGraph_step (faceRotation T.1.val) x))
    rcases hxy.2 with (hxy | ⟨hm, hxy⟩) | (hxy | ⟨hm, hxy⟩)
    · subst y; exact hs x
    · subst y; exact loopDeletionLabel_flip T L x hm
    · subst x; exact (hs y).symm
    · subst x; exact (loopDeletionLabel_flip T L y hm).symm

theorem loopDeletionLabel_surjective (T : Decorated n) (L : TriangleLoop T) :
    Function.Surjective (loopDeletionLabel T L) := by
  intro z
  cases z with
  | none =>
    obtain ⟨a, ha⟩ := inTriangleLoop_exists T L
    refine ⟨a, ?_⟩
    simp [loopDeletionLabel, (mem_loopFaceSet T L _).mpr ⟨a, rfl, ha⟩]
  | some f =>
    obtain ⟨a, ha⟩ := Quot.exists_rep f.val
    have hfa : faceOf T.1 a = f.val := ha
    refine ⟨a, ?_⟩
    simp only [loopDeletionLabel, hfa, f.property, ↓reduceDIte]

def loopDualComponentEquiv (T : Decorated n) (L : TriangleLoop T) :
    (clusterGraph (faceRotation T.1.val) (loopEdgeSet T L)).ConnectedComponent ≃
      Option {f : Face T.1.val // f ∉ loopFaceSet T L} :=
  componentLabelEquiv _ _ (loopDeletionLabel_surjective T L)
    (fun a b => (loopDeletionLabel_eq_iff T L a b).symm)

theorem loop_dual_components (T : Decorated n) (L : TriangleLoop T) :
    k (faceRotation T.1.val) (loopEdgeSet T L) + (loopFaceSet T L).card =
      vertexCount (faceRotation T.1.val) + 1 := by
  have h := Nat.card_congr (loopDualComponentEquiv T L)
  rw [Finite.card_option] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_coe] at h
  have hle := (loopFaceSet T L).card_le_univ
  unfold k vertexCount
  simp only [← Nat.card_eq_fintype_card, Face] at h hle ⊢
  omega

theorem loop_separates_disk {p : ℕ} {T : Decorated n} (h : IsDisk p T)
    (L : TriangleLoop T) : k T.1.val (loopEdgeSet T L)ᶜ = 2 := by
  have hd := loop_dual_components T L
  rw [loop_faces_edges h L] at hd
  have hc := planar_complement_components T.1 (loopEdgeSet T L)ᶜ
  rw [compl_compl] at hc
  have he := T.1.property.2
  have ha := Finset.card_add_card_compl (loopEdgeSet T L)
  simp only [Fintype.card_fin] at ha
  omega

#print axioms loop_separates_disk
end CriticalFK.P73
