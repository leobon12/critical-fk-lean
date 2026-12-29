import CriticalFK.P73RootRing
import CriticalFK.P73RootChord

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv P84

theorem period_injective_semiconj {α β : Type} (f : α → α) (g : β → β) (e : α → β)
    (hi : Function.Injective e) (hs : Function.Semiconj e f g) (x : α) :
    Function.minimalPeriod g (e x) = Function.minimalPeriod f x := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro k
  change g^[k] (e x) = e x ↔ f^[k] x = x
  rw [← hs.iterate_right, hi.eq_iff]

variable {n : ℕ+} {p k l : ℕ} {T : Decorated n} (h : IsDisk p T)
  {c : Dart n → Bool} (hc : IsColoring T c)
  (hb : ∀ a ∈ faceDarts T.1 (faceOf T.1 (root n)), c a = true)
  (L : TriangleLoop T) (hL : faceOf T.1 (edgeFlip n (root n)) ∈ loopFaceSet T L)
  (H : RootRing T L c k l) (hk : 0 < k)

theorem RootRing.blue_period :
    Function.minimalPeriod H.G.p (H.G.base ⟨0, by omega⟩) = k := by
  rw [ring_base_period, H.w, H.word.property _ rfl]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact H.word.val.property

include H hk in
theorem RootRing.chord_degree {q k' : ℕ} (D : Disk q) (hk' : 0 < k') (hle : k' ≤ q+1)
    (e : ChordDart D ≃ retainedDarts (componentEdges T.1.val (loopEdgeSet T L)ᶜ (root n)))
    (he : Iso (chordFlip D) (chordFace D k') (chordCrossed D)
      (submapFlip (componentEdges T.1.val (loopEdgeSet T L)ᶜ (root n)))
      (submapBoundary T.1.val (componentEdges T.1.val (loopEdgeSet T L)ᶜ (root n)))
      (fun x => x.val.1 ∈ T.2) e)
    (hr : (e (.inl (.inr ()))).val = root n) : k' = k := by
  let f := fun x => componentDartInclusion T.1.val (loopEdgeSet T L)ᶜ (root n) (e x)
  have hi : Function.Injective f := by
    intro x y heq
    apply e.injective
    exact Subtype.ext (congrArg (fun z : retainedDarts (loopEdgeSet T L)ᶜ => z.val) heq)
  have hf : Function.Semiconj f (chordFace D k') H.G.p := by
    intro x
    dsimp only [f]
    rw [he.face, component_boundary_semiconj, H.p]
  have htip : f (.inr ()) = H.G.base ⟨0,by omega⟩ := by
    apply Subtype.ext
    have hh := congrArg (fun x : retainedDarts (componentEdges T.1.val (loopEdgeSet T L)ᶜ (root n)) => x.val)
      (he.flip (.inl (.inr ())))
    rw [chordFlip_root, submapFlip_apply, hr] at hh
    exact hh.trans (H.first _ rfl).symm
  have hp := period_injective_semiconj (chordFace D k') H.G.p f hi hf (.inr ())
  rw [htip, H.blue_period L hk, (chordFace_periods D k' hk' hle).2] at hp
  exact hp.symm

include h hc hb hL H hk in
theorem RootRing.blue_encoding :
    ∃ q : ℕ, ∃ D : Disk q, k ≤ q+1 ∧
      ∃ e : ChordDart D ≃ retainedDarts (componentEdges T.1.val (loopEdgeSet T L)ᶜ (root n)),
        Iso (chordFlip D) (chordFace D k) (chordCrossed D)
          (submapFlip (componentEdges T.1.val (loopEdgeSet T L)ᶜ (root n)))
          (submapBoundary T.1.val (componentEdges T.1.val (loopEdgeSet T L)ᶜ (root n)))
          (fun x => x.val.1 ∈ T.2) e ∧ (e (.inl (.inr ()))).val = root n := by
  obtain ⟨q,D,k',hk',hle,e,he,hr⟩ := root_chord_encoding h hc hb L hL
  have heq := H.chord_degree L hk D hk' hle e he hr
  subst k'
  exact ⟨q,D,hle,e,he,hr⟩

#print axioms RootRing.blue_encoding
end CriticalFK.P73
