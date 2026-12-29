import CriticalFK.P73TriangleOrder
import CriticalFK.P84Return
import CriticalFK.P84Words

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03 P84

variable {n : ℕ+} {p : ℕ} {T : Decorated n} (h : IsDisk p T)
  {c : Dart n → Bool} (hc : IsColoring T c) (a : BlueCrossed T c)

abbrev forwardPeriod := Function.minimalPeriod (forwardBlue h hc) a
abbrev forwardLoop := (loopGraph T).connectedComponentMk a.val
abbrev ForwardOutside := retainedDarts (loopEdgeSet T (forwardLoop a))ᶜ

def forwardOrbit : Fin (forwardPeriod h hc a) ≃
    {b : BlueCrossed T c // (loopGraph T).connectedComponentMk b.val = forwardLoop a} :=
  (permOrbitEquiv (forwardBlue h hc) a).trans (Equiv.subtypeEquivRight (fun b => by
    change ((loopBluePerm h hc)⁻¹).SameCycle a b ↔ _
    rw [Perm.sameCycle_inv, loopBlue_sameCycle h hc, eq_comm]))

abbrev forwardAt (i : Fin (forwardPeriod h hc a)) : BlueCrossed T c :=
  (forwardBlue h hc)^[i.val] a

theorem forwardAt_loop (i : Fin (forwardPeriod h hc a)) :
    (loopGraph T).connectedComponentMk (forwardAt h hc a i).val = forwardLoop a :=
  (forwardOrbit h hc a i).property

theorem forwardAt_next (i : Fin (forwardPeriod h hc a)) :
    forwardAt h hc a (cycP _ i) = forwardBlue h hc (forwardAt h hc a i) := by
  change (forwardBlue h hc)^[(i.val+1) % _] a = _
  rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']

theorem forwardLink_loop (i : Fin (forwardPeriod h hc a)) (b : Bool) :
    inTriangleLoop T (forwardLoop a) (blueLink h (forwardAt h hc a i) b) :=
  inTriangleLoop_of_face T _ ⟨(forwardAt h hc a i).val.property, forwardAt_loop h hc a i⟩
    (blueLink_crossed h _ b) (blueLink_face h _ b).symm

def forwardLinkEquiv : Fin (forwardPeriod h hc a) × Bool ≃
    {x : Dart n // inTriangleLoop T (forwardLoop a) x} :=
  Equiv.ofBijective (fun z => ⟨blueLink h (forwardAt h hc a z.1) z.2,
    forwardLink_loop h hc a z.1 z.2⟩) ⟨by
      rintro ⟨i, b⟩ ⟨j, d⟩ he
      have hx := congrArg Subtype.val he
      have hb : b = d := by
        have hh := congrArg c hx
        rwa [blueLink_color h hc, blueLink_color h hc] at hh
      subst d
      have hi : forwardAt h hc a i = forwardAt h hc a j := by
        apply Subtype.ext
        cases b
        · exact (triangleMate_involutive h).injective (Subtype.ext hx)
        · exact Subtype.ext hx
      exact Prod.ext (Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hi)) rfl, by
      rintro ⟨x, hx⟩
      have hxf : faceOf T.1 x ∈ loopFaceSet T (forwardLoop a) :=
        (mem_loopFaceSet T _ _).mpr ⟨x, rfl, hx⟩
      let f : {f : Face T.1.val // f ∈ loopFaceSet T (forwardLoop a)} := ⟨faceOf T.1 x, hxf⟩
      let b := (loopBlueFaceEquiv h hc (forwardLoop a)).symm f
      obtain ⟨i, hi⟩ := (forwardOrbit h hc a).surjective b
      have hb : faceOf T.1 (forwardAt h hc a i).val.val = faceOf T.1 x := by
        have hh := (loopBlueFaceEquiv h hc (forwardLoop a)).apply_symm_apply f
        have hib : forwardAt h hc a i = b.val := congrArg Subtype.val hi
        rw [hib]
        exact congrArg Subtype.val hh
      refine ⟨⟨i, c x⟩, Subtype.ext ?_⟩
      exact (triangle_crossed_color_unique h hc _ x hx.choose hb.symm).symm⟩

def forwardSplit : ForwardOutside a ⊕ (Fin (forwardPeriod h hc a) × Bool) ≃ Dart n :=
  Equiv.ofBijective (Sum.elim Subtype.val (fun z => blueLink h (forwardAt h hc a z.1) z.2)) ⟨by
    rintro (x | z) (y | v) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · change x.val = blueLink h (forwardAt h hc a v.1) v.2 at he
      exact (Finset.mem_compl.mp x.property
        ((mem_loopEdgeSet T _ x.val).mpr (he.symm ▸ forwardLink_loop h hc a v.1 v.2))).elim
    · change blueLink h (forwardAt h hc a z.1) z.2 = y.val at he
      exact (Finset.mem_compl.mp y.property
        ((mem_loopEdgeSet T _ y.val).mpr (he ▸ forwardLink_loop h hc a z.1 z.2))).elim
    · exact congrArg Sum.inr ((forwardLinkEquiv h hc a).injective (Subtype.ext he)), by
    intro x
    by_cases hx : inTriangleLoop T (forwardLoop a) x
    · obtain ⟨z, hz⟩ := (forwardLinkEquiv h hc a).surjective ⟨x, hx⟩
      exact ⟨.inr z, congrArg Subtype.val hz⟩
    · exact ⟨.inl ⟨x, Finset.mem_compl.mpr (fun hh => hx ((mem_loopEdgeSet T _ x).mp hh))⟩, rfl⟩⟩

#print axioms forwardSplit
end CriticalFK.P73
