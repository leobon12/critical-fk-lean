import CriticalFK.P506Plan
import CriticalFK.P503Isom
import CriticalFK.P503Words

/-! A two-step outline for lifting represented ring assemblies. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1283
open I01 S03 P506

/-- Restrict a face isomorphism to the children. Choose the inner anchor from
any ring flag and the outer anchor from the old boundary root's triangle.
This includes zero child perimeters without a positive-perimeter restriction. -/
def FaceLifting : Prop :=
  ∀ (n : ℕ+) (M : ST1.Decorated n) (k q : ℕ) (D : Disk k) (E : Disk q)
    (T : EmbeddedDisk M) (s : F14.Side) (runs : List ℕ),
    FaceAssembly s runs D E T.filling.2 → DiskGeometry T →
    ∃ (f : DiskDart D → TutteSide M) (g : DiskDart E → TutteSide M)
      (d e : ST1.Flag n), Function.Injective f ∧ Function.Injective g ∧
      EmbeddedFaceModel T ⟨⟨k,D⟩,f,d,!T.blue⟩ ⟨⟨q,E⟩,g,e,T.blue⟩ s runs

/-- Transport the dart map along the reroot isomorphism, keeping the anchor
and colour. At perimeter zero the given reroot is equality. -/
def RerootLifting : Prop :=
  ∀ (n : ℕ+) (M : ST1.Decorated n) (q : ℕ) (E E' : Disk q) (i : ℕ)
    (g : DiskDart E → TutteSide M) (e : ST1.Flag n) (b : Bool),
    IsReroot E E' i → Function.Injective g →
    ∃ g' : DiskDart E' → TutteSide M, Function.Injective g' ∧
      EmbeddedReroot ⟨⟨q,E⟩,g,e,b⟩ ⟨⟨q,E'⟩,g',e,b⟩ i

theorem Gap3_plan (hf : FaceLifting) (hr : RerootLifting) : P506.Gap3 := by
  intro n M p s runs a b T _ hT hgeom
  obtain ⟨D,E,E',hroot,ha,hb,hp,hface⟩ := hT
  rcases T with ⟨⟨t,T⟩,f,anchor,blue⟩
  dsimp only at hp
  subst t
  obtain ⟨fd,fe,da,ea,hfd,hfe,hmodel⟩ :=
    hf n M _ _ D E ⟨⟨p,T⟩,f,anchor,blue⟩ s runs hface hgeom
  obtain ⟨fe',hfe',hreroot⟩ := hr n M _ E E' _ fe ea blue hroot hfe
  refine ⟨⟨⟨_,D⟩,fd,da,!blue⟩,⟨⟨_,E'⟩,fe',ea,blue⟩,?_,
    hgeom.injective,hfd,hfe',ha,hb,⟨⟨_,E⟩,fe,ea,blue⟩,hreroot,hmodel⟩
  exact ⟨D,E,E',hroot,ha,hb,rfl,hface⟩

end CriticalFK.P1283
