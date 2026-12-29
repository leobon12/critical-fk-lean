import CriticalFK.P659Loops
import CriticalFK.P656Spatial

/-! P659: geometric invariants of either disk of a ring cut. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P490 P486 P84

section ring
variable {R I β : Type} [Finite I] (G : RingData R I) (f : G.Y → β)

theorem ring_blue_vertex (hf : ∀ y, f (G.gFlip y) = f (G.gNext y))
    (i : I) (hb : ∃ j, G.w j = true) :
    f (.inr (G.s⁻¹ i,true)) = f (.inl (G.b i)) := by
  obtain ⟨j,hj⟩ := hb
  have hstep : ∀ i, f (.inr (G.s⁻¹ i,true)) = f (G.gNext (.inr (i,false))) :=
    fun i => hf (.inr (i,false))
  have h1 : ∀ i, G.w i=true → f (.inr (G.s⁻¹ i,true))=f (.inl (G.b i)) := by
    intro i hi
    have h := G.gNext_diff i
    rw [hi] at h
    rw [hstep, (G.b_true i hi).1]
    exact congrArg f h
  refine G.ind_bwd (Q := fun i => f (.inr (G.s⁻¹ i,true))=f (.inl (G.b i))) ?_ (h1 j hj) i
  intro i hi
  cases hw : G.w i
  · have h := G.gNext_same i
    rw [hw] at h
    rw [hstep, ← G.b_false i hw, ← hi, show G.s⁻¹ (G.s i)=i from G.s.symm_apply_apply i]
    exact congrArg f h
  · exact h1 i hw

theorem cut_vertex_turn {n : ℕ+} {p : ℕ} {M : ST1.Decorated n} {D : Disk p}
    {s : Bool} (C : CutOn s M D G) (v : TutteSide M → β)
    (hv : ∀ a, v (tutteNext M (tutteFlip M a))=v a) :
    Turn ⟨p,D⟩ (fun a => v (C.e.symm (.inl (C.emb a)))) := by
  let F : G.Y → β := v ∘ C.e.symm
  have hF : ∀ y, F (G.gFlip y)=F (G.gNext y) := by
    intro y
    obtain ⟨a,rfl⟩ := C.e.surjective y
    rw [← C.flip, ← C.next]
    simp only [F, Function.comp_apply, Equiv.symm_apply_apply]
    have hh := (hv (tutteFlip M a)).symm
    rw [P70.tutteFlip_involutive M a] at hh
    exact hh
  have key : ∀ d, F (.inl (C.emb (diskFlip D d)))=F (.inl (C.emb (diskNext D d))) := by
    intro d
    have hh := hF (.inl (C.emb d))
    change F (.inl (G.a (C.emb d)))=_ at hh
    rw [C.emb_a,dA_apply] at hh
    rw [hh]
    by_cases hd : Bd D d
    · obtain ⟨i,hi⟩ := (C.bd d).1 hd
      have hw : G.w i=true := (C.base i).2 ⟨d,hi⟩
      rw [← hi, G.gNext_base, hw]
      have hb := ring_blue_vertex G F hF (G.s i) ⟨i,hw⟩
      rw [show G.s⁻¹ (G.s i)=i from G.s.symm_apply_apply i,
        (G.b_true i hw).2, hi, C.emb_p,dP_apply] at hb
      exact hb
    · rw [C.out hd,dP_apply]
  intro a
  exact (key (diskFlip D a)).symm.trans (by rw [P490.flip_flip]; rfl)
end ring

section placed
variable {n : ℕ+} {p : ℕ} {M : ST1.Decorated n} {D : Disk p}
  {R I : Type} [Finite I] {G : RingData R I} {s : Bool}
  (C : CutOn s M D G)

def cutEmbedded (t : ST1.Flag n) : EmbeddedDisk M :=
  ⟨⟨p,D⟩,fun a => C.e.symm (.inl (C.emb a)),t,!s⟩

theorem cutEmbedded_injective (t : ST1.Flag n) :
    Function.Injective (cutEmbedded C t).dart :=
  C.e.symm.injective.comp (Sum.inl_injective.comp C.emb_inj)

theorem cutEmbedded_placed (t : ST1.Flag n) : P656.Placed (cutEmbedded C t) := by
  refine ⟨?_,?_,cut_vertex_turn G C (sideOrigin M) (origin_turn M),
    cut_vertex_turn G C (P70.sideColor M) P656.color_turn,?_⟩
  · intro a
    apply C.e.injective
    rw [C.flip]
    simp only [cutEmbedded, Equiv.apply_symm_apply]
    have hh := C.emb_a a
    rw [dA_apply D a] at hh
    exact congrArg Sum.inl hh.symm
  · intro a
    change diskCrossed D a ↔ ∃ t, C.e.symm (.inl (C.emb a))=Sum.inl t
    rw [← C.cross a]
    exact ⟨fun ⟨t,ht⟩ => ⟨t,(C.e.symm_apply_eq).2 ht.symm⟩,
      fun ⟨t,ht⟩ => ⟨t,by rw [← ht,C.e.apply_symm_apply]⟩⟩
  · intro a ha
    have hc := C.col a (C.e.symm (.inl (C.emb a))) (C.e.apply_symm_apply _)
    rw [bd_col D ha] at hc
    change P70.sideColor M (C.e.symm (.inl (C.emb a))) = !s
    cases s <;> simpa using hc

/-- Every nonboundary triangle is literally the same triangle in the sphere. -/
theorem cutEmbedded_next (t : ST1.Flag n) (a : DiskDart D) (ha : ¬ Slot D a) :
    (cutEmbedded C t).dart (diskNext D a)=tutteNext M ((cutEmbedded C t).dart a) := by
  apply C.e.injective
  rw [C.next]
  simp only [cutEmbedded, Equiv.apply_symm_apply]
  simpa only [dP_apply] using (C.out ha).symm
end placed

#print axioms cutEmbedded_placed
#print axioms cutEmbedded_next
end CriticalFK.P659
