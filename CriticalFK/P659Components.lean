import CriticalFK.P659Loops

/-! P659: physical loop components stay on one side of a cut. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 ST1 P486 P84 P84.RingData

theorem cut_component_inside {n : ℕ+} {s : Bool} {M : Decorated n}
    {p : ℕ} {D : Disk p} {R I : Type} {G : RingData R I}
    (C : CutOn s M D G) {a : DiskDart D} {u v : Flag n}
    (hu : C.e (.inl u)=.inl (C.emb a))
    (he : physicalLoopKey M u=physicalLoopKey M v) :
    ∃ b, C.e (.inl v)=.inl (C.emb b) := by
  obtain ⟨q,rfl,_⟩ := link_same C C hu
  obtain ⟨b,_,rfl⟩ := (C.comp_iff q v).mp ((loopKey_iff M _ _).mp he).symm
  exact ⟨_,C.isFl_link (C.fl_spec (.inl b)) b.1.2.2 b.1.2.1⟩

theorem translatedLoop_some {n : ℕ+} {M : Decorated n}
    {D : EmbeddedDisk M} {J : JoinedDisk D.filling.1 D.filling.2} {i v : ℕ}
    (h : translatedLoop D J i=some v) :
    ∃ a t u, J.interior.dart a=.inl t ∧ physicalLoopKey (representative J.sample.1) t=i ∧
      D.dart a=.inl u ∧ physicalLoopKey M u=v := by
  unfold translatedLoop at h
  split at h
  · rename_i hh
    exact ⟨hh.choose,hh.choose_spec.choose,hh.choose_spec.choose_spec.choose,
      hh.choose_spec.choose_spec.choose_spec.1,hh.choose_spec.choose_spec.choose_spec.2.1,
      hh.choose_spec.choose_spec.choose_spec.2.2,Option.some.inj h⟩
  · contradiction

#print axioms cut_component_inside
end CriticalFK.P659
