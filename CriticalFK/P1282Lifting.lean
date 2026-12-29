import CriticalFK.P1282Outline
import CriticalFK.P490Bridge

noncomputable section
open scoped Classical
namespace CriticalFK.P1282
open I01 S03

theorem reroot_lifting : RerootLifting := by
  intro n M p A A' f t blue i hf hr
  by_cases hp : p = 0
  · have he : A = A' := by simpa [IsReroot, hp] using hr
    subst A'
    exact ⟨f,hf,rfl,rfl,rfl,by simp [hp]⟩
  · obtain ⟨r,hr,e,ef,en,ec,er,eb⟩ :=
      (show ∃ r, boundaryDart A i = some r ∧
        DiskIsomorphism A' (diskFlip A) (diskNext A) (diskCrossed A) r from
        by simpa only [IsReroot, ite_eq_right hp] using hr)
    refine ⟨f ∘ e,hf.comp e.injective,rfl,rfl,rfl,?_⟩
    simp only [ite_eq_right hp]
    exact ⟨r,e,hr,er,ef,en,ec,fun _ => rfl⟩

/-- Reverse the representation equivalence without losing boundary slots. -/
theorem isom_join {p : ℕ} {A : Disk p} {α : Type}
    {flip next : α → α} {crossed : α → Prop} {root : α}
    {e : DiskDart A ≃ α}
    (ef : ∀ a, e (diskFlip A a) = flip (e a))
    (en : ∀ a, e (diskNext A a) = next (e a))
    (ec : ∀ a, diskCrossed A a ↔ crossed (e a))
    (eb : ∀ i < p, (boundaryDart A i).map e = some (next^[i] root)) :
    S48.IsJoin ⟨p,A⟩ flip next crossed root e.symm := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    apply e.injective
    simp only [Equiv.apply_symm_apply,ef]
  · intro a
    apply e.injective
    simp only [Equiv.apply_symm_apply,en]
  · intro a
    simpa only [Equiv.apply_symm_apply] using (ec (e.symm a)).symm
  · intro i hi
    have h := congrArg (Option.map e.symm) (eb i hi)
    simpa only [Option.map_map,e.symm_comp_self,Option.map_id,Option.map_some,id_eq] using h

/-- A boundary base supplies an anchor of the disk's prescribed colour. -/
theorem boundary_anchor {n : ℕ+} {M : ST1.Decorated n} {T : EmbeddedDisk M}
    (hgeo : P506.DiskGeometry T) {i : ℕ} {a : DiskDart T.filling.2}
    (ha : boundaryDart T.filling.2 i = some a) :
    ∃ t : ST1.Flag n, ST1.flagInclusion M.1.val t
      (ST1.triangleCorner (if T.blue then 0 else 2)) = sideOrigin M (T.dart a) := by
  obtain ⟨q,hq,hcolour⟩ := hgeo.colour i a ha
  refine ⟨seam M (triangleFlag M q),?_⟩
  rw [hq]
  dsimp only [sideOrigin]
  rw [hcolour]
  cases T.blue <;> rfl

/-- The root frame reads slot zero from the actual boundary list. -/
theorem rootState_active {n : ℕ+} {M : ST1.Decorated n} {T : EmbeddedDisk M}
    (hp : 0 < T.filling.1) {a : DiskDart T.filling.2}
    (ha : boundaryDart T.filling.2 0 = some a) :
    sideNumber (T.dart a) = T.rootState.frame.active := by
  rcases T with ⟨⟨p,A⟩,f,t,b⟩
  dsimp only at hp ha
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  simp [EmbeddedDisk.rootState,EmbeddedDisk.boundary,List.range_succ_eq_map,ha]

theorem bridge_lifting : BridgeLifting := by
  intro n M p q A B T hper hiso hgeo
  obtain ⟨e,ef,en,ec,er,eb⟩ := hiso
  have hj := isom_join ef en ec eb
  have hp : 0 < T.filling.1 := by omega
  have hroot : boundaryDart T.filling.2 0 = some (e.symm (.inr false)) :=
    hj.2.2.2 0 hp
  have hlt : p+1 < T.filling.1 := by omega
  have hmid : boundaryDart T.filling.2 (p+1) = some (e.symm (.inr true)) := by
    simpa only [P490.iter_mid] using hj.2.2.2 (p+1) hlt
  obtain ⟨t,ht⟩ := boundary_anchor hgeo hmid
  obtain ⟨u,hu⟩ := boundary_anchor hgeo hroot
  refine ⟨fun a => T.dart (e.symm (.inl (.inl a))),
    fun b => T.dart (e.symm (.inl (.inr b))),t,u,?_,?_,?_⟩
  · intro a b h
    exact Sum.inl.inj (Sum.inl.inj (e.symm.injective (hgeo.injective h)))
  · intro a b h
    exact Sum.inr.inj (Sum.inl.inj (e.symm.injective (hgeo.injective h)))
  · refine ⟨e.symm,⟨hj.1,hj.2.1,hj.2.2.1,rootState_active hp hroot⟩,
      fun _ => rfl,fun _ => rfl,rfl,rfl,?_,?_⟩
    · intro _
      exact ht
    · intro _
      exact hu

theorem Gap2_of : CriticalFK.P506.Gap2 :=
  Gap2_from_lifts reroot_lifting bridge_lifting

#print axioms reroot_lifting
#print axioms bridge_lifting
#print axioms Gap2_of

end CriticalFK.P1282
