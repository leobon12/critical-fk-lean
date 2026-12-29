import CriticalFK.I01DefsDiskSurgery
import CriticalFK.P73DiskDecomposition
import CriticalFK.P182Dict

noncomputable section
open scoped Classical
namespace CriticalFK.P503
open ST1 S03 I01 Equiv

theorem isom_positive {p : ℕ} (D : PositiveDisk p) {α : Type}
    (f g : α → α) (P : α → Prop) (r : α) :
    DiskIsomorphism (.inr D) f g P r ↔
      ∃ e : Dart D.1 ≃ α,
        (∀ a, e (edgeFlip D.1 a) = f (e a)) ∧
        (∀ a, e (faceRotation (representative D.2.val).1.val a) = g (e a)) ∧
        (∀ a, a.1 ∈ (representative D.2.val).2 ↔ P (e a)) ∧ e (root D.1) = r := by
  constructor
  · rintro ⟨e,hf,hg,hP,hr,-⟩
    exact ⟨e,hf,hg,hP,Option.some.inj hr⟩
  · rintro ⟨e,hf,hg,hP,hr⟩
    refine ⟨e,hf,hg,hP,congrArg some hr,?_⟩
    intro i hi
    change some (e ((faceRotation (representative D.2.val).1.val)^[i] (root D.1))) = _
    exact congrArg some (((show Function.Semiconj e _ g from hg).iterate_right i _).trans
      (congrArg (g^[i]) hr))

theorem isom_enc {p : ℕ} (D : PositiveDisk p) {α : Type}
    (f g : Perm α) (P : α → Prop) (r : α) :
    DiskIsomorphism (.inr D) f g P r ↔
      Nonempty (P72.Enc (representative D.2.val) f g P r) := by
  rw [isom_positive]
  constructor
  · rintro ⟨e,hf,hg,hP,hr⟩; exact ⟨⟨e,hf,hg,hP,hr⟩⟩
  · rintro ⟨e⟩; exact ⟨e.e,e.flip,e.face,e.crossed,e.root⟩

theorem isom_transport {p : ℕ} {D : Disk p} {α β : Type}
    {f g : α → α} {P : α → Prop} {r : α}
    {f' g' : β → β} {P' : β → Prop}
    (e : α ≃ β) (hf : ∀ a, e (f a) = f' (e a))
    (hg : ∀ a, e (g a) = g' (e a)) (hP : ∀ a, P a ↔ P' (e a))
    (h : DiskIsomorphism D f g P r) : DiskIsomorphism D f' g' P' (e r) := by
  obtain ⟨d,df,dg,dP,dr,db⟩ := h
  refine ⟨d.trans e,fun a => (congrArg e (df a)).trans (hf _),
    fun a => (congrArg e (dg a)).trans (hg _),fun a => (dP a).trans (hP _),?_,?_⟩
  · simpa only [Option.map_map,Option.map_some,Equiv.coe_trans] using
      congrArg (Option.map e) dr
  · intro i hi
    have h := congrArg (Option.map e) (db i hi)
    simpa only [Option.map_map, Option.map_some,Equiv.coe_trans,
      (show Function.Semiconj e g g' from hg).iterate_right i r] using h

theorem isom_unique {p : ℕ} {D E : Disk p} {α : Type}
    {f g : α → α} {P : α → Prop} {r : α}
    (hD : DiskIsomorphism D f g P r) (hE : DiskIsomorphism E f g P r) : D = E := by
  cases D with
  | inl D => simpa [DiskIsomorphism,boundaryDart] using hD
  | inr D =>
    cases E with
    | inl E => simpa [DiskIsomorphism,boundaryDart] using hE
    | inr E =>
      obtain ⟨d,df,dg,dP,dr⟩ := (isom_positive D f g P r).mp hD
      obtain ⟨e,ef,eg,eP,er⟩ := (isom_positive E f g P r).mp hE
      apply congrArg Sum.inr
      apply P182.rawD_injective
      refine ⟨d.trans e.symm,?_,?_,?_,?_⟩
      · intro a; apply e.injective
        change e (e.symm (d (faceRotation _ a))) =
          e (faceRotation _ (e.symm (d a)))
        rw [apply_symm_apply,dg,eg,apply_symm_apply]
      · intro a; apply e.injective
        change e (e.symm (d (edgeFlip _ a))) = e (edgeFlip _ (e.symm (d a)))
        rw [apply_symm_apply,df,ef,apply_symm_apply]
      · intro a; exact (dP a).trans ((by rw [eP,apply_symm_apply] :
          P (d a) ↔ (e.symm (d a)).1 ∈ (representative E.2.val).2))
      · exact e.symm_apply_eq.mpr (dr.trans er.symm)

theorem isReroot_exists {p : ℕ} (D : Disk p) (i : ℕ) : ∃ E, IsReroot D E i := by
  by_cases hp : p = 0
  · exact ⟨D,by simp [IsReroot,hp]⟩
  cases D with
  | inl D => exact (hp D.property).elim
  | inr D =>
    obtain ⟨E,⟨e⟩⟩ := P182.rawD_surjective ((P182.rawD D).reroot i)
      ((P182.rawD D).reroot_isDisk (P182.rawD_isDisk D) i)
    refine ⟨.inr E,?_⟩
    simp only [IsReroot,hp,↓reduceIte]
    refine ⟨_,rfl,?_⟩
    apply (isom_positive E _ _ _ _).mpr
    exact ⟨e.symm.ψ,e.symm.e,e.symm.f,e.symm.A,e.symm.r⟩

theorem isReroot_unique {p : ℕ} {D E F : Disk p} {i : ℕ}
    (hE : IsReroot D E i) (hF : IsReroot D F i) : E = F := by
  by_cases hp : p = 0
  · simp only [IsReroot,hp,↓reduceIte] at hE hF
    exact hE.symm.trans hF
  · simp only [IsReroot,hp,↓reduceIte] at hE hF
    obtain ⟨r,hr,he⟩ := hE
    obtain ⟨s,hs,hf⟩ := hF
    have : r = s := Option.some.inj (hr.symm.trans hs)
    subst s
    exact isom_unique he hf

end CriticalFK.P503
