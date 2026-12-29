import CriticalFK.P149FiberCover
import Mathlib.Analysis.Complex.Trigonometric

/-! The open source pieces are singleton classes of the auxiliary quotient.
This concerns the source quotient only; it does not assert singleton fibers
for a map from that quotient into the physical sphere. -/

noncomputable section
open Set Topology Metric
namespace CriticalFK.P149
open S07

theorem regularCarrier_isOpen (v : CornerPath) (A : AuxiliaryModel v) :
    IsOpen (regularCarrier v A) := by
  have he : {OnePoint.infty} ∪ OnePoint.some '' (closedBall (0 : ℂ) 1)ᶜ =
      (OnePoint.some '' closedBall (0 : ℂ) 1)ᶜ := by
    rw [OnePoint.compl_image_coe, union_comm]
  unfold regularCarrier
  rw [he]
  exact ((isCompact_closedBall (0 : ℂ) 1).image
    OnePoint.continuous_coe).isClosed.isOpen_compl.union
      (isOpen_iUnion fun n => OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior)

theorem sideRegion_avoids_regular (v : CornerPath) (A : AuxiliaryModel v) (a : Side) :
    OnePoint.some '' sideRegion v A a ⊆ (regularCarrier v A)ᶜ := by
  rintro _ ⟨z, hz, rfl⟩ ((hinf | hext) | hdisk)
  · exact OnePoint.coe_ne_infty z hinf
  · obtain ⟨y, hy, he⟩ := hext
    have hzy : y = z := OnePoint.coe_injective he
    subst y
    exact hy (by simpa only [mem_closedBall, dist_zero_right] using hz.1.le)
  · obtain ⟨n, y, hy, he⟩ := mem_iUnion.mp hdisk
    have hzy : y = z := OnePoint.coe_injective he
    subst y
    exact hz.2.2 n (interior_subset hy)

theorem sideRegion_closure_avoids_regular
    (v : CornerPath) (A : AuxiliaryModel v) (a : Side) :
    OnePoint.some '' closure (sideRegion v A a) ⊆ (regularCarrier v A)ᶜ :=
  (image_closure_subset_closure_image OnePoint.continuous_coe).trans
    (closure_minimal (sideRegion_avoids_regular v A a)
      (regularCarrier_isOpen v A).isClosed_compl)

theorem sideMap_closedBall_avoids_regular {v : CornerPath} {A : AuxiliaryModel v}
    (h : PrimeSideAccess v A) (a : Side) :
    A.sideMap a '' closedBall (0 : ℂ) 1 ⊆ (regularCarrier v A)ᶜ := by
  rintro _ ⟨z, hz, rfl⟩
  apply sideRegion_closure_avoids_regular v A a
  by_cases hi : z ∈ ball (0 : ℂ) 1
  · obtain ⟨e, he⟩ := (h a).1
    exact ⟨(e ⟨z, hi⟩).val, subset_closure (e ⟨z, hi⟩).property, (he ⟨z, hi⟩).symm⟩
  · have hb : z ∈ sphere (0 : ℂ) 1 := le_antisymm hz (not_lt.mp hi)
    have hm : A.sideMap a z ∈ OnePoint.some '' frontier (sideRegion v A a) := by
      rw [← (h a).2.1]
      exact mem_image_of_mem _ hb
    exact image_mono frontier_subset_closure hm

theorem primePoint_mem_sphere (v : CornerPath) (a : Side) (u : ℝ) :
    primePoint v a u ∈ sphere (0 : ℂ) 1 := by
  simp [primePoint, Complex.norm_exp]

theorem classHull_subset_closedBall (v : CornerPath) (u : Occurrence v) :
    classHull v u ⊆ closedBall (0 : ℂ) 1 := by
  apply convexHull_min _ (convex_closedBall (0 : ℂ) 1)
  rintro z ⟨w, _, rfl⟩
  exact sphere_subset_closedBall (primePoint_mem_sphere v w.val.1 w.val.2)

theorem hullGenerator_avoids_regular {v : CornerPath} {A : AuxiliaryModel v}
    (h : PrimeSideModel v A) {x y : AuxiliarySphere} (hxy : HullGenerator v A x y) :
    x ∉ regularCarrier v A ∧ y ∉ regularCarrier v A := by
  rcases hxy with ⟨u, hx, hy⟩ | ⟨u, w, _, rfl, rfl⟩
  · exact ⟨sideMap_closedBall_avoids_regular h.1 u.val.1
      (image_mono (classHull_subset_closedBall v u) hx),
      sideMap_closedBall_avoids_regular h.1 u.val.1
        (image_mono (classHull_subset_closedBall v u) hy)⟩
  · constructor
    · rw [← h.2.2.1 u]
      exact sideMap_closedBall_avoids_regular h.1 u.val.1
        ⟨_, sphere_subset_closedBall (primePoint_mem_sphere v u.val.1 u.val.2), rfl⟩
    · rw [← h.2.2.1 w]
      exact sideMap_closedBall_avoids_regular h.1 w.val.1
        ⟨_, sphere_subset_closedBall (primePoint_mem_sphere v w.val.1 w.val.2), rfl⟩

/-- An equivalence closure cannot acquire a nontrivial class at a point
which is avoided by both ends of every generator. -/
theorem eqvGen_eq_or_avoids {X : Type*} (R : X → X → Prop) (U : Set X)
    (hR : ∀ x y, R x y → x ∉ U ∧ y ∉ U) {x y : X}
    (h : Relation.EqvGen R x y) : x = y ∨ (x ∉ U ∧ y ∉ U) := by
  induction h with
  | rel x y h => exact Or.inr (hR x y h)
  | refl => exact Or.inl rfl
  | symm _ _ _ ih => exact ih.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨hx, hy⟩
    · exact ih₂
    rcases ih₂ with rfl | ⟨_, hz⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hz⟩

theorem regular_source_fiber {v : CornerPath} {A : AuxiliaryModel v}
    (h : PrimeSideModel v A) {x : AuxiliarySphere} (hx : x ∈ regularCarrier v A) :
    auxiliaryProjection v A ⁻¹' {auxiliaryProjection v A x} = {x} := by
  ext y
  constructor
  · intro he
    have hr : Relation.EqvGen (HullGenerator v A) y x := Quotient.exact he
    exact (eqvGen_eq_or_avoids _ _ (fun _ _ => hullGenerator_avoids_regular h) hr).elim
      id (fun hn => (hn.2 hx).elim)
  · rintro rfl
    rfl

theorem regularImage_preimage {v : CornerPath} {A : AuxiliaryModel v}
    (h : PrimeSideModel v A) :
    auxiliaryProjection v A ⁻¹' regularImage v A = regularCarrier v A := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    have hx : x ∈ auxiliaryProjection v A ⁻¹' {auxiliaryProjection v A y} := he.symm
    rw [regular_source_fiber h hy] at hx
    exact hx ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem regularImage_isOpen {v : CornerPath} {A : AuxiliaryModel v}
    (h : PrimeSideModel v A) : IsOpen (regularImage v A) := by
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen (auxiliaryProjection v A ⁻¹' regularImage v A)
  rw [regularImage_preimage h]
  exact regularCarrier_isOpen v A

end CriticalFK.P149
