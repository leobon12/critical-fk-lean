import CriticalFK.P486Reg
import CriticalFK.P486Extend
import CriticalFK.P70InterfaceCircle
import CriticalFK.P266Uniform
import CriticalFK.P266Sphere

/-! P486: a placement of the second collared disk is carried over to the first map. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P486
open ST1 S03 P84 P84.RingData

variable {n n' : ℕ+} {k : ℕ}

/-- The top corner is far from the disk. -/
theorem corner_high (o : Bool) : ht o (triangleCorner 2) = 1 := by cases o <;> simp [ht, triangleCorner]

namespace CutOn
variable {s s' : Bool} {M : Decorated n} {M' : Decorated n'} {D : Disk k} {R I R' I' : Type} {G : RingData R I} {G' : RingData R' I'}
  [Finite I] [Finite I'] (C : CutOn s M D G) (C' : CutOn s' M' D G')

omit [Finite I] in
theorem corner_out {t : Flag n} (h : C.Ring t) : (sheet s M).inc t (triangleCorner 2) ∉ C.setA := by
  rw [C.mem_A]
  rintro (h1 | ⟨-, h1⟩)
  · exact C.inn_not h1 h
  · rw [corner_high] at h1; norm_num at h1

omit [Finite I'] in
theorem place_O {pl : FlagSphere M'.1.val ≃ₜ ST3.Sphere} (h1 : pl '' C'.setL = cir) (h2 : pl.symm OnePoint.infty ∉ C'.setA)
    (hne : C'.setO.Nonempty) : pl '' C'.setO = bal := by
  have h := clop (Homeomorph.refl _) rfl (W := pl '' C'.setO) (pl.isOpenMap _ C'.open_O) ?_ ?_ ?_ (hne.image _)
  · rw [h]; exact image_id _
  · rw [show (Homeomorph.refl ST3.Sphere) '' cir = cir from image_id _, ← h1, ← image_union, ← setA_eq]
    exact pl.isClosedMap _ C'.closed_A
  · rw [show (Homeomorph.refl ST3.Sphere) '' cir = cir from image_id _, ← h1]
    exact (disjoint_image_iff pl.injective).2 C'.disj_OL
  · rintro ⟨x, hx, h⟩
    refine h2 ?_
    rw [← h, pl.symm_apply_apply, setA_eq]; exact Or.inl hx

/-- **The placement carried over.** -/
theorem exists_place (hw : ∃ i, G.w i = true) (hw' : ∃ i, G'.w i = true) {pl : FlagSphere M'.1.val ≃ₜ ST3.Sphere}
    (h1 : pl '' C'.setL = cir) (h2 : pl.symm OnePoint.infty ∉ C'.setA) :
    ∃ H : FlagSphere M.1.val ≃ₜ ST3.Sphere, (∀ t p z, Rel C.fan C'.fan t p z → H ((sheet s M).inc t p) = pl z) ∧
      H '' C.setL = cir ∧ H '' C.setA = dis := by
  have := P70.flagSphere_t2 M.1.val
  have := P70.flagSphere_t2 M'.1.val
  obtain ⟨φ, hφ⟩ := exists_homeo (core D) C.fan C'.fan
  have hA := C.reg_eq C' hw
  have hA' := C'.reg_eq C hw'
  let f : FlagSphere M.1.val → ST3.Sphere := fun x => if h : x ∈ reg C.fan C'.fan then pl (φ ⟨x, h⟩).1 else OnePoint.infty
  have hf : ∀ (x) (h : x ∈ reg C.fan C'.fan), f x = pl (φ ⟨x, h⟩).1 := fun x h => dite_eq_left h
  have hfr : ∀ t p z, Rel C.fan C'.fan t p z → f ((sheet s M).inc t p) = pl z := fun t p z h => by
    rw [hf _ ⟨t, p, z, h, rfl⟩, hφ t p z h]
  obtain ⟨i, hi⟩ := hw
  obtain ⟨⟨b, x₀⟩, hb⟩ := C.ring_oc (C.ring_rf i true) ((C.rf_oc i true).2 hi)
  have hne : C'.setO.Nonempty := by
    refine ⟨(sheet s' M').inc (C'.fl (.inr (b, true))) (triangleCorner 0), C'.mem_O.2 (Or.inr ⟨C'.fl_ring _, ?_⟩)⟩
    rw [show ocb s' M' (C'.fl (.inr (b, true))) = true from C'.fl_oc _]; simp [ht, triangleCorner]
  have hO := C'.place_O h1 h2 hne
  have himA : f '' C.setA = dis := by
    have e : f '' C.setA = pl '' C'.setA := by
      rw [← hA, ← hA']; ext z; constructor
      · rintro ⟨x, hx, rfl⟩; rw [hf x hx]; exact ⟨_, (φ ⟨x, hx⟩).2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨(φ.symm ⟨y, hy⟩).1, (φ.symm ⟨y, hy⟩).2, ?_⟩
        rw [hf _ (φ.symm ⟨y, hy⟩).2, Subtype.coe_eta, φ.apply_symm_apply]
    rw [e, setA_eq, image_union, hO, h1, ← image_union, Metric.ball_union_sphere]
  have himL : f '' C.setL = cir := by
    rw [← h1]
    have hLA : C.setL ⊆ reg C.fan C'.fan := by rw [hA, setA_eq]; exact subset_union_right
    have hLA' : C'.setL ⊆ reg C'.fan C.fan := by rw [hA', setA_eq]; exact subset_union_right
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, p, z, h, rfl⟩ := hLA hx
      rw [hfr t p z h]
      exact ⟨z, (C.rel_ht C' h).2.2 (C.mem_L.1 hx), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨t, p, z, h, rfl⟩ := hLA' hy
      obtain ⟨t', p', h3, h4⟩ := rel_inv h
      refine ⟨z, (C'.rel_ht C h).2.2 (C'.mem_L.1 hy), ?_⟩
      rw [← h3, hfr _ _ _ h4]
  obtain ⟨H, hH⟩ := exists_extension (P266.flagSphere_sphere M.1) (A := C.setA) (L := C.setL) (by rw [setA_eq]; exact subset_union_right)
    C.closed_A (by rw [C.setA_diff]; exact C.open_O) ⟨_, C.corner_out (C.ring_rf i true)⟩
    ((P70.interfaceCircle M (comp M (C.rf i true))).trans (Homeomorph.setCongr (C.setL_eq (C.ring_rf i true)).symm)) (f := f)
    (by
      rw [← hA, continuousOn_iff_continuous_domRestrict]
      refine (pl.continuous.comp (continuous_subtype_val.comp φ.continuous)).congr fun x => ?_
      exact (hf x.1 x.2).symm)
    (by
      rw [← hA]; intro x hx y hy h
      rw [hf x hx, hf y hy] at h
      exact congrArg Subtype.val (φ.injective (Subtype.ext (pl.injective h)))) himA himL
  have hLA : C.setL ⊆ C.setA := by rw [setA_eq]; exact subset_union_right
  refine ⟨H, fun t p z h => ?_, by rw [(hH.mono hLA).image_eq, himL], by rw [hH.image_eq, himA]⟩
  rw [hH (C.mem_A.2 (C.rel_ht C' h).1), hfr t p z h]

#print axioms exists_place
end CutOn
end CriticalFK.P486
