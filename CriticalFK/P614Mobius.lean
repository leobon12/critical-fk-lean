import CriticalFK.P614Local
import CriticalFK.P38Mobius

/-! Regularity is invariant under changes of spherical conformal coordinate.
The pole and the omitted points of a finite chart are explicit exceptions. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint

namespace CriticalFK.P614

/-- A spherical homeomorphism which is conformal off countably many finite
points preserves regularity, including for traces which pass through infinity. -/
theorem regular_homeomorph_image {f : Sph ≃ₜ Sph} {g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) (hi : InjOn g U)
    (hfg : ∀ z ∈ U, f (pt z) = pt (g z)) (heU : Uᶜ.Countable)
    {c : Set Sph} (hc : Regular (pt ⁻¹' c)) (hclosed : IsClosed c) :
    Regular (pt ⁻¹' (f '' c)) := by
  obtain ⟨_, e, he, hlocal⟩ := hc
  let E : Set Sph := {pole} ∪ pt '' (e ∪ Uᶜ)
  have hE : E.Countable := (countable_singleton _).union ((he.union heU).image pt)
  refine ⟨(f.isClosedMap _ hclosed).preimage OnePoint.continuous_coe,
    pt ⁻¹' (f '' E), (hE.image f).preimage OnePoint.coe_injective, ?_⟩
  rintro y ⟨⟨x, hxc, hxy⟩, hyE⟩
  have hxE : x ∉ E := fun hx => hyE ⟨x, hx, hxy⟩
  have hxp : x ≠ pole := fun hx => hxE (Or.inl (mem_singleton_iff.2 hx))
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hxp
  have hzU : z ∈ U := by
    by_contra hz
    exact hxE (Or.inr ⟨z, Or.inr hz, rfl⟩)
  have hze : z ∉ e := fun hz => hxE (Or.inr ⟨z, Or.inl hz, rfl⟩)
  have hzy : g z = y := OnePoint.coe_injective ((hfg z hzU).symm.trans hxy)
  obtain ⟨W, hW, hzW, hm⟩ := hlocal z ⟨hxc, hze⟩
  have hWU : IsOpen (W ∩ U) := hW.inter hU
  refine ⟨g '' (W ∩ U), Lib.N78_RingMap.isOpen_image hU hg hi hWU inter_subset_right,
    ⟨z, ⟨hzW, hzU⟩, hzy⟩, ?_⟩
  apply mild_congr ((hm.mono inter_subset_left hWU).image hWU
    (hg.mono inter_subset_right) (hi.mono inter_subset_right))
  apply Subset.antisymm
  · rintro u ⟨⟨v, ⟨hvc, hvW⟩, rfl⟩, hu⟩
    exact ⟨⟨pt v, hvc, hfg v hvW.2⟩, hu⟩
  · rintro u ⟨⟨v, hvc, hvu⟩, ⟨w, hw, hwu⟩⟩
    have hvw : v = pt w := f.injective (hvu.trans (by rw [hfg w hw.2, hwu]))
    subst v
    exact ⟨⟨w, ⟨hvc, hw⟩, hwu⟩, ⟨w, hw, hwu⟩⟩

theorem Regular.affineSphere {c : Set Sph} (hc : Regular (pt ⁻¹' c))
    (hclosed : IsClosed c) (a b : ℂ) (ha : a ≠ 0) :
    Regular (pt ⁻¹' (P38.affineSphere a b ha '' c)) := by
  apply regular_homeomorph_image (U := univ) (g := fun z => a * z + b)
    isOpen_univ (by fun_prop) _ (fun _ _ => rfl) (by simp) hc hclosed
  intro x _ y _ h
  exact mul_left_cancel₀ ha (add_right_cancel h)

theorem Regular.invert {c : Set Sph} (hc : Regular (pt ⁻¹' c))
    (hclosed : IsClosed c) : Regular (pt ⁻¹' (invert '' c)) := by
  apply regular_homeomorph_image (f := Lib.SphereTopology.invertHomeo)
    (U := {0}ᶜ) (g := fun z : ℂ => z⁻¹) isClosed_singleton.isOpen_compl
    (fun z hz => (differentiableAt_inv (by simpa using hz)).differentiableWithinAt)
    (inv_injective.injOn) _ (by simp) hc hclosed
  intro z hz
  exact Lib.SphereTopology.invert_pt_of_ne (by simpa using hz)

/-- Every Möbius change of coordinate preserves the common regular class. -/
theorem Regular.mobius {c : Set Sph} (hc : Regular (pt ⁻¹' c))
    (hclosed : IsClosed c) (M : ST3.Mobius) :
    Regular (pt ⁻¹' (P38.mobiusHomeomorph M '' c)) := by
  rcases P38.mobiusHomeomorph_form M with ⟨a, b, ha, he⟩ | ⟨a, b, d, ha, he⟩
  · rw [he]
    exact hc.affineSphere hclosed a b ha
  · rw [he]
    have h1 := hc.affineSphere hclosed 1 d one_ne_zero
    have hcl1 := (P38.affineSphere 1 d one_ne_zero).isClosedMap c hclosed
    have h2 := h1.invert hcl1
    have hcl2 := Lib.SphereTopology.invertHomeo.isClosedMap _ hcl1
    have h3 := h2.affineSphere hcl2 a b ha
    change Regular (pt ⁻¹' ((fun x => P38.affineSphere a b ha
      (IGBlueprint.invert (P38.affineSphere 1 d one_ne_zero x))) '' c))
    simpa only [image_image] using h3

/-- Return from the chart which sends `z` to infinity. -/
theorem regular_of_toPole {c : Set Sph} (hclosed : IsClosed c) (z : ℂ)
    (hc : Regular (pt ⁻¹' (Lib.SphereTopology.toPole z '' c))) :
    Regular (pt ⁻¹' c) := by
  have hcl1 := (Lib.SphereTopology.toPole z).isClosedMap c hclosed
  have h1 := hc.invert hcl1
  have hcl2 := Lib.SphereTopology.invertHomeo.isClosedMap _ hcl1
  have h2 := h1.affineSphere hcl2 1 z one_ne_zero
  have he : (fun x => P38.affineSphere 1 z one_ne_zero
      (IGBlueprint.invert (Lib.SphereTopology.toPole z x))) = id := by
    funext x
    cases x using OnePoint.rec with
    | infty =>
      change P38.affineSphere 1 z one_ne_zero
        (IGBlueprint.invert (IGBlueprint.invert pole)) = pole
      rw [Lib.SphereTopology.invert_invert]
      rfl
    | coe w =>
      change P38.affineSphere 1 z one_ne_zero
        (IGBlueprint.invert (Lib.SphereTopology.toPole z (pt w))) = pt w
      rw [Lib.SphereTopology.toPole_apply_pt, Lib.SphereTopology.invert_invert]
      change pt (1 * (w - z) + z) = pt w
      congr 1
      ring
  simpa only [image_image, he, image_id] using h2

end CriticalFK.P614
