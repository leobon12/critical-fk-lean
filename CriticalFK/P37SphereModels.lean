import CriticalFK.P37RegularHomeomorphism

noncomputable section
open Set Topology
namespace CriticalFK.P37
namespace SphereModel

def onePoint : OnePoint ℂ ≃ₜ Sphere := by
  have hne : Nonempty Sphere :=
    (NormedSpace.sphere_nonempty.mpr (show (0 : ℝ) ≤ 1 by norm_num)).coe_sort
  let p : Sphere := Classical.choice hne
  let ψ := (MoT.Pf.S01_M2.exists_chart p).choose
  have hψ := (MoT.Pf.S01_M2.exists_chart p).choose_spec
  exact OnePoint.equivOfIsEmbeddingOfRangeEq p ψ hψ.1.isEmbedding hψ.2

theorem regular_transfer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Sphere ≃ₜ X) (d : Sphere ≃ₜ Y) (f : X → Y) (x : Sphere)
    (hx : SingletonRegularAt f (e x)) :
    SingletonRegularAt (d.symm ∘ f ∘ e) x := by
  refine ⟨?_, ?_⟩
  · ext z
    simp only [mem_preimage, mem_singleton_iff, Function.comp_apply,
      d.symm.injective.eq_iff]
    constructor
    · intro hz
      have hz' : e z ∈ f ⁻¹' {f (e x)} := hz
      rw [hx.1] at hz'
      exact e.injective hz'
    · rintro rfl; rfl
  · obtain ⟨U, V, hU, hV, hxU, k, hk⟩ := hx.2
    let eU : (e ⁻¹' U) ≃ₜ U := e.sets rfl
    let dV : (d ⁻¹' V) ≃ₜ V := d.sets rfl
    refine ⟨e ⁻¹' U, d ⁻¹' V, hU.preimage e.continuous,
      hV.preimage d.continuous, hxU, (eU.trans k).trans dV.symm, ?_⟩
    intro u
    change d.symm ((k (eU u)).val) = d.symm (f (e u.val))
    rw [hk]
    rfl

theorem homeomorphism_transfer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Sphere ≃ₜ X) (d : Sphere ≃ₜ Y) (f : X → Y) (hf : Continuous f)
    (R : Set X) (hR : Dense R) (hreg : ∀ x ∈ R, SingletonRegularAt f x)
    (C : ℕ → Set X) (hC : ∀ n, IsClosed (C n))
    (hcover : Rᶜ ⊆ ⋃ n, C n)
    (hzero : ∀ y n, IsTotallyDisconnected (C n ∩ f ⁻¹' {y})) :
    ∃ k : X ≃ₜ Y, ⇑k = f := by
  let g : Sphere → Sphere := d.symm ∘ f ∘ e
  have hg : Continuous g := d.symm.continuous.comp (hf.comp e.continuous)
  have hR' : Dense (e ⁻¹' R) := by
    rw [dense_iff_closure_eq, ← e.preimage_closure, hR.closure_eq]
    rfl
  have hreg' : ∀ x ∈ e ⁻¹' R, SingletonRegularAt g x :=
    fun x hx => regular_transfer e d f x (hreg _ hx)
  have hcov : (e ⁻¹' R)ᶜ ⊆ ⋃ n, e ⁻¹' C n := by
    intro x hx
    simpa using hcover hx
  have hz (y : Sphere) (n : ℕ) :
      IsTotallyDisconnected ((e ⁻¹' C n) ∩ g ⁻¹' {y}) := by
    have he : (e ⁻¹' C n) ∩ g ⁻¹' {y} = e ⁻¹' (C n ∩ f ⁻¹' {d y}) := by
      ext x
      simp [g, d.symm_apply_eq]
    rw [he]
    apply e.isEmbedding.isTotallyDisconnected_image.mp
    simpa only [e.image_preimage] using hzero (d y) n
  obtain ⟨k, hk⟩ := homeomorphism_of_regular_fibers g hg _ hR' hreg'
    (fun n => e ⁻¹' C n) (fun n => (hC n).preimage e.continuous) hcov hz
  refine ⟨(e.symm.trans k).trans d, ?_⟩
  funext x
  change d (k (e.symm x)) = f x
  rw [show k (e.symm x) = g (e.symm x) from congrFun hk _]
  simp [g]

end SphereModel

theorem homeomorphism_of_regular_fibers_onePoint
    (f : OnePoint ℂ → OnePoint ℂ) (hf : Continuous f)
    (R : Set (OnePoint ℂ)) (hR : Dense R)
    (hreg : ∀ x ∈ R, SingletonRegularAt f x)
    (C : ℕ → Set (OnePoint ℂ)) (hC : ∀ n, IsClosed (C n))
    (hcover : Rᶜ ⊆ ⋃ n, C n)
    (hzero : ∀ y n, IsTotallyDisconnected (C n ∩ f ⁻¹' {y})) :
    ∃ e : OnePoint ℂ ≃ₜ OnePoint ℂ, ⇑e = f :=
  SphereModel.homeomorphism_transfer SphereModel.onePoint.symm SphereModel.onePoint.symm
    f hf R hR hreg C hC hcover hzero

end CriticalFK.P37
