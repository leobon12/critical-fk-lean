import CriticalFK.P205Chart
import CriticalFK.P204Slit

/-! Planar coordinates of a spherical half-plane chart. The chart may
take one interior point to infinity; that point is excluded from its
planar source, without excluding infinity from the spherical domain. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint

namespace CriticalFK.P204

abbrev halfCoord (f : SphereMap) : ℂ → ℂ := localCoord (InverseOn f half)

def finHalf (f : SphereMap) : Set ℂ := {w | w ∈ H ∧ f (pt w) ≠ pole}

theorem halfCoord_spec {f : SphereMap} {V : Region}
    (hf : Extended f half V) {z : ℂ} (hz : pt z ∈ V) :
    halfCoord f z ∈ H ∧ f (pt (halfCoord f z)) = pt z := by
  obtain ⟨x, hx, hx'⟩ := hf.1.2.2.1.surjOn hz
  have h1 := Classical.epsilon_spec (p := fun x => x ∈ half ∧ f x = pt z)
    ⟨x, hx, hx'⟩
  obtain ⟨⟨w, hw, hw'⟩, h2⟩ := h1
  have h3 : InverseOn f half (pt z) = pt w := hw'.symm
  have h4 : halfCoord f z = w := by
    show value (InverseOn f half (pt z)) = w
    rw [h3]; rfl
  rw [h4]
  exact ⟨hw, by rw [← h2, hw']⟩

theorem halfCoord_eq {f : SphereMap} {V : Region}
    (hf : Extended f half V) {z w : ℂ} (hw : w ∈ H)
    (h : f (pt w) = pt z) : halfCoord f z = w := by
  have hz : pt z ∈ V := h ▸ hf.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
  have h1 := halfCoord_spec hf hz
  exact OnePoint.coe_injective (hf.1.2.2.1.injOn ⟨_, h1.1, rfl⟩
    ⟨w, hw, rfl⟩ (h1.2.trans h.symm))

theorem finHalf_open {f : SphereMap} {V : Region}
    (hf : Extended f half V) : IsOpen (finHalf f) := by
  have hc : ContinuousOn (fun z => f (pt z)) H :=
    hf.2.comp OnePoint.continuous_coe.continuousOn
      fun z hz => subset_closure ⟨z, hz, rfl⟩
  exact hc.isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_im)
    (isClosed_singleton (x := pole)).isOpen_compl

theorem halfCoord_local {f : SphereMap} {V : Region}
    (hf : Extended f half V) {w : ℂ} (hw : w ∈ finHalf f) :
    halfCoord f (localCoord f w) = w :=
  halfCoord_eq hf hw.1 (P205.pt_local hw.2).symm

theorem local_halfCoord {f : SphereMap} {V : Region}
    (hf : Extended f half V) {z : ℂ} (hz : pt z ∈ V) :
    localCoord f (halfCoord f z) = z := by
  show value (f (pt (halfCoord f z))) = z
  rw [(halfCoord_spec hf hz).2]; rfl

theorem halfCoord_mem {f : SphereMap} {V : Region}
    (hf : Extended f half V) {z : ℂ} (hz : pt z ∈ V) :
    halfCoord f z ∈ finHalf f :=
  ⟨(halfCoord_spec hf hz).1, by
    rw [(halfCoord_spec hf hz).2]; exact OnePoint.coe_ne_infty _⟩

theorem local_finHalf_mem {f : SphereMap} {V : Region}
    (hf : Extended f half V) {w : ℂ} (hw : w ∈ finHalf f) :
    pt (localCoord f w) ∈ V := by
  rw [P205.pt_local hw.2]
  exact hf.1.2.2.1.mapsTo ⟨w, hw.1, rfl⟩

theorem local_finHalf_image {f : SphereMap} {V : Region}
    (hf : Extended f half V) : localCoord f '' finHalf f = pt ⁻¹' V := by
  refine Subset.antisymm ?_ fun z hz =>
    ⟨halfCoord f z, halfCoord_mem hf hz, local_halfCoord hf hz⟩
  rintro _ ⟨w, hw, rfl⟩
  exact local_finHalf_mem hf hw

theorem local_finHalf_diff {f : SphereMap} {V : Region}
    (hf : Extended f half V) : DifferentiableOn ℂ (localCoord f) (finHalf f) :=
  fun w hw => (hf.1.2.2.2.2 w ⟨w, hw.1, rfl⟩ hw.2).differentiableWithinAt

theorem local_finHalf_inj {f : SphereMap} {V : Region}
    (hf : Extended f half V) : InjOn (localCoord f) (finHalf f) := by
  intro w hw w' hw' h
  rw [← halfCoord_local hf hw, ← halfCoord_local hf hw', h]

theorem halfCoord_diff {f : SphereMap} {V : Region}
    (hf : Extended f half V) : DifferentiableOn ℂ (halfCoord f) (pt ⁻¹' V) := by
  rw [← local_finHalf_image hf]
  exact SmallGammaGeodesics.CC.differentiableOn_leftInv (finHalf_open hf)
    (local_finHalf_diff hf) (local_finHalf_inj hf)
    fun w hw => halfCoord_local hf hw

theorem halfCoord_inj {f : SphereMap} {V : Region}
    (hf : Extended f half V) : InjOn (halfCoord f) (pt ⁻¹' V) := by
  intro z hz z' hz' h
  rw [← local_halfCoord hf hz, ← local_halfCoord hf hz', h]

theorem halfCoord_image {f : SphereMap} {V : Region}
    (hf : Extended f half V) : halfCoord f '' (pt ⁻¹' V) = finHalf f := by
  refine Subset.antisymm ?_ fun w hw =>
    ⟨localCoord f w, local_finHalf_mem hf hw, halfCoord_local hf hw⟩
  rintro _ ⟨z, hz, rfl⟩
  exact halfCoord_mem hf hz

end CriticalFK.P204
