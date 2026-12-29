import CriticalFK.P37RegularFibers
import CriticalFK.P37FiberDimension

noncomputable section
open Set Topology
namespace CriticalFK.P37

theorem homeomorphism_of_regular_fibers
    (f : Sphere → Sphere) (hf : Continuous f)
    (R : Set Sphere) (hR : Dense R)
    (hreg : ∀ x ∈ R, SingletonRegularAt f x)
    (C : ℕ → Set Sphere) (hC : ∀ n, IsClosed (C n))
    (hcover : Rᶜ ⊆ ⋃ n, C n)
    (hzero : ∀ y n, IsTotallyDisconnected (C n ∩ f ⁻¹' {y})) :
    ∃ e : Sphere ≃ₜ Sphere, ⇑e = f := by
  classical
  obtain ⟨hsurj, hconn⟩ := regular_fibers f hf R hR hreg
  have hpoint (y : Sphere) : ∃ z, f ⁻¹' {y} = {z} := by
    by_cases hr : ∃ z ∈ R, f z = y
    · obtain ⟨z, hz, hzy⟩ := hr
      exact ⟨z, hzy ▸ (hreg z hz).1⟩
    · apply singleton_of_countable_compact_cover (hconn y)
        (fun n => C n ∩ f ⁻¹' {y})
        (fun n => ⟨((hC n).inter (isClosed_singleton.preimage hf)).isCompact, hzero y n⟩)
      intro x hx
      have hxR : x ∉ R := fun hxR => hr ⟨x, hxR, hx⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover hxR)
      exact mem_iUnion.mpr ⟨n, hn, hx⟩
  have hinj : Function.Injective f := by
    intro x x' h
    obtain ⟨z, hz⟩ := hpoint (f x)
    have hx : x ∈ f ⁻¹' {f x} := rfl
    have hx' : x' ∈ f ⁻¹' {f x} := h.symm
    rw [hz] at hx hx'
    exact hx.trans hx'.symm
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf, rfl⟩

end CriticalFK.P37
