import CriticalFK.P37RegularSurjective
import CriticalFK.P37Excision

noncomputable section
open Set Topology
namespace CriticalFK.P37

theorem regular_fibers (f : Sphere → Sphere) (hf : Continuous f)
    (R : Set Sphere) (hR : Dense R)
    (hreg : ∀ x ∈ R, SingletonRegularAt f x) :
    Function.Surjective f ∧ ∀ y, IsConnected (f ⁻¹' {y}) := by
  letI : Nonempty Sphere := (NormedSpace.sphere_nonempty.mpr (show (0 : ℝ) ≤ 1 by norm_num)).coe_sort
  obtain ⟨x₀, hx₀⟩ := hR.nonempty
  have hsurj := Regular.surjective_of_one f hf x₀ (hreg x₀ hx₀)
  refine ⟨hsurj, fun y => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, hx⟩
  · by_contra hdisc
    obtain ⟨U, hU, ⟨a, haF, haU⟩, ⟨b, hbF, hbU⟩, hdisj⟩ :=
      Separation.disconnected_neighborhood (isClosed_singleton.preimage hf).isCompact hdisc
    have hB : IsClosed (f '' frontier U) :=
      (isClosed_frontier.isCompact.image hf).isClosed
    have hyB : y ∉ f '' frontier U := by
      rintro ⟨z, hz, hzy⟩
      exact Set.disjoint_left.mp hdisj hzy hz
    obtain ⟨O, hOB, hO, hyO, hOc⟩ :=
      Separation.sphere_connected_neighborhood y _ hB.isOpen_compl hyB
    have haO : a ∈ f ⁻¹' O := by change f a ∈ O; rwa [show f a = y from haF]
    have hbO : b ∈ f ⁻¹' O := by change f b ∈ O; rwa [show f b = y from hbF]
    obtain ⟨x, ⟨hxU, hxO⟩, hxR⟩ := hR.inter_open_nonempty
      (U ∩ f ⁻¹' O) (hU.inter (hO.preimage hf)) ⟨a, haU, haO⟩
    obtain ⟨x', ⟨hx'U, hx'O⟩, hx'R⟩ := hR.inter_open_nonempty
      ((closure U)ᶜ ∩ f ⁻¹' O)
      (isClosed_closure.isOpen_compl.inter (hO.preimage hf)) ⟨b, hbU, hbO⟩
    exact Regular.no_split f hf U hU x x' (hreg x hxR) (hreg x' hx'R).1
      hxU hx'U O hO hOc hxO hx'O (Set.disjoint_left.mpr fun _ ho hb => hOB ho hb)

end CriticalFK.P37
