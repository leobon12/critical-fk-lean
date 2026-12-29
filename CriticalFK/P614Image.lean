import CriticalFK.P614Arc
import CriticalFK.P25Push

/-! Conformal transport allowing countably many joining points on the
boundary of the chart. The spherical formulation also permits infinity. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint

namespace CriticalFK.P614

theorem regular_sphere_image {f : SphereMap} (hf : P25.Gd f)
    {c : Set Sph} (hc : Regular (pt ⁻¹' c)) (hclosed : IsClosed c)
    (hsub : c ⊆ closure half) (hout : (c \ half).Countable) :
    Regular (pt ⁻¹' (f '' c)) := by
  obtain ⟨_, e, he, hlocal⟩ := hc
  let E : Set Sph := (c \ half) ∪ (pt '' e)
  have hE : E.Countable := hout.union (he.image pt)
  refine ⟨(hclosed.isCompact.image_of_continuousOn (hf.cont.mono hsub)).isClosed.preimage
    OnePoint.continuous_coe, pt ⁻¹' (f '' E),
    (hE.image f).preimage OnePoint.coe_injective, ?_⟩
  rintro y ⟨⟨x, hxc, hxy⟩, hyE⟩
  have hxH : x ∈ half := by
    by_contra h
    exact hyE ⟨x, Or.inl ⟨hxc, h⟩, hxy⟩
  obtain ⟨z, hzH, rfl⟩ := hxH
  have hze : z ∉ e := by
    intro h
    exact hyE ⟨pt z, Or.inr ⟨z, h, rfl⟩, hxy⟩
  have hzy : localCoord f z = y :=
    OnePoint.coe_injective ((hf.coe hzH).2.symm.trans hxy)
  obtain ⟨W, hW, hzW, hm⟩ := hlocal z ⟨hxc, hze⟩
  have hWH : IsOpen (W ∩ H) := hW.inter QuantumZipper.isOpen_H
  refine ⟨localCoord f '' (W ∩ H), hf.open_image hWH inter_subset_right,
    ⟨z, ⟨hzW, hzH⟩, hzy⟩, ?_⟩
  apply mild_congr ((hm.mono inter_subset_left hWH).image hWH
    (hf.diff.mono inter_subset_right) (hf.injOn.mono inter_subset_right))
  apply Subset.antisymm
  · rintro u ⟨⟨v, ⟨hvc, hvW⟩, rfl⟩, hu⟩
    exact ⟨⟨pt v, hvc, (hf.coe hvW.2).2⟩, hu⟩
  · rintro u ⟨⟨v, hvc, hvu⟩, ⟨w, hw, hwu⟩⟩
    have hvw : v = pt w := hf.inj (hsub hvc) (subset_closure ⟨w, hw.2, rfl⟩)
      (hvu.trans (by rw [(hf.coe hw.2).2, hwu]))
    subst v
    exact ⟨⟨w, ⟨hvc, hw⟩, hwu⟩, ⟨w, hw, hwu⟩⟩

/-- A closed subarc may meet the chart boundary at its two endpoints. -/
theorem regular_arc_image {f : SphereMap} (hf : P25.Gd f)
    {c : Curve} (hc : c.Simple) (hch : halfChord c) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hm : P302.Mild H c.finiteTrace)
    (hin : ∀ t ∈ Ioo a b, c.run t ∈ half) :
    Regular (pt ⁻¹' (f '' (c.run '' Icc a b))) := by
  have hreg : Regular (arc c a b) := by
    apply regular_arc hc ha hb QuantumZipper.isOpen_H hm
    rintro t ht x hx
    obtain ⟨z, hz, he⟩ := hin t ht
    exact OnePoint.coe_injective (he.trans hx) ▸ hz
  apply regular_sphere_image hf hreg
    (isCompact_Icc.image (Lib.N17_2Window.continuous_run c)).isClosed
    (image_subset_iff.2 fun t ht => hch.2.2
      ⟨t, ⟨ha.trans ht.1, ht.2.trans hb⟩, rfl⟩)
  apply ((Set.toFinite {c.run a, c.run b}).countable).mono
  rintro x ⟨⟨t, ht, rfl⟩, hnot⟩
  by_cases hta : t = a
  · simp [hta]
  by_cases htb : t = b
  · simp [htb]
  exact (hnot (hin t ⟨lt_of_le_of_ne ht.1 (fun h => hta h.symm),
    lt_of_le_of_ne ht.2 htb⟩)).elim

end CriticalFK.P614
