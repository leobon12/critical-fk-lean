import CriticalFK.P208ArcChart
import CriticalFK.P206Geometry

noncomputable section
open Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- A component in a window that misses part of the loop is a directed
proper arc. The compact angular chart avoids a cut at the component. -/
theorem properArc_at {W : Wall} (hW : W.Valid) (B : Window)
    (hB : IsOpen (onSphere B)) {z : Sph}
    (hz : z ∈ W.loop.trace ∩ onSphere B)
    (hmiss : ¬ W.loop.trace ⊆ closure (onSphere B)) :
    ∃ a : Curve, ProperArc B W a ∧ z ∈ a.openTrace := by
  obtain ⟨l, r, hlr, hturn, hcover, hlB, hrB⟩ :=
    compact_wall_chart hW ⟨z, hz⟩ hmiss
  let F := wallParam W
  let O : Set ℝ := Ioo l r ∩ F ⁻¹' onSphere B
  have hF : Continuous F := wallParam_cont hW
  have hi : InjOn F (Icc l r) := wallParam_inj hW hturn
  have hO : IsOpen O := isOpen_Ioo.inter (hB.preimage hF)
  obtain ⟨θ, hθ, hθz⟩ := hcover ⟨hz.1, subset_closure hz.2⟩
  change F θ = z at hθz
  have hθO : θ ∈ O := ⟨hθ, by change F θ ∈ onSphere B; rw [hθz]; exact hz.2⟩
  have hOK : O ⊆ Icc l r := fun _ h => ⟨h.1.1.le, h.1.2.le⟩
  have him : F '' O = W.loop.trace ∩ onSphere B := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩; exact ⟨wallParam_mem hW t, ht.2⟩
    · intro w hw
      obtain ⟨t, ht, rfl⟩ := hcover ⟨hw.1, subset_closure hw.2⟩
      exact ⟨t, ⟨ht, hw.2⟩, rfl⟩
  have hCK : connectedComponentIn O θ ⊆ Icc l r :=
    (connectedComponentIn_subset O θ).trans hOK
  obtain ⟨a, b, haθ, hθb, hC, haO, hbO⟩ := bounded_open_component hO hθO
    ⟨l, fun _ h => (hCK h).1⟩ ⟨r, fun _ h => (hCK h).2⟩
  have hab : a < b := haθ.trans hθb
  have hclC : closure (connectedComponentIn O θ) = Icc a b := by
    rw [hC, closure_Ioo hab.ne]
  have hclK : Icc a b ⊆ Icc l r := by
    rw [← hclC]; exact closure_minimal hCK isClosed_Icc
  have hclB : F '' Icc a b ⊆ closure (onSphere B) := by
    rw [← hclC]
    exact (image_closure_subset_closure_image hF).trans
      (closure_mono (by
        rintro _ ⟨t, ht, rfl⟩
        exact (connectedComponentIn_subset O θ ht).2))
  have haK := hclK (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
  have hbK := hclK (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
  have haB : F a ∈ closure (onSphere B) := hclB ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
  have hbB : F b ∈ closure (onSphere B) := hclB ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
  have hla : l < a := lt_of_le_of_ne haK.1 (by
    intro he; exact hlB (he ▸ haB))
  have hbr : b < r := lt_of_le_of_ne hbK.2 (by
    intro he; exact hrB (he ▸ hbB))
  have haBd : F a ∈ frontier (onSphere B) := by
    rw [hB.frontier_eq]
    exact ⟨haB, fun h => (hO.frontier_eq ▸ haO).2 ⟨⟨hla, hab.trans hbr⟩, h⟩⟩
  have hbBd : F b ∈ frontier (onSphere B) := by
    rw [hB.frontier_eq]
    exact ⟨hbB, fun h => (hO.frontier_eq ▸ hbO).2 ⟨⟨hla.trans hab, hbr⟩, h⟩⟩
  have ht : 0 < b - a := sub_pos.mpr hab
  have ht' : b - a < 2 * Real.pi := by linarith
  let c := circleArc (sideChart W .left) a (b - a)
  have hd : S10.DirectedOn W c := ⟨a, b - a, ht, ht', rfl⟩
  have hc : c.openTrace = F '' Ioo a b := by
    rw [circleArc_open (P205.sideChart_spec hW .left).1.2
      (P205.sideChart_spec hW .left).2 a ht ht', add_sub_cancel,
      image_image]
    rfl
  have hends := circleArc_ends (P205.sideChart_spec hW .left).1.2 a (b - a)
  have hccomp : c.openTrace = connectedComponentIn (W.loop.trace ∩ onSphere B) z := by
    rw [hc, ← hC, compact_image_component isCompact_Icc hF.continuousOn hi hOK hθO,
      him, hθz]
  refine ⟨c, ⟨(directedOn_simple hW hd).1, (directedOn_simple hW hd).2,
    hd, ⟨z, hz, hccomp⟩, ?_, ?_⟩, ?_⟩
  · rw [hends.1]; exact haBd
  · rw [hends.2, add_sub_cancel]; exact hbBd
  · rw [hccomp]; exact mem_connectedComponentIn hz

theorem properArc_in_closure {B : Window} {W : Wall} {a : Curve}
    (ha : ProperArc B W a) : a.trace ⊆ closure (onSphere B) := by
  obtain ⟨z, -, he⟩ := ha.2.2.2.1
  have hopen : a.openTrace ⊆ onSphere B := by
    rw [he]; exact (connectedComponentIn_subset _ _).trans inter_subset_right
  exact (P206.trace_subset_closure_openTrace a).trans (closure_mono hopen)

end CriticalFK.P208
