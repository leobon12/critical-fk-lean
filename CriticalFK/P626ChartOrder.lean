import CriticalFK.P626ChartWinding
import CriticalFK.P613Orientation

/-! The source circles of the inside and outside charts have opposite order. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical Real

namespace CriticalFK.P626
open S49 ST3 S04 InteractingSLE.WangWu InteractingSLE.Orientation

theorem chart_collar {r : ℝ} {U V K : Set ℂ} {p : ℂ} {a c : ℂ → ℂ}
    (ha : RingChart r U K p a) (hc : RingChart 0 V K p c)
    (hUV : U ⊆ V)
    (hci : ContinuousOn (Function.invFunOn c (ring 0 ∪ boundaryCircle))
      (c '' (ring 0 ∪ boundaryCircle))) :
    P613.Collar r (Function.invFunOn c (ring 0 ∪ boundaryCircle) ∘ a) ∧
    EqOn (Function.invFunOn c (ring 0 ∪ boundaryCircle) ∘ a)
      (Function.invFunOn c boundaryCircle ∘ a) boundaryCircle := by
  let f := Function.invFunOn c (ring 0 ∪ boundaryCircle) ∘ a
  have hm (z : ℂ) (hz : z ∈ ring r) : a z ∈ c '' ring 0 := by
    rw [hc.image]
    exact hUV (ha.image ▸ mem_image_of_mem a hz)
  have he (z : ℂ) (hz : z ∈ boundaryCircle) : a z ∈ c '' boundaryCircle := by
    rw [hc.edge, ← ha.edge]
    exact mem_image_of_mem a hz
  have hf (z : ℂ) (hz : z ∈ ring r) : f z ∈ ring 0 ∧ c (f z) = a z := by
    obtain ⟨w, hw, hew⟩ := hm z hz
    have hfw : f z = w := by
      dsimp only [f, Function.comp_apply]
      rw [← hew, hc.inj.leftInvOn_invFunOn (Or.inl hw)]
    exact ⟨hfw ▸ hw, by rw [hfw, hew]⟩
  have hfe (z : ℂ) (hz : z ∈ boundaryCircle) :
      f z ∈ boundaryCircle ∧ c (f z) = a z ∧
        f z = Function.invFunOn c boundaryCircle (a z) := by
    obtain ⟨w, hw, hew⟩ := he z hz
    have hfw : f z = w := by
      dsimp only [f, Function.comp_apply]
      rw [← hew, hc.inj.leftInvOn_invFunOn (Or.inr hw)]
    refine ⟨hfw ▸ hw, by rw [hfw, hew], ?_⟩
    rw [hfw, ← hew, (hc.inj.mono subset_union_right).leftInvOn_invFunOn hw]
  have hme : MapsTo a (ring r ∪ boundaryCircle) (c '' (ring 0 ∪ boundaryCircle)) := by
    rintro z (hz | hz)
    · exact image_mono subset_union_left (hm z hz)
    · exact image_mono subset_union_right (he z hz)
  have hcf (z : ℂ) (hz : z ∈ ring r ∪ boundaryCircle) : c (f z) = a z :=
    hz.elim (fun h => (hf z h).2) (fun h => (hfe z h).2.1)
  refine ⟨⟨ha.radius, ?_, hci.comp ha.cont hme, ?_,
    fun z hz => (hf z hz).1, fun z hz => (hfe z hz).1, ?_⟩,
    fun z hz => (hfe z hz).2.2⟩
  · exact (P613.inverse_hol (P615.isOpen_ring 0) subset_union_left hc.hol hc.inj).comp
      ha.hol hm
  · intro z hz w hw hzw
    apply ha.inj hz hw
    rw [← hcf z hz, ← hcf w hw]
    exact congrArg c hzw
  · dsimp only [Function.comp_apply]
    rw [ha.root, ← hc.root, hc.inj.leftInvOn_invFunOn (Or.inr norm_one)]

theorem disk_outer_winding {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    {p : ℂ} {r : ℝ} {a : ℂ → ℂ}
    (ha : RingChart r (outside pWin L) (flat L.trace) p a) :
    windNum (a ∘ circleFrom 1) 0 = -1 := by
  have hp := P613.disk_trace_pole hsub
  have hpL : p ∈ flat L.trace := ha.root ▸ (ha.edge ▸ mem_image_of_mem a norm_one)
  have hz : (0 : ℂ) ∈ jordanIn (flat L.trace) := by
    change (0 : ℂ) ∈ jordanIn (P39.planeTrace L)
    rw [← P615.flat_interior hs hp]; exact h0
  have hU : (0 : ℂ) ∉ outside deletedPlane L := by
    rw [P613.exterior_domain hs hp h0]
    exact fun h => h.2 hz.2
  obtain ⟨g, hg, -, -, -⟩ := exterior_reference hs hp h0 hpL
  have hc : RingChart 0 (outside deletedPlane L) (flat L.trace) p (fun z => (g z)⁻¹) := by
    simpa only [preimage_preimage, Function.comp_def, inv_inv, preimage_id', id_eq] using
      P613.ringChart_inv hg (by simpa using hU) (by simpa using hz.1)
  let c : ℂ → ℂ := fun z => (g z)⁻¹
  have hUV : outside pWin L ⊆ outside deletedPlane L := by
    intro z h
    refine ⟨?_, h.2⟩
    change z ∈ interior ({0}ᶜ : Set ℂ)
    rw [isOpen_compl_singleton.interior_eq]
    have hnorm : 0 < ‖z‖ ∧ ‖z‖ < 1 := by
      have hmem := h.1
      change z ∈ points (ringWin 0) at hmem
      rw [P615.points_ringWin] at hmem
      exact hmem
    exact norm_ne_zero_iff.1 hnorm.1.ne'
  obtain ⟨H, he⟩ := chart_collar ha hc hUV (P613.inverse_edge_sphere hs hp h0 hc).2
  have hn (z : ℂ) (hz' : z ∈ boundaryCircle) : c z ≠ 0 := by
    intro h
    exact hz.1 (h ▸ (hc.edge ▸ mem_image_of_mem c hz'))
  calc
    _ = windNum (c ∘ circleFrom 1) 0 := by
      apply boundary_same_winding (hc.cont.mono subset_union_right)
        (ha.cont.mono subset_union_right) (hc.inj.mono subset_union_right)
        (ha.inj.mono subset_union_right) (hc.edge.trans ha.edge.symm)
        (ha.root.trans hc.root.symm) hn
      intro z hz' w hw
      have hh := P613.collar_turn_order H hz' hw
      simpa only [he hz', he hw, Function.comp_apply] using hh
    _ = -1 := exterior_chart_winding hs hp h0 hc

theorem disk_chart_reverse_order {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    {p : ℂ} {r : ℝ} {a b : ℂ → ℂ}
    (ha : RingChart r (outside pWin L) (flat L.trace) p a)
    (hb : RingChart 0 (inside L) (flat L.trace) p b) :
    ∀ z ∈ boundaryCircle, z ≠ 1 → ∀ w ∈ boundaryCircle, w ≠ 1 →
      (turn 1 (Function.invFunOn a boundaryCircle (b z)) <
        turn 1 (Function.invFunOn a boundaryCircle (b w)) ↔ turn 1 w < turn 1 z) := by
  have hp := P613.disk_trace_pole hsub
  apply boundary_reverse_of_winding (ha.cont.mono subset_union_right)
    (hb.cont.mono subset_union_right) (ha.inj.mono subset_union_right)
    (hb.inj.mono subset_union_right) (ha.edge.trans hb.edge.symm)
    (hb.root.trans ha.root.symm) (w := 0)
  · intro z hz he
    have hJ0 : (0 : ℂ) ∈ jordanIn (flat L.trace) := by
      change (0 : ℂ) ∈ jordanIn (P39.planeTrace L)
      rw [← P615.flat_interior hs hp]; exact h0
    exact hJ0.1 (he ▸ (ha.edge ▸ mem_image_of_mem a hz))
  · rw [inner_chart_winding hs hp h0 hb, disk_outer_winding hs hsub h0 ha]
    norm_num

end CriticalFK.P626

#print axioms CriticalFK.P626.disk_chart_reverse_order
