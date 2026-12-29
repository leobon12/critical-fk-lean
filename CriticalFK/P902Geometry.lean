import CriticalFK.P902Outline
import CriticalFK.P607Charts
import CriticalFK.P613NestedGeometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Closed ring charts, their restored centers, and the two sphere sides. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P902
open S49 P622 ST3 InteractingSLE.WangWu

lemma cring_zero : P615.cring 0 = closedBall (0 : ℂ) 1 := by
  ext z; simp [P615.cring, norm_nonneg]

lemma full_hol {U K : Set ℂ} {p : ℂ} {f : ℂ → ℂ}
    (h : RingChart 0 U K p f) (hc : ContinuousOn f (P615.cring 0)) :
    DifferentiableOn ℂ f (ball 0 1) := by
  rw [cring_zero] at hc
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).1
  exact ⟨P615.ring_zero ▸ h.hol,
    (hc.mono ball_subset_closedBall).continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))⟩

lemma dilation_pole (v : ValidInput) : v.M pole = pole := by
  by_contra hp
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hp
  have he : v.M (pt (z / v.a)) = pt z := by
    rw [v.dilation, mul_div_cancel₀ _ v.state.1]
  have := v.M.injective (he.trans hz)
  exact OnePoint.coe_ne_infty (z / v.a) this

lemma dilation_mobius (v : ValidInput) : ST2.IsMobius v.M := by
  refine ⟨v.a, 0, 0, 1, by simpa using v.state.1, ?_⟩
  intro z
  cases z using OnePoint.rec with
  | infty => simpa [ST2.fractional, pole] using dilation_pole v
  | coe z => simpa [ST2.fractional, pt] using v.dilation z

lemma new_avoids_pole (v : ValidInput) : pole ∉ v.L.trace := by
  intro hp
  exact old_loop_avoids_pole v (v.seen.2 ▸
    (show pole ∈ v.M '' v.L.trace from ⟨pole, hp, dilation_pole v⟩))

lemma side_transport (v : ValidInput) (s : Bool) :
    v.M.symm '' S08.sideDomain v.r.1.2 s = S08.sideDomain v.L s := by
  have ht : v.M.symm '' v.r.1.2.trace = v.L.trace := by
    rw [v.seen.2]; exact v.M.symm_image_image _
  have h := (P495.sideDomains_twoSides v.hole.simple (old_loop_avoids_pole v)).image v.M.symm
  rw [ht] at h
  have hp : pole ∈ v.M.symm '' S08.sideDomain v.r.1.2 true := by
    refine ⟨pole, mem_connectedComponentIn (old_loop_avoids_pole v), ?_⟩
    exact v.M.symm_apply_eq.mpr (dilation_pole v).symm
  have he : S08.sideDomain v.L true = v.M.symm '' S08.sideDomain v.r.1.2 true :=
    h.symm.compA hp
  cases s
  · change _ = (v.L.trace ∪ connectedComponentIn v.L.traceᶜ pole)ᶜ
    rw [show connectedComponentIn v.L.traceᶜ pole =
      v.M.symm '' S08.sideDomain v.r.1.2 true from he]
    ext z
    have hu : z ∈ v.M.symm '' S08.sideDomain v.r.1.2 false ∨
        z ∈ v.M.symm '' S08.sideDomain v.r.1.2 true ↔ z ∉ v.L.trace := by
      change z ∈ (v.M.symm '' S08.sideDomain v.r.1.2 false) ∪
        (v.M.symm '' S08.sideDomain v.r.1.2 true) ↔ z ∈ v.L.traceᶜ
      rw [h.union]
    have hd : z ∈ v.M.symm '' S08.sideDomain v.r.1.2 false →
        z ∉ v.M.symm '' S08.sideDomain v.r.1.2 true :=
      fun ha hb => h.disj.le_bot ⟨ha, hb⟩
    simp only [mem_compl_iff, mem_union]
    tauto
  · exact he.symm

lemma inner_image (v : ValidInput) {b : ℂ → ℂ}
    (hb : RingChart 0 (inside v.r.1.2) (flat v.r.1.2.trace) v.r.2.1 b)
    (hc : ContinuousOn b (P615.cring 0)) (hi : InjOn b (P615.cring 0)) :
    (fun w => v.M.symm (pt (b w))) '' ball 0 1 = S08.sideDomain v.L false := by
  rw [← image_image v.M.symm (fun w => pt (b w)), ← image_image pt b,
    P613.inner_full_image hb hc hi]
  change v.M.symm '' (OnePoint.some '' jordanIn (P39.planeTrace v.r.1.2)) = _
  rw [P39.inside_eq_loopInterior v.hole.simple (old_loop_avoids_pole v)]
  exact side_transport v false

lemma invert_mobius : ST2.IsMobius Lib.SphereTopology.invertHomeo := by
  refine ⟨0, 1, 1, 0, by norm_num, ?_⟩
  intro z
  cases z using OnePoint.rec with
  | infty => simp [Lib.SphereTopology.invertHomeo, ST2.fractional, invert, pole, pt]
  | coe z =>
    by_cases hz : z = 0
    · subst z
      simpa [ST2.fractional, pt, Lib.SphereTopology.invertHomeo] using Lib.SphereTopology.invert_pt_zero
    · simpa [ST2.fractional, pt, hz, Lib.SphereTopology.invertHomeo] using Lib.SphereTopology.invert_pt_of_ne hz

lemma inverted_center (v : ValidInput) {g : ℂ → ℂ}
    (hc : ContinuousOn g (P615.cring 0)) (hi : InjOn g (P615.cring 0))
    (hg : RingChart 0 ((fun z : ℂ => z⁻¹) ⁻¹' outside deletedPlane v.r.1.2)
      ((fun z : ℂ => z⁻¹) ⁻¹' flat v.r.1.2.trace) v.r.2.1⁻¹ g) : g 0 = 0 := by
  have hJ := P39.planeTrace_jordan v.hole.simple (old_loop_avoids_pole v)
  have h0 : (0 : ℂ) ∈ jordanIn (P39.planeTrace v.r.1.2) := by
    rw [← P615.flat_interior v.hole.simple (old_loop_avoids_pole v)]
    exact v.hole.around
  obtain ⟨f, fc, fi, -, f0, -, fs⟩ := Lib.N28_2P5.exterior_disc hJ h0.1 h0.2
  have hf : f '' sphere 0 1 = (fun z : ℂ => z⁻¹) ⁻¹' flat v.r.1.2.trace := by
    change f '' sphere 0 1 = (fun z : ℂ => 0 + z⁻¹) ⁻¹' flat v.r.1.2.trace at fs
    simpa only [zero_add] using fs
  have he : g '' ball 0 1 = f '' ball 0 1 := by
    rw [P615.cell_eq (cring_zero ▸ hc) (cring_zero ▸ hi),
      P615.cell_eq fc fi, ← P615.circle_eq, hg.edge, P615.circle_eq, hf]
  have hm : (0 : ℂ) ∈ g '' ball 0 1 := by
    rw [he]; exact ⟨0, mem_ball_self one_pos, f0⟩
  obtain ⟨w, hw, hw0⟩ := hm
  by_cases hwz : w = 0
  · simpa [hwz] using hw0
  · have hr : w ∈ ring 0 := by rw [P615.ring_zero]; exact ⟨hw, hwz⟩
    have hm := hg.image ▸ mem_image_of_mem g hr
    have hn : (0 : ℂ) ∉ outside deletedPlane v.r.1.2 := by
      rw [P613.exterior_domain v.hole.simple (old_loop_avoids_pole v) v.hole.around]
      exact fun h => h.2 h0.2
    exact (hn (by simpa [hw0] using hm)).elim

lemma outer_image (v : ValidInput) {g : ℂ → ℂ}
    (hc : ContinuousOn g (P615.cring 0)) (hi : InjOn g (P615.cring 0))
    (hg : RingChart 0 ((fun z : ℂ => z⁻¹) ⁻¹' outside deletedPlane v.r.1.2)
      ((fun z : ℂ => z⁻¹) ⁻¹' flat v.r.1.2.trace) v.r.2.1⁻¹ g) :
    (fun w => v.M.symm (invert (pt (g w)))) '' ball 0 1 = S08.sideDomain v.L true := by
  have h0 := inverted_center v hc hi hg
  have houter : insert pole (pt '' outside deletedPlane v.r.1.2) =
      S08.sideDomain v.r.1.2 true := by
    rw [P613.exterior_domain v.hole.simple (old_loop_avoids_pole v) v.hole.around]
    have h := P209.twoSides_plane (P39.planeTrace_jordan v.hole.simple (old_loop_avoids_pole v))
    have ht : pt '' flat v.r.1.2.trace = v.r.1.2.trace :=
      Lib.SphereTopology.image_preimage_pt (old_loop_avoids_pole v)
    change P209.TwoSides (pt '' flat v.r.1.2.trace)
      (pt '' jordanIn (flat v.r.1.2.trace))
      (insert pole (pt '' jordanOut (flat v.r.1.2.trace))) at h
    rw [ht] at h
    exact (h.symm.compA (mem_insert _ _)).symm
  have he : (fun w => invert (pt (g w))) '' ring 0 = pt '' outside deletedPlane v.r.1.2 := by
    rw [← image_image (fun w => invert (pt w)) g, hg.image]
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw0 : w ≠ 0 := by
        intro hz; subst w
        have h := hw
        change (0 : ℂ)⁻¹ ∈ outside deletedPlane v.r.1.2 at h
        have hm := interior_subset h.1
        simp at hm
      change invert (pt w) ∈ pt '' outside deletedPlane v.r.1.2
      rw [Lib.SphereTopology.invert_pt_of_ne hw0]
      exact ⟨w⁻¹, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hw0 : w ≠ 0 := by
        intro hz; subst w
        exact interior_subset hw.1 rfl
      refine ⟨w⁻¹, by simpa using hw, ?_⟩
      change invert (pt w⁻¹) = pt w
      rw [Lib.SphereTopology.invert_pt_of_ne (inv_ne_zero hw0), inv_inv]
  have hd : ball (0 : ℂ) 1 = insert 0 (ring 0) := by
    rw [P615.ring_zero, insert_sdiff_singleton, insert_eq_of_mem (mem_ball_self one_pos)]
  rw [← image_image v.M.symm (fun w => invert (pt (g w))), hd, image_insert_eq, h0, Lib.SphereTopology.invert_pt_zero, he, houter]
  exact side_transport v true

end CriticalFK.P902
