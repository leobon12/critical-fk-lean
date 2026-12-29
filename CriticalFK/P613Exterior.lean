import CriticalFK.P613Transport
import IGBlueprint.Lib.N28_2P5Side

/-! P613: the inverse of the exterior chart is continuous at the loop. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49 ST3 InteractingSLE.WangWu

theorem exterior_domain {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) :
    outside deletedPlane L = jordanOut (flat L.trace) := by
  have hz : (0 : ℂ) ∈ jordanIn (flat L.trace) := by
    change (0 : ℂ) ∈ jordanIn (P39.planeTrace L)
    rw [← P615.flat_interior hs hp]; exact h0
  rw [outside, P615.flat_outer hs hp]
  apply inter_eq_right.mpr
  intro z h
  show z ∈ interior (({0} : Set ℂ)ᶜ)
  rw [isOpen_compl_singleton.interior_eq]
  intro he
  exact h.2 (he ▸ hz.2)

theorem inverted_exterior_chart {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) {p : ℂ} (hpL : p ∈ flat L.trace) :
    ∃ g, RingChart 0 ((fun z : ℂ => z⁻¹) ⁻¹' outside deletedPlane L)
      ((fun z : ℂ => z⁻¹) ⁻¹' flat L.trace) p⁻¹ g ∧
      ContinuousOn g (P615.cring 0) ∧ InjOn g (P615.cring 0) := by
  have hJ := P39.planeTrace_jordan hs hp
  have hz : (0 : ℂ) ∈ jordanIn (flat L.trace) := by
    change (0 : ℂ) ∈ jordanIn (P39.planeTrace L)
    rw [← P615.flat_interior hs hp]; exact h0
  have hcc := InteractingSLE.Foundations.ThetaCurve.connectedComponentIn_eq_jordanIn hJ hz
  change connectedComponentIn (flat L.trace)ᶜ 0 = jordanIn (flat L.trace) at hcc
  obtain ⟨g, gc, gi, gd, gz, gb, gs⟩ := Lib.N28_2P5.exterior_disc hJ hz.1 hz.2
  have hside : (flat L.trace)ᶜ \ connectedComponentIn (flat L.trace)ᶜ 0 =
      jordanOut (flat L.trace) := by
    rw [hcc, compl_eq_jordanIn_union_jordanOut]
    ext z
    constructor
    · rintro ⟨h | h, hn⟩
      · exact (hn h).elim
      · exact h
    · exact fun h => ⟨Or.inr h, fun hi => h.2 hi.2⟩
  have hinv : InteractingSLE.Foundations.Schoenflies.invAt 0 =
      fun z : ℂ => z⁻¹ := by
    funext z; exact zero_add _
  change g '' (ball 0 1 \ {0}) =
    InteractingSLE.Foundations.Schoenflies.invAt 0 ⁻¹'
      ((flat L.trace)ᶜ \ connectedComponentIn (flat L.trace)ᶜ 0) at gb
  rw [hside, hinv, ← exterior_domain hs hp h0, ← P615.ring_zero] at gb
  change g '' sphere 0 1 = InteractingSLE.Foundations.Schoenflies.invAt 0 ⁻¹' flat L.trace at gs
  rw [hinv, ← P615.circle_eq] at gs
  have he : ring 0 ∪ S04.boundaryCircle ⊆ closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    exact (P615.edge_sub one_pos hz).2
  obtain ⟨c, hc, ha⟩ := P615.turn_chart (r := 0) (p := p⁻¹) (by norm_num)
    (gd.mono (by rw [P615.ring_zero]; exact diff_subset)) (gc.mono he) (gi.mono he)
    gb gs (by simpa only [mem_preimage, inv_inv] using hpL)
  have hm : MapsTo (fun z : ℂ => c * z) (P615.cring 0) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff, norm_mul, hc, one_mul]
    exact hz.2
  refine ⟨_, ha, gc.comp (by fun_prop) hm, ?_⟩
  intro z hz w hw hh
  exact mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [hc]; norm_num))
    (gi (hm hz) (hm hw) hh)

theorem ringChart_inv {r : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart r U K p a) (hU : (0 : ℂ) ∉ U) (hK : (0 : ℂ) ∉ K) :
    RingChart r ((fun z : ℂ => z⁻¹) ⁻¹' U) ((fun z : ℂ => z⁻¹) ⁻¹' K)
      p⁻¹ (fun z => (a z)⁻¹) := by
  have hn : ∀ z ∈ ring r ∪ S04.boundaryCircle, a z ≠ 0 := by
    rintro z (hz | hz) he
    · exact hU (he ▸ (ha.image ▸ mem_image_of_mem a hz))
    · exact hK (he ▸ (ha.edge ▸ mem_image_of_mem a hz))
  refine ⟨ha.radius, ha.hol.inv (fun z hz => hn z (Or.inl hz)),
    ha.cont.inv₀ hn, ?_, ?_, ?_, congrArg (fun z : ℂ => z⁻¹) ha.root⟩
  · exact fun z hz w hw he => ha.inj hz hw (inv_injective he)
  · change ((fun z : ℂ => z⁻¹) ∘ a) '' ring r = _
    rw [image_comp, ha.image]
    exact congr_fun (image_eq_preimage_of_inverse inv_involutive.leftInverse
      inv_involutive.rightInverse) U
  · change ((fun z : ℂ => z⁻¹) ∘ a) '' S04.boundaryCircle = _
    rw [image_comp, ha.edge]
    exact congr_fun (image_eq_preimage_of_inverse inv_involutive.leftInverse
      inv_involutive.rightInverse) K

theorem inverse_edge_compact {r : ℝ} {a : ℂ → ℂ}
    (hr : r < 1) (hc : ContinuousOn a (P615.cring r)) (hi : InjOn a (P615.cring r)) :
    ContinuousOn (Function.invFunOn a (ring r ∪ S04.boundaryCircle))
      (a '' (ring r ∪ S04.boundaryCircle)) := by
  apply ((P30.continuousOn_inv_compact (P615.isCompact_cring r) hc hi).mono
    (image_mono (P615.edge_sub hr))).congr
  rintro _ ⟨z, hz, rfl⟩
  rw [hi.leftInvOn_invFunOn (P615.edge_sub hr hz),
    (hi.mono (P615.edge_sub hr)).leftInvOn_invFunOn hz]

theorem inverse_edge_reference {r : ℝ} {U K : Set ℂ} {p : ℂ} {a b : ℂ → ℂ}
    (ha : RingChart r U K p a) (hc : ContinuousOn a (P615.cring r))
    (hi : InjOn a (P615.cring r)) (hb : RingChart r U K p b) :
    ContinuousOn (Function.invFunOn b (ring r ∪ S04.boundaryCircle))
      (b '' (ring r ∪ S04.boundaryCircle)) := by
  have he := (P615.chart_unique ha hc hi hb).2
  have hm : b '' (ring r ∪ S04.boundaryCircle) ⊆ a '' P615.cring r := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, P615.edge_sub ha.radius.2 hz, (he hz).symm⟩
  apply ((P30.continuousOn_inv_compact (P615.isCompact_cring r) hc hi).mono hm).congr
  rintro _ ⟨z, hz, rfl⟩
  rw [hb.inj.leftInvOn_invFunOn hz, he hz, hi.leftInvOn_invFunOn (P615.edge_sub ha.radius.2 hz)]

theorem inverse_edge_inner {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart 0 (inside L) (flat L.trace) p a) :
    ContinuousOn (Function.invFunOn a (ring 0 ∪ S04.boundaryCircle))
      (a '' (ring 0 ∪ S04.boundaryCircle)) := by
  have hpL : p ∈ flat L.trace := by
    rw [← ha.edge, ← ha.root]
    exact mem_image_of_mem a (by show ‖(1 : ℂ)‖ = 1; simp)
  obtain ⟨b, hb, hc, hi⟩ := P612.exists_closed_inner hs hp h0 hpL
  exact inverse_edge_reference hb hc hi ha

theorem inverse_edge_sphere {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) {p : ℂ} {r : ℝ} {a : ℂ → ℂ}
    (ha : RingChart r (outside deletedPlane L) (flat L.trace) p a) :
    r = 0 ∧ ContinuousOn (Function.invFunOn a (ring r ∪ S04.boundaryCircle))
      (a '' (ring r ∪ S04.boundaryCircle)) := by
  have hz : (0 : ℂ) ∈ jordanIn (P39.planeTrace L) := by
    rw [← P615.flat_interior hs hp]; exact h0
  have hU : (0 : ℂ) ∉ outside deletedPlane L := by
    rw [exterior_domain hs hp h0]
    exact fun h => h.2 hz.2
  have hK : (0 : ℂ) ∉ flat L.trace := hz.1
  have hpL : p ∈ flat L.trace := by
    rw [← ha.edge, ← ha.root]
    exact mem_image_of_mem a (by show ‖(1 : ℂ)‖ = 1; simp)
  obtain ⟨g, hg, hgc, hgi⟩ := inverted_exterior_chart hs hp h0 hpL
  obtain ⟨hr, he⟩ := P615.chart_unique hg hgc hgi (ringChart_inv ha hU hK)
  refine ⟨hr, ?_⟩
  subst r
  have hne : ∀ z ∈ a '' (ring 0 ∪ S04.boundaryCircle), z ≠ 0 := by
    rintro _ ⟨z, hz | hz, rfl⟩ hn
    · exact hU (hn ▸ (ha.image ▸ mem_image_of_mem a hz))
    · exact hK (hn ▸ (ha.edge ▸ mem_image_of_mem a hz))
  have hm : MapsTo (fun z : ℂ => z⁻¹) (a '' (ring 0 ∪ S04.boundaryCircle))
      (g '' P615.cring 0) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, P615.edge_sub one_pos hz, (he hz).symm⟩
  have hc := (P30.continuousOn_inv_compact (P615.isCompact_cring 0) hgc hgi).comp
    (continuousOn_id.inv₀ hne) hm
  apply hc.congr
  rintro _ ⟨z, hz, rfl⟩
  change Function.invFunOn a (ring 0 ∪ S04.boundaryCircle) (a z) =
    Function.invFunOn g (P615.cring 0) ((a z)⁻¹)
  have hez : (a z)⁻¹ = g z := he hz
  rw [ha.inj.leftInvOn_invFunOn hz, hez,
    hgi.leftInvOn_invFunOn (P615.edge_sub one_pos hz)]

theorem outer_chart_unique {W : Window} (hW : W = pWin ∨ W = deletedPlane)
    {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points W)
    (h0 : S08.surroundsZero L) {r s : ℝ} {p : ℂ} {a b : ℂ → ℂ}
    (ha : RingChart r (outside W L) (flat L.trace) p a)
    (hb : RingChart s (outside W L) (flat L.trace) p b) :
    r = s ∧ EqOn a b (ring r ∪ S04.boundaryCircle) := by
  have hp : pole ∉ L.trace := by
    intro h
    obtain ⟨z, -, hz⟩ := hsub h
    exact OnePoint.coe_ne_infty z hz
  have hpL : p ∈ flat L.trace := by
    rw [← ha.edge, ← ha.root]
    exact mem_image_of_mem a (by show ‖(1 : ℂ)‖ = 1; simp)
  rcases hW with rfl | rfl
  · obtain ⟨t, c, hc⟩ := P615.exists_outer hs hsub h0 hpL
    have hi := P612.full_outer_inj hsub hc
    obtain ⟨hr, her⟩ := P615.chart_unique hc.toRingChart hc.full hi ha
    obtain ⟨hs', hes⟩ := P615.chart_unique hc.toRingChart hc.full hi hb
    have he := hr.trans hs'.symm
    refine ⟨he, her.trans ?_⟩
    simpa only [← he] using hes.symm
  · have hz : (0 : ℂ) ∈ jordanIn (P39.planeTrace L) := by
      rw [← P615.flat_interior hs hp]; exact h0
    have hU : (0 : ℂ) ∉ outside deletedPlane L := by
      rw [exterior_domain hs hp h0]; exact fun h => h.2 hz.2
    obtain ⟨g, hg, hgc, hgi⟩ := inverted_exterior_chart hs hp h0 hpL
    obtain ⟨hr, her⟩ := P615.chart_unique hg hgc hgi (ringChart_inv ha hU hz.1)
    obtain ⟨hs', hes⟩ := P615.chart_unique hg hgc hgi (ringChart_inv hb hU hz.1)
    have he := hr.trans hs'.symm
    refine ⟨he, fun z hzr => inv_injective ((her hzr).trans (hes ?_).symm)⟩
    simpa only [← he] using hzr

theorem inverse_edge_outer {W : Window} (hW : W = pWin ∨ W = deletedPlane)
    {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points W)
    (h0 : S08.surroundsZero L) {r : ℝ} {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart r (outside W L) (flat L.trace) p a) :
    ContinuousOn (Function.invFunOn a (ring r ∪ S04.boundaryCircle))
      (a '' (ring r ∪ S04.boundaryCircle)) := by
  have hp : pole ∉ L.trace := by
    intro h
    obtain ⟨z, -, hz⟩ := hsub h
    exact OnePoint.coe_ne_infty z hz
  rcases hW with rfl | rfl
  · have hpL : p ∈ flat L.trace := by
      rw [← ha.edge, ← ha.root]
      exact mem_image_of_mem a (by show ‖(1 : ℂ)‖ = 1; simp)
    obtain ⟨s, b, hb⟩ := P615.exists_outer hs hsub h0 hpL
    have hi := P612.full_outer_inj hsub hb
    obtain ⟨hr, -⟩ := P615.chart_unique hb.toRingChart hb.full hi ha
    subst r
    exact inverse_edge_reference hb.toRingChart hb.full hi ha
  · exact (inverse_edge_sphere hs hp h0 ha).2

#print axioms inverted_exterior_chart
#print axioms ringChart_inv
#print axioms inverse_edge_sphere
#print axioms outer_chart_unique
end CriticalFK.P613
