import CriticalFK.P25JoXY
import CriticalFK.P25JoArc

/-! P25, Jordan cells: the pockets of the two lines which can touch the part of the boundary behind the
target: the pocket is closed before the line has visited this part, for one of the two lines. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib MoT
open CriticalFK.P431 (behindL behindR mv mv_real mv_one mv_inj mv_half mv_comp closed_L closed_R not_before
  run_first first_eq pocket_comp same_comp trace_first left_ray right_ray realPt_inj realPt_ne_pole)
open scoped ENNReal Classical
namespace CriticalFK.P25
attribute [-instance] IGBlueprint.curveTopology

theorem sgn_ray (s : Side) {x : ℝ} : x ∈ s.ray ↔ 0 < s.sign * x := Iff.rfl

/-- Pockets end before the line does. -/
theorem Gl.ends {c : Curve} (h : Gl c) {q : Pocket} (hq : q.ofChord c) : q.last < 1 := by
  obtain ⟨x, hx, -, h2 | ⟨hl, -⟩⟩ := S12G.base_eq h.g2 hq
  · exfalso
    obtain ⟨z, hz, hzx, hzt⟩ := h.far q.side |x|
    refine disjoint_left.1 hq.2.2.2.2.2.2.1 ?_ hzt
    rw [h2.2.2]
    refine ⟨z, ?_, rfl⟩
    show q.side.sign * x < q.side.sign * z
    rw [← S12G.abs_side hx, ← S12G.abs_side (le_of_lt hz)]; exact hzx
  · exact hl

/-- **The pocket of the first point behind the target ends with the first visit.** -/
theorem Gl.first {c : Curve} (h : Gl c) {q : Pocket} (hq : q.ofChord c)
    (hb : realPt q.side.sign ∈ q.base) : c.firstTime (bh q.side 1) = q.last := by
  have hdis := hq.2.2.2.2.2.2.1
  have hl := h.ends hq
  have hsq := sign_sq q.side
  obtain ⟨x, hx, hx1, h2 | ⟨-, y, hxy, hy, hB⟩⟩ := S12G.base_eq h.g2 hq
  · exact absurd h2.1 hl.ne
  have h3 : q.side.sign * x < 1 ∧ 1 < q.side.sign * y := by
    rw [hB] at hb
    obtain ⟨z, ⟨h3, h4⟩, e⟩ := hb
    rw [realPt_inj e, hsq] at h3 h4; exact ⟨h3, h4⟩
  have hI : q.last ∈ unitInterval := ⟨hq.1.trans hq.2.1.le, hl.le⟩
  refine first_eq hI (by rw [hy]; exact mem_bh.2 h3.2.le) fun u hu => ?_
  have huI : u ∈ unitInterval := ⟨hu.1, hu.2.le.trans hl.le⟩
  rintro (h5 | ⟨z, hz, h5⟩)
  · have h4 : c.run u = c.run 1 := by rw [h5]; exact h.g2.2.2.1.symm
    exact absurd (h.g2.1 huI ⟨zero_le_one, le_rfl⟩ h4) (hu.2.trans hl).ne
  · have hz' : 1 ≤ q.side.sign * z := hz
    have hz0 : z ∈ q.side.ray := show 0 < q.side.sign * z by linarith
    have hy0 : y ∈ q.side.ray := show 0 < q.side.sign * y by linarith
    have h4 := (S12G.order_contacts h.g2 q.side z hz0 y hy0 u huI q.last hI h5.symm hy).1 hu.2
    rw [S12G.abs_side (s := q.side) (le_of_lt hz0), S12G.abs_side (s := q.side) (le_of_lt hy0)] at h4
    refine disjoint_left.1 hdis (?_ : realPt z ∈ q.base) (by rw [h5]; exact N9_8.run_mem_trace c u)
    rw [hB]; exact ⟨z, ⟨by linarith [h3.1], h4⟩, rfl⟩

/-- A component of a set is a component of every smaller set which contains it. -/
theorem comp_sub {S S' W : Set Sph} (h : S ⊆ S') (hW : IsComp S' W) (hWS : W ⊆ S) : IsComp S W := by
  obtain ⟨z, hz, rfl⟩ := hW
  have h1 : z ∈ connectedComponentIn S' z := mem_connectedComponentIn hz
  refine ⟨z, hWS h1, Subset.antisymm ?_ (connectedComponentIn_mono z h)⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn h1 hWS

theorem comp_eq {S V W : Set Sph} (hV : IsComp S V) (hW : IsComp S W) {z : Sph} (h1 : z ∈ V) (h2 : z ∈ W) : V = W := by
  obtain ⟨a, -, rfl⟩ := hV
  obtain ⟨b, -, rfl⟩ := hW
  exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm

/-- A connected set in the closed half-plane off a closed set stays at one component. -/
theorem stay {C V K : Set Sph} (hC : IsClosed C) (hV : IsComp (half \ C) V) (hK : IsPreconnected K)
    (hKC : ∀ z ∈ K, z ∉ C ∧ z ≠ pole ∧ z ∈ closure half) (h0 : (K ∩ closure V).Nonempty) : K ⊆ closure V := by
  have key : ∀ z ∈ K, z ∈ closure V → ∃ N : Set Sph, IsOpen N ∧ z ∈ N ∧ N ∩ K ⊆ closure V := by
    intro z hz hzV
    obtain ⟨h1, h2, -⟩ := hKC z hz
    obtain ⟨ζ, rfl⟩ : ∃ ζ : ℂ, IGBlueprint.pt ζ = z := OnePoint.ne_infty_iff_exists.1 h2
    have ho : IsOpen (IGBlueprint.pt ⁻¹' Cᶜ) := hC.isOpen_compl.preimage OnePoint.continuous_coe
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho ζ h1
    have hNo : IsOpen (IGBlueprint.pt '' ball ζ r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    have hzN : IGBlueprint.pt ζ ∈ IGBlueprint.pt '' ball ζ r := ⟨_, mem_ball_self hr, rfl⟩
    set B : Set Sph := IGBlueprint.pt '' (ball ζ r ∩ H) with hBd
    have hBN : IGBlueprint.pt '' ball ζ r ∩ half = B := by
      ext y
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, b, hb', e⟩
        obtain rfl : b = a := OnePoint.coe_injective e
        exact ⟨b, ⟨ha, hb'⟩, rfl⟩
      · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, a, ha', rfl⟩
    have hBp : IsPreconnected B := (((convex_ball _ _).inter
      (convex_halfSpace_im_gt 0)).isPreconnected).image _ OnePoint.continuous_coe.continuousOn
    have hBs : B ⊆ half \ C := by
      rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩; exact ⟨⟨a, ha', rfl⟩, hb ha⟩
    have hBV : B ⊆ V := by
      obtain ⟨y, hy, hyV⟩ := mem_closure_iff.1 hzV _ hNo hzN
      obtain ⟨a, -, rfl⟩ := hV
      have hyB : y ∈ B := by rw [← hBN]; exact ⟨hy, (connectedComponentIn_subset _ _ hyV).1⟩
      rw [connectedComponentIn_eq hyV]
      exact hBp.subset_connectedComponentIn hyB hBs
    refine ⟨_, hNo, hzN, fun y hy => ?_⟩
    have h3 := (hKC y hy.2).2.2
    refine closure_mono hBV ?_
    rw [← hBN]
    exact hNo.inter_closure ⟨hy.1, h3⟩
  choose! N hN1 hN2 hN3 using key
  set O : Set Sph := ⋃ z ∈ K ∩ closure V, N z with hO
  have hOo : IsOpen O := isOpen_biUnion fun z hz => hN1 z hz.1 hz.2
  intro z hz
  by_contra hn
  obtain ⟨z0, hz0, hz0V⟩ := h0
  obtain ⟨y, hyK, hyO, hyV⟩ := hK O (closure V)ᶜ hOo isClosed_closure.isOpen_compl (fun y hy => by
    by_cases h : y ∈ closure V
    · exact Or.inl (mem_iUnion₂.2 ⟨y, ⟨hy, h⟩, hN2 y hy h⟩)
    · exact Or.inr h) ⟨z0, hz0, mem_iUnion₂.2 ⟨z0, ⟨hz0, hz0V⟩, hN2 z0 hz0 hz0V⟩⟩ ⟨z, hz, hn⟩
  obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 hyO
  exact hyV (hN3 u hu.1 hu.2 ⟨hyu, hyK⟩)

end CriticalFK.P25
