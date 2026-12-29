import CriticalFK.P1047Flat
import IGBlueprint.Lib.N11_4TfrDom
import CriticalFK.P439Build

/-! P1047, part 5: the inside, the outside and the rim of an exposed loop. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P1047
open S49 ST3 P719 P889

theorem inside_trace {L : Loop} {a : ℂ} (ha : a ∈ inside L) : a ∉ flat L.trace := by
  intro h
  have h1 : pt a ∈ (L.trace ∪ outer L)ᶜ := ha.1
  exact h1 (Or.inl h)

theorem outside_trace {L : Loop} {a : ℂ} (ha : a ∈ outside pWin L) : a ∉ flat L.trace :=
  fun h => (connectedComponentIn_subset _ _ ha.2) h

theorem outside_of {L : Loop} {a : ℂ} (ha : a ∈ points pWin) (h0 : a ∉ inside L)
    (h1 : a ∉ flat L.trace) : a ∈ outside pWin L := by
  refine ⟨ha, ?_⟩
  by_contra h
  refine h0 ⟨fun h2 => h2.elim h1 h, fun h2 => ?_⟩
  rw [mem_singleton_iff.1 h2, P603.mem_p] at ha
  simp at ha

theorem closed_disc_norm {u : ℂ} (hu : pt u ∈ closure disc) : ‖u‖ ≤ 1 := by
  have h : closure disc ⊆ pt '' Metric.closedBall (0 : ℂ) 1 := by
    refine closure_minimal ?_ ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  obtain ⟨z, hz, he⟩ := h hu
  rw [← OnePoint.coe_injective he]
  exact mem_closedBall_zero_iff.1 hz

/-- The point of the closed disk over a point of the closed half-plane. -/
theorem disk_point {z : ℂ} (hz : z ∈ H) {q : Sph} (hq : q ∈ closure half) :
    ∃ u : ℂ, pt u = P612.diskChart z hz q ∧ P612.rootChart z hz (pt u) = q ∧
      (q ∈ half → ‖u‖ < 1) ∧ (q ∉ half → ‖u‖ = 1) := by
  have hc := disk_closed hz hq
  have he : pt (value (P612.diskChart z hz q)) = P612.diskChart z hz q :=
    P291.pt_value (closed_disc_ne hc)
  have hr : P612.rootChart z hz (P612.diskChart z hz q) = q :=
    (P612.diskChart z hz).symm_apply_apply q
  refine ⟨_, he, by rw [he, hr], fun h => ?_, fun h => ?_⟩
  · have h1 : P612.diskChart z hz q ∈ disc := by
      rw [← P612.diskChart_half hz]; exact mem_image_of_mem _ h
    obtain ⟨u, hu, hu'⟩ := h1
    rw [← hu']
    exact mem_ball_zero_iff.1 (show u ∈ Metric.ball (0 : ℂ) 1 from hu)
  · refine le_antisymm (closed_disc_norm (he.symm ▸ hc)) (not_lt.1 fun h1 => h ?_)
    have h2 : P612.diskChart z hz q ∈ disc := by
      rw [← he]
      exact mem_image_of_mem _ (show _ ∈ Metric.ball (0 : ℂ) 1 from mem_ball_zero_iff.2 h1)
    rw [← P612.rootChart_disc hz]
    exact ⟨_, h2, hr⟩

variable {p : MDuo} {s : Side} {σ : List ℕ} {v : S44.Node} {L : Loop}

theorem content_zero (hv : S44.cell s p.1 σ = some v) :
    (content s σ p).2 = zeroOf p.2 v := by
  simp only [content, hv, Option.elim_some, zeroOf]

theorem incl_of (hv : S44.cell s p.1 σ = some v) (hw : p.2 ∈ H)
    (hz : (content s σ p).2 ∈ H) (u : ℂ) : cellIncl s σ p u =
      value (P612.diskChart p.2 hw (v.chart (P612.rootChart (content s σ p).2 hz (pt u)))) := by
  simp only [cellIncl, dite_eq_left hw, dite_eq_left hz, hv, Option.elim_some]

/-- The cell lies inside. -/
theorem cell_inside (hv : S44.cell s p.1 σ = some v) (hw : p.2 ∈ H)
    (hz : (content s σ p).2 ∈ H) (hb : Boundary (cellIncl s σ p) L)
    {z : ℂ} (hzz : z ∈ points (winOf p.2 v)) : gl p.2 hw v.chart z ∈ inside L := by
  rw [points_winOf, ← content_zero hv] at hzz
  obtain ⟨u, h1, h2, h3, -⟩ := disk_point hz (half_closed hzz.1)
  have hu := h3 (mem_image_of_mem _ hzz.1)
  rw [← hb.image]
  refine ⟨u, ⟨norm_pos_iff.2 fun h0 => ?_, hu⟩, by rw [incl_of hv hw hz, h2]; rfl⟩
  rw [h0, P612.rootChart_zero hz] at h2
  exact hzz.2 (OnePoint.coe_injective h2).symm

/-- The real line goes to the loop. -/
theorem cell_rim (hv : S44.cell s p.1 σ = some v) (hw : p.2 ∈ H)
    (hz : (content s σ p).2 ∈ H) (hb : Boundary (cellIncl s σ p) L) (r : ℝ) :
    gl p.2 hw v.chart r ∈ flat L.trace := by
  obtain ⟨u, -, h2, -, h4⟩ := disk_point hz (line_closed r)
  rw [← hb.edge]
  exact ⟨u, h4 (P439.realPt_not_half r), by rw [incl_of hv hw hz, h2]; rfl⟩

theorem cell_rim_inj (hv : S44.cell s p.1 σ = some v) (hw : p.2 ∈ H)
    (hz : (content s σ p).2 ∈ H) (hb : Boundary (cellIncl s σ p) L) {r r' : ℝ}
    (he : gl p.2 hw v.chart r = gl p.2 hw v.chart r') : r = r' := by
  obtain ⟨u, -, h2, -, h4⟩ := disk_point hz (line_closed r)
  obtain ⟨u', -, h2', -, h4'⟩ := disk_point hz (line_closed r')
  have h : u = u' := by
    refine hb.inj (Or.inr (h4 (P439.realPt_not_half r)))
      (Or.inr (h4' (P439.realPt_not_half r'))) ?_
    rw [incl_of hv hw hz, incl_of hv hw hz, h2, h2']
    exact he
  rw [h, h2'] at h2
  exact (Complex.ofReal_injective (OnePoint.coe_injective h2)).symm

/-- A node whose region is disjoint from the cell lies outside. -/
theorem node_outside (hv : S44.cell s p.1 σ = some v) (hw : p.2 ∈ H)
    (hz : (content s σ p).2 ∈ H) (hb : Boundary (cellIncl s σ p) L)
    (hd : NodeData p.1 v) {v' : S44.Node} (hd' : NodeData p.1 v')
    (hdis : Disjoint (v'.chart '' half) (v.chart '' half)) {z : ℂ}
    (hzz : z ∈ points (winOf p.2 v')) : gl p.2 hw v'.chart z ∈ outside pWin L := by
  have hzH : z ∈ H := winOf_le _ _ hzz
  have hop : IsOpen (v'.chart '' half) := by
    have h1 : v'.chart '' half = pt '' (localCoord v'.chart '' H) := by
      rw [half, image_image, image_image]
      refine image_congr fun y hy => ?_
      have h2 : v'.chart (pt y) ∈ half := hd'.ch.maps (mem_image_of_mem _ hy)
      refine (P291.pt_value fun h => ?_).symm
      rw [h] at h2
      obtain ⟨u, -, hu⟩ := h2
      exact OnePoint.coe_ne_infty u hu
    rw [h1]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _
      (Lib.N11_4Tfr.isOpen_image QuantumZipper.isOpen_H hd'.ch.conf.diff.continuousOn
        hd'.ch.conf.inj)
  have key : ∀ q ∈ closure half, v'.chart (pt z) ≠ v.chart q := by
    intro q hq he
    have h1 : v.chart q ∈ closure (v.chart '' half) :=
      hd.cont.image_closure ⟨q, hq, rfl⟩
    exact disjoint_left.1 (hdis.closure_right hop) ⟨_, mem_image_of_mem _ hzH, rfl⟩ (he ▸ h1)
  have key' : ∀ u : ℂ, ‖u‖ ≤ 1 → cellIncl s σ p u ≠ gl p.2 hw v'.chart z := by
    intro u hu he
    have h1 : P612.rootChart (content s σ p).2 hz (pt u) ∈ closure half := by
      rw [← P612.rootChart_closed hz]
      refine mem_image_of_mem _ ?_
      have h2 : u ∈ closure (Metric.ball (0 : ℂ) 1) := by
        rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hu
      exact OnePoint.continuous_coe.continuousOn.image_closure ⟨u, h2, rfl⟩
    rw [incl_of hv hw hz] at he
    refine key _ h1 ((P612.diskChart p.2 hw).injective ?_)
    have h3 := congrArg pt he
    rw [gl_pt hd' (half_closed hzH),
      P291.pt_value (closed_disc_ne (disk_closed hw (closed_of hd h1)))] at h3
    exact h3.symm
  refine outside_of ((gl_conf hd').maps hzz) (fun h => ?_) (fun h => ?_)
  · rw [← hb.image] at h
    obtain ⟨u, hu, he⟩ := h
    exact key' u hu.2.le he
  · rw [← hb.edge] at h
    obtain ⟨u, hu, he⟩ := h
    exact key' u (le_of_eq hu) he

end CriticalFK.P1047
