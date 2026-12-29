import CriticalFK.P626Orientation
import CriticalFK.P613Exterior
import CriticalFK.P613NestedGeometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Winding numbers of the charts on the two sides of a loop. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical Real

namespace CriticalFK.P626
open S49 ST3 S04 InteractingSLE.WangWu InteractingSLE.Orientation

theorem cring_zero : P615.cring 0 = closedBall (0 : ℂ) 1 := by
  ext z
  simp [P615.cring, norm_nonneg]

theorem closed_chart_hol {g : ℂ → ℂ}
    (hc : ContinuousOn g (P615.cring 0)) (hd : DifferentiableOn ℂ g (ring 0)) :
    DifferentiableOn ℂ g (ball 0 1) := by
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds (0 : ℂ) zero_lt_one)).1
  rw [P615.ring_zero] at hd
  refine ⟨hd, ?_⟩
  rw [cring_zero] at hc
  exact (hc 0 (mem_closedBall_self zero_le_one)).continuousAt
    (closedBall_mem_nhds _ zero_lt_one)

theorem inner_chart_winding {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) {p : ℂ} {b : ℂ → ℂ}
    (hb : RingChart 0 (inside L) (flat L.trace) p b) :
    windNum (b ∘ circleFrom 1) 0 = 1 := by
  have hpL : p ∈ flat L.trace := hb.root ▸ (hb.edge ▸ mem_image_of_mem b norm_one)
  obtain ⟨g, hg, hc, hi⟩ := P612.exists_closed_inner hs hp h0 hpL
  have hz := P613.inner_zero hs hp h0 hg hc hi
  have hd := closed_chart_hol hc hg.hol
  have he := P612.inner_chart_unique hs hp h0 hb hg
  have hgc := hc.mono (P615.edge_sub (r := 0) one_pos)
  have hn (z : ℂ) (hz' : z ∈ boundaryCircle) : g z ≠ 0 := by
    intro h
    have hzi := hi (P615.edge_sub one_pos (Or.inr hz'))
      (show (0 : ℂ) ∈ P615.cring 0 by rw [cring_zero]; exact mem_closedBall_self zero_le_one)
      (h.trans hz.symm)
    have : ‖z‖ = 1 := hz'
    simp [hzi] at this
  calc
    _ = windNum (g ∘ circleFrom 1) 0 := by
      apply winding_congr
        ((hb.cont.mono subset_union_right).comp (P91.continuous_circleFrom 1).continuousOn
          (fun _ _ => P91.circleFrom_mem norm_one _))
        ((hgc.mono subset_union_right).comp (P91.continuous_circleFrom 1).continuousOn
          (fun _ _ => P91.circleFrom_mem norm_one _))
        (by simp [P91.circleFrom_zero, P91.circleFrom_one])
        (by simp [P91.circleFrom_zero, P91.circleFrom_one])
        (fun t _ => hn _ (P91.circleFrom_mem norm_one t))
      exact fun t _ => he (Or.inr (P91.circleFrom_mem norm_one t))
    _ = 1 := hz ▸ winding_disk (cring_zero ▸ hc) hd (cring_zero ▸ hi)

/-- The exterior reference chart has a holomorphic extension after inversion,
with its centre at zero. -/
theorem exterior_reference {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) {p : ℂ} (hpL : p ∈ flat L.trace) :
    ∃ g, RingChart 0 ((fun z : ℂ => z⁻¹) ⁻¹' outside deletedPlane L)
      ((fun z : ℂ => z⁻¹) ⁻¹' flat L.trace) p⁻¹ g ∧
      ContinuousOn g (P615.cring 0) ∧ InjOn g (P615.cring 0) ∧ g 0 = 0 := by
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
      fun z : ℂ => z⁻¹ := by funext z; exact zero_add _
  change g '' (ball 0 1 \ {0}) =
    InteractingSLE.Foundations.Schoenflies.invAt 0 ⁻¹'
      ((flat L.trace)ᶜ \ connectedComponentIn (flat L.trace)ᶜ 0) at gb
  rw [hside, hinv, ← P613.exterior_domain hs hp h0, ← P615.ring_zero] at gb
  change g '' sphere 0 1 = InteractingSLE.Foundations.Schoenflies.invAt 0 ⁻¹' flat L.trace at gs
  rw [hinv, ← P615.circle_eq] at gs
  have he : ring 0 ∪ boundaryCircle ⊆ closedBall (0 : ℂ) 1 := by
    intro z hz'
    rw [mem_closedBall_zero_iff]
    exact (P615.edge_sub one_pos hz').2
  obtain ⟨c, hc, ha⟩ := P615.turn_chart (r := 0) (p := p⁻¹) (by norm_num)
    (gd.mono (by rw [P615.ring_zero]; exact diff_subset)) (gc.mono he) (gi.mono he)
    gb gs (by simpa only [mem_preimage, inv_inv] using hpL)
  have hm : MapsTo (fun z : ℂ => c * z) (P615.cring 0) (closedBall 0 1) := by
    intro z hz'
    rw [mem_closedBall_zero_iff, norm_mul, hc, one_mul]
    exact hz'.2
  refine ⟨_, ha, gc.comp (by fun_prop) hm, ?_, by simpa using gz⟩
  intro z hz' w hw hh
  exact mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [hc]; norm_num))
    (gi (hm hz') (hm hw) hh)

theorem exterior_chart_winding {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) {p : ℂ} {a : ℂ → ℂ}
    (ha : RingChart 0 (outside deletedPlane L) (flat L.trace) p a) :
    windNum (a ∘ circleFrom 1) 0 = -1 := by
  have hpL : p ∈ flat L.trace := ha.root ▸ (ha.edge ▸ mem_image_of_mem a norm_one)
  have hz : (0 : ℂ) ∈ jordanIn (flat L.trace) := by
    change (0 : ℂ) ∈ jordanIn (P39.planeTrace L)
    rw [← P615.flat_interior hs hp]; exact h0
  have hU : (0 : ℂ) ∉ outside deletedPlane L := by
    rw [P613.exterior_domain hs hp h0]
    exact fun h => h.2 hz.2
  obtain ⟨g, hg, hc, hi, hg0⟩ := exterior_reference hs hp h0 hpL
  have hai := P613.ringChart_inv ha hU hz.1
  have he := (P615.chart_unique hg hc hi hai).2
  have he' (t : ℝ) : (a (circleFrom 1 t))⁻¹ = g (circleFrom 1 t) :=
    he (Or.inr (P91.circleFrom_mem norm_one t))
  have hn (t : ℝ) : a (circleFrom 1 t) ≠ 0 := by
    intro h
    exact hz.1 (h ▸ (ha.edge ▸ mem_image_of_mem a (P91.circleFrom_mem norm_one t)))
  have hca : ContinuousOn (a ∘ circleFrom 1) (Icc (0 : ℝ) 1) :=
    (ha.cont.mono subset_union_right).comp (P91.continuous_circleFrom 1).continuousOn
      (fun _ _ => P91.circleFrom_mem norm_one _)
  have hw := winding_inverse hca (fun t _ => hn t)
    (by simp [P91.circleFrom_zero, P91.circleFrom_one])
  have hfun : (fun t => ((a ∘ circleFrom 1) t)⁻¹) = g ∘ circleFrom 1 := funext he'
  have hgw := winding_disk (cring_zero ▸ hc) (closed_chart_hol hc hg.hol) (cring_zero ▸ hi)
  rw [hg0] at hgw
  rw [hfun, hgw] at hw
  omega

end CriticalFK.P626

#print axioms CriticalFK.P626.inner_chart_winding
#print axioms CriticalFK.P626.exterior_chart_winding
