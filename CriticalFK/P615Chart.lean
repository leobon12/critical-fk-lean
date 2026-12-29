import CriticalFK.P30RingTop
import CriticalFK.P39Inside
import CriticalFK.P482Rado
import CriticalFK.S49DefsCut
import IGBlueprint.Lib.N78_RingMap

/-! P615, charts 1: the ring chart of the inside of a simple loop around 0. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
namespace CriticalFK.P615
open CriticalFK.S49 LQGMetric.JordanMap InteractingSLE.WangWu
open ST3 (Loop loopInterior)

theorem circle_eq : S04.boundaryCircle = sphere (0 : ℂ) 1 := by
  ext z; simp [S04.boundaryCircle]

theorem ring_zero : ring 0 = ball (0 : ℂ) 1 \ {0} := by
  ext z; simp [ring, and_comm]

theorem isOpen_ring (r : ℝ) : IsOpen (ring r) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem points_ringWin (r : ℝ) : points (ringWin r) = ring r := (isOpen_ring r).interior_eq

theorem ring_union_circle {r : ℝ} (hr : r < 1) : ring r ∪ S04.boundaryCircle = {u : ℂ | r < ‖u‖ ∧ ‖u‖ ≤ 1} := by
  ext z
  simp only [ring, S04.boundaryCircle, mem_union, mem_setOf_eq]
  constructor
  · rintro (h | h)
    · exact ⟨h.1, h.2.le⟩
    · exact ⟨by rw [h]; exact hr, h.le⟩
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h2 with h | h
    · exact Or.inr h
    · exact Or.inl ⟨h1, h⟩

/-- A chart without the root, turned so that `1 ↦ p`. -/
theorem turn_chart {r : ℝ} (hr : 0 ≤ r ∧ r < 1) {U L : Set ℂ} {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (ring r))
    (hc : ContinuousOn φ (ring r ∪ S04.boundaryCircle)) (hi : InjOn φ (ring r ∪ S04.boundaryCircle))
    (hU : φ '' ring r = U) (hL : φ '' S04.boundaryCircle = L) {p : ℂ} (hp : p ∈ L) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ RingChart r U L p (fun u => φ (c * u)) := by
  rw [← hL] at hp
  obtain ⟨c, hc1, rfl⟩ := hp
  have hc1 : ‖c‖ = 1 := hc1
  have hc0 : c ≠ 0 := norm_pos_iff.1 (by rw [hc1]; exact one_pos)
  have hn : ∀ z : ℂ, ‖c * z‖ = ‖z‖ := fun z => by rw [norm_mul, hc1, one_mul]
  have him : ∀ S : Set ℝ, (fun u => c * u) '' {u : ℂ | ‖u‖ ∈ S} = {u : ℂ | ‖u‖ ∈ S} := by
    intro S; ext z; constructor
    · rintro ⟨u, hu, rfl⟩; show ‖c * u‖ ∈ S; rw [hn]; exact hu
    · intro hz
      refine ⟨c⁻¹ * z, ?_, by field_simp⟩
      show ‖c⁻¹ * z‖ ∈ S
      rw [norm_mul, norm_inv, hc1, inv_one, one_mul]; exact hz
  have h1 : (fun u => c * u) '' ring r = ring r := him (Ioo r 1)
  have h2 : (fun u => c * u) '' S04.boundaryCircle = S04.boundaryCircle := him {1}
  have m1 : MapsTo (fun u => c * u) (ring r) (ring r) := fun u hu => h1 ▸ mem_image_of_mem _ hu
  have m2 : MapsTo (fun u => c * u) (ring r ∪ S04.boundaryCircle) (ring r ∪ S04.boundaryCircle) := fun u hu =>
    hu.elim (fun h => Or.inl (m1 h)) fun h => Or.inr (h2 ▸ mem_image_of_mem _ h)
  refine ⟨c, hc1, hr, hd.comp (by fun_prop) m1, hc.comp (by fun_prop) m2, ?_, ?_, ?_, by simp⟩
  · exact fun a ha b hb e => mul_left_cancel₀ hc0 (hi (m2 ha) (m2 hb) e)
  · rw [← hU]; conv_rhs => rw [← h1, image_image]
  · rw [← hL]; conv_rhs => rw [← h2, image_image]

theorem flat_trace (L : Loop) : flat L.trace = P39.planeTrace L := rfl

theorem flat_interior {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) :
    flat (loopInterior L) = jordanIn (P39.planeTrace L) := by
  rw [← P39.inside_eq_loopInterior hs hp]
  exact preimage_image_eq _ OnePoint.coe_injective

/-- **The chart of the inside.** -/
theorem exists_inner {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L) {p : ℂ}
    (hpL : p ∈ flat L.trace) : ∃ b, RingChart 0 (inside L) (flat L.trace) p b := by
  have hJ := P39.planeTrace_jordan hs hp
  have h0' : (0 : ℂ) ∈ jordanIn (P39.planeTrace L) := by
    rw [← flat_interior hs hp]; exact h0
  obtain ⟨φ, hc, hi, hd, hz, hb, hS, -⟩ := P482.normalized_map hJ h0'
  have hsub : ring 0 ∪ S04.boundaryCircle ⊆ closedBall (0 : ℂ) 1 := by
    rw [ring_union_circle one_pos]; intro z hz; simpa using hz.2
  have hr : ring 0 ⊆ ball (0 : ℂ) 1 := by rw [ring_zero]; exact diff_subset
  obtain ⟨c, -, h⟩ := turn_chart (r := 0) (U := inside L) (L := flat L.trace) (by norm_num) (hd.mono hr) (hc.mono hsub)
    (hi.mono hsub) (by
      rw [ring_zero, (hi.mono ball_subset_closedBall).image_diff_subset (by simp), hb, image_singleton, hz, inside,
        flat_interior hs hp]) (by rw [circle_eq, hS, flat_trace]) hpL
  exact ⟨_, h⟩

end CriticalFK.P615
