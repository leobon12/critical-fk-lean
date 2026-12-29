import CriticalFK.P617Flip
import CriticalFK.P626InverseField
import CriticalFK.P613RimTransport

/-! P791: loops through the inverted charts, and the mark at infinity of the inverted inner chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P791
open S49 ST3 Lib.SphereTopology InteractingSLE.WangWu

theorem one_edge : (1 : ℂ) ∈ S04.boundaryCircle := norm_one

/-- The inner chart tends to the mark 0, so its inverse tends to the mark at infinity. -/
theorem inverse_inner_mark {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) {p : ℂ} {b : ℂ → ℂ}
    (hb : RingChart 0 (inside L) (flat L.trace) p b) :
    Tendsto (fun u => pt (b u)⁻¹) (𝓝[ring 0] 0) (𝓝 pole) := by
  have hpL : p ∈ flat L.trace := by
    rw [← hb.edge, ← hb.root]
    exact mem_image_of_mem b one_edge
  have hJ := P39.planeTrace_jordan hs hp
  have h0' : (0 : ℂ) ∈ jordanIn (P39.planeTrace L) := by
    rw [← P615.flat_interior hs hp]; exact h0
  obtain ⟨φ, hc, hi, hd, hz, hball, hS, -⟩ := P482.normalized_map hJ h0'
  have hsub : ring 0 ∪ S04.boundaryCircle ⊆ closedBall (0 : ℂ) 1 := by
    rw [P615.ring_union_circle one_pos]; intro z hz; simpa using hz.2
  have hr : ring 0 ⊆ ball (0 : ℂ) 1 := by
    rw [P615.ring_zero]; exact diff_subset
  obtain ⟨c, -, h⟩ := P615.turn_chart (r := 0) (U := inside L)
    (L := flat L.trace) (by norm_num) (hd.mono hr) (hc.mono hsub)
    (hi.mono hsub) (by
      rw [P615.ring_zero, (hi.mono ball_subset_closedBall).image_diff_subset
        (by simp), hball, image_singleton, hz, inside, P615.flat_interior hs hp])
    (by rw [P615.circle_eq, hS, P615.flat_trace]) hpL
  have he := P612.inner_chart_unique hs hp h0 hb h
  have hcont : ContinuousAt (fun u => φ (c * u)) 0 := by
    apply ContinuousAt.comp (f := fun u : ℂ => c * u) (g := φ)
    · rw [mul_zero]
      exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
    · fun_prop
  have ht : Tendsto (fun u => φ (c * u)) (𝓝[ring 0] 0) (𝓝 0) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ring 0))
    simpa only [mul_zero, hz] using this
  have hi := (invertHomeo.continuous.tendsto (pt 0)).comp
    ((OnePoint.continuous_coe.tendsto (0 : ℂ)).comp ht)
  rw [show invertHomeo (pt 0) = pole from invert_pt_zero] at hi
  apply hi.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hbu : b u ≠ 0 := (hb.image ▸ mem_image_of_mem b hu : b u ∈ inside L).2
  change invert (pt (φ (c * u))) = pt (b u)⁻¹
  rw [show φ (c * u) = b u from (he (Or.inl hu)).symm, invert_pt_of_ne hbu]

/-- Inversion of a loop collection matches the loops in any region. -/
theorem matching_flip (Γ : LoopCollection) (A : Set Sph) :
    P613.LoopMatching Γ (P617.flipLoops Γ) A (invertHomeo '' A) invertHomeo := by
  obtain ⟨e, he⟩ := mapCollection_spec invertHomeo Γ
  have ht : ∀ i, (occurrenceLoop (e i)).trace = invertHomeo '' (occurrenceLoop i).trace :=
    fun i => by rw [he i, P38.loop_map_trace]
  refine ⟨e.subtypeEquiv fun i => ?_, fun i => ht i.1⟩
  change _ ↔ (occurrenceLoop (e i)).trace ⊆ _
  rw [ht i]
  exact (image_subset_image_iff invertHomeo.injective).symm

theorem invert_image_flat {U : Set ℂ} (hU : (0 : ℂ) ∉ U) :
    invertHomeo '' (pt '' U) = pt '' ((fun z : ℂ => z⁻¹) ⁻¹' U) := by
  have hn : ∀ z ∈ U, z ≠ 0 := fun z hz he => hU (he ▸ hz)
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z⁻¹, by simpa only [mem_preimage, inv_inv] using hz,
      (invert_pt_of_ne (hn z hz)).symm⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨pt z⁻¹, ⟨z⁻¹, hz, rfl⟩, ?_⟩
    change invert (pt z⁻¹) = pt z
    rw [invert_pt_of_ne (hn _ hz), inv_inv]

/-- Loops read through a chart are the inverted loops read through the inverted chart. -/
theorem loops_flip {r : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ} (ha : RingChart r U K p a)
    (hU : (0 : ℂ) ∉ U) {Γ Δ : LoopCollection}
    (h : LoopsThrough a (ring r) (pt '' U) Γ Δ) :
    LoopsThrough (fun z => (a z)⁻¹) (ring r) (pt '' ((fun z : ℂ => z⁻¹) ⁻¹' U))
      (P617.flipLoops Γ) Δ := by
  have hh := P613.loopsBy_push (matching_flip Γ (pt '' U)) h
  rw [invert_image_flat hU] at hh
  apply P612.loopsBy_congr ?_ hh
  rintro _ ⟨z, hz, rfl⟩
  have hn : a z ≠ 0 := fun he => hU (he ▸ (ha.image ▸ mem_image_of_mem a hz))
  exact invert_pt_of_ne hn

end CriticalFK.P791

#print axioms CriticalFK.P791.inverse_inner_mark
#print axioms CriticalFK.P791.loops_flip
