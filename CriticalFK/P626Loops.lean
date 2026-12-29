import CriticalFK.P626Charts
import CriticalFK.P38FilteredOccurrences
import CriticalFK.P612Loops
import IGBlueprint.Lib.N30_1DiskEmbedding

/-! Loop transport retains every occurrence, including repeated copies. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P626
open S49 ST3

/-- Pull a subcollection back through an ambient homeomorphism. -/
theorem loopsBy_homeomorph (F : Sphere ≃ₜ Sphere) (A : Set Sphere)
    {Γ : LoopCollection} (hs : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) :
    LoopsBy F A (F '' A) Γ
      (mapCollection F.symm (P38.localCollection (F '' A) Γ)) := by
  let Ξ := P38.localCollection (F '' A) Γ
  let e := P38.filterOccurrenceEquiv {L : Loop | L.trace ⊆ F '' A} Γ
  obtain ⟨d, hd⟩ := mapCollection_spec F.symm Ξ
  let b := d.symm.trans e.symm
  have he (i : Occurrence Ξ) : occurrenceLoop i = occurrenceLoop (e.symm i).1 := by
    have hh := P38.filterOccurrenceEquiv_loop {L : Loop | L.trace ⊆ F '' A} Γ (e.symm i)
    change occurrenceLoop (e (e.symm i)) = _ at hh
    exact (congrArg occurrenceLoop (e.apply_symm_apply i)).symm.trans hh
  have hl (i : Occurrence (mapCollection F.symm Ξ)) :
      occurrenceLoop i = (occurrenceLoop (b i).1).map F.symm := by
    have hh := hd (d.symm i)
    rw [d.apply_symm_apply, he] at hh
    exact hh
  refine ⟨b, fun i => ?_⟩
  rw [hl]
  refine ⟨P38.loop_map_simple F.symm (hs _), ?_, ?_⟩
  · rw [P38.loop_map_trace]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (b i).property hz
    simpa only [F.symm_apply_apply] using hw
  · rw [P38.loop_map_trace, image_image]
    simp only [F.apply_symm_apply, image_id']

/-- A plane chart which extends ambiently has a genuine loop collection
on its source, without an assumption about the number of small loops. -/
theorem loopsThrough_extension {f : ℂ → ℂ} {A U : Set ℂ}
    (H : ℂ ≃ₜ ℂ) (hH : EqOn H f A) (him : f '' A = U)
    {Γ : LoopCollection} (hs : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) :
    ∃ Δ, LoopsThrough f A (pt '' U) Γ Δ := by
  have he : EqOn H.onePointCongr (atInfinity f) (pt '' A) := by
    rintro _ ⟨z, hz, rfl⟩
    change pt (H z) = pt (f z)
    rw [hH hz]
  have hi : H.onePointCongr '' (pt '' A) = pt '' U := by
    rw [he.image_eq, ← him, image_image, image_image]
    rfl
  obtain h := loopsBy_homeomorph H.onePointCongr (pt '' A) hs
  rw [hi] at h
  exact ⟨_, P612.loopsBy_congr he h⟩

/-- The normalized inside chart may be chosen with its closed-disk
embedding retained. -/
theorem inner_chart_extension {L : Loop} (hs : L.IsSimple)
    (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L) {p : ℂ}
    (hpL : p ∈ flat L.trace) :
    ∃ (b : ℂ → ℂ) (H : ℂ ≃ₜ ℂ),
      RingChart 0 (inside L) (flat L.trace) p b ∧
      EqOn H b (closedBall 0 1) := by
  have hJ := P39.planeTrace_jordan hs hp
  have h0' : (0 : ℂ) ∈ InteractingSLE.WangWu.jordanIn (P39.planeTrace L) := by
    rw [← P615.flat_interior hs hp]
    exact h0
  obtain ⟨φ, hc, hi, hd, hz, hb, hS, -⟩ := P482.normalized_map hJ h0'
  have hsub : ring 0 ∪ S04.boundaryCircle ⊆ closedBall (0 : ℂ) 1 := by
    rw [P615.ring_union_circle one_pos]
    intro z hz
    simpa using hz.2
  have hr : ring 0 ⊆ ball (0 : ℂ) 1 := by
    rw [P615.ring_zero]
    exact diff_subset
  obtain ⟨c, hc1, h⟩ := P615.turn_chart (r := 0) (U := inside L)
    (L := flat L.trace) (by norm_num) (hd.mono hr) (hc.mono hsub)
    (hi.mono hsub) (by
      rw [P615.ring_zero, (hi.mono ball_subset_closedBall).image_diff_subset (by simp),
        hb, image_singleton, hz, inside, P615.flat_interior hs hp])
    (by rw [P615.circle_eq, hS, P615.flat_trace]) hpL
  have hc0 : c ≠ 0 := norm_pos_iff.1 (by rw [hc1]; exact one_pos)
  have hn (z : ℂ) : ‖c * z‖ = ‖z‖ := by rw [norm_mul, hc1, one_mul]
  have hm : MapsTo (fun z => c * z) (closedBall (0 : ℂ) 1) (closedBall 0 1) := by
    intro z hz
    simpa only [mem_closedBall_zero_iff, hn] using hz
  have hbrot : (fun z => c * z) '' ball (0 : ℂ) 1 = ball 0 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa only [mem_ball_zero_iff, hn] using hw
    · intro hz
      refine ⟨c⁻¹ * z, ?_, by simp [hc0]⟩
      simpa only [mem_ball_zero_iff, norm_mul, norm_inv, hc1, inv_one, one_mul] using hz
  obtain ⟨H, hH⟩ := Lib.N30_1DiskEmbedding.exists_homeo_extending_disk
    (hc.comp (by fun_prop) hm)
    (hi.comp (mul_right_injective₀ hc0).injOn hm) (by
      change IsOpen ((fun z => φ (c * z)) '' ball (0 : ℂ) 1)
      rw [← image_image φ (fun z => c * z), hbrot, hb]
      exact InteractingSLE.WangWu.isOpen_jordanIn hJ)
  exact ⟨_, H, h, hH⟩

/-- The inside chart and all interior loops can be constructed together. -/
theorem inner_chart_loops {L : Loop} (hs : L.IsSimple)
    (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L) {p : ℂ}
    (hpL : p ∈ flat L.trace) {Γ : LoopCollection}
    (hΓ : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) :
    ∃ b Δ, RingChart 0 (inside L) (flat L.trace) p b ∧
      LoopsThrough b (ring 0) (pt '' inside L) Γ Δ := by
  obtain ⟨b, H, hb, hH⟩ := inner_chart_extension hs hp h0 hpL
  obtain ⟨Δ, hΔ⟩ := loopsThrough_extension H (hH.mono (by
    intro z hz
    exact mem_closedBall_zero_iff.2 hz.2.le)) hb.image hΓ
  exact ⟨b, Δ, hb, hΔ⟩

end CriticalFK.P626

#print axioms CriticalFK.P626.inner_chart_loops
