import CriticalFK.P626CompactLoops
import CriticalFK.P615Same
import IGBlueprint.Lib.N37_4FinTipAco

/-! The outside chart carries every loop in the annulus. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P626
open S49 ST3

theorem fullChart_inj {r : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ}
    (ha : P615.FullChart r U K p a)
    (hU : U ⊆ ball 0 1) (hK : K ⊆ ball 0 1) :
    InjOn a (P615.cring r) := by
  have hsmall {z : ℂ} (hz : z ∈ ring r ∪ S04.boundaryCircle) : ‖a z‖ < 1 := by
    rcases hz with hz | hz
    · exact mem_ball_zero_iff.1 (hU (ha.image ▸ mem_image_of_mem a hz))
    · exact mem_ball_zero_iff.1 (hK (ha.edge ▸ mem_image_of_mem a hz))
  have hlow {z : ℂ} (hz : ‖z‖ = r) : ‖a z‖ = 1 := by
    simpa only [mem_sphere_zero_iff_norm] using
      ha.low.mapsTo (mem_sphere_zero_iff_norm.2 hz)
  intro x hx y hy he
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0 <;>
    rcases eq_or_lt_of_le hy.1 with hy0 | hy0
  · exact ha.low.injOn (mem_sphere_zero_iff_norm.2 hx0.symm)
      (mem_sphere_zero_iff_norm.2 hy0.symm) he
  · have hs := hsmall ((P615.mem_edge ha.radius.2).2 ⟨hy0, hy.2⟩)
    rw [← he, hlow hx0.symm] at hs
    exact False.elim (lt_irrefl _ hs)
  · have hs := hsmall ((P615.mem_edge ha.radius.2).2 ⟨hx0, hx.2⟩)
    rw [he, hlow hy0.symm] at hs
    exact False.elim (lt_irrefl _ hs)
  · exact ha.inj ((P615.mem_edge ha.radius.2).2 ⟨hx0, hx.2⟩)
      ((P615.mem_edge ha.radius.2).2 ⟨hy0, hy.2⟩) he

theorem loopsThrough_compact {K A : Set ℂ} {f : ℂ → ℂ}
    (hK : IsCompact K) (hc : ContinuousOn f K) (hi : InjOn f K)
    (hA : A ⊆ K) {Γ : LoopCollection}
    (hs : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) :
    ∃ Δ, LoopsThrough f A (pt '' (f '' A)) Γ Δ := by
  have hinj : InjOn (atInfinity f) (pt '' K) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    exact congrArg pt (hi hx hy (OnePoint.coe_injective he))
  obtain ⟨Δ, hΔ⟩ := loopsBy_compact (hK.image OnePoint.continuous_coe)
    (Lib.N37_4Fin.contOn_pt hc) hinj (image_mono hA) hs
  have him : atInfinity f '' (pt '' A) = pt '' (f '' A) := by
    rw [image_image, image_image]
    rfl
  exact ⟨Δ, him ▸ hΔ⟩

theorem outer_chart_loops {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    {p : ℂ} (hp : p ∈ flat L.trace) {Γ : LoopCollection}
    (hΓ : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) :
    ∃ q a Δ, RingChart ‖q‖ (outside pWin L) (flat L.trace) p a ∧
      Tendsto (fun u => pt (a u)) (𝓝[ring ‖q‖] q) (𝓝 (pt 1)) ∧
      LoopsThrough a (ring ‖q‖) (pt '' outside pWin L) Γ Δ := by
  obtain ⟨r, a, ha⟩ := P615.exists_outer hs hsub h0 hp
  have hD : points pWin ⊆ ball (0 : ℂ) 1 := by
    rw [P615.points_ringWin]
    exact fun z hz => mem_ball_zero_iff.2 hz.2
  have hU : outside pWin L ⊆ ball (0 : ℂ) 1 := fun _ hz => hD hz.1
  have hK : flat L.trace ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    obtain ⟨w, hw, he⟩ := hsub hz
    exact OnePoint.coe_injective he ▸ hD hw
  obtain ⟨Δ, hΔ⟩ := loopsThrough_compact (P615.isCompact_cring r) ha.full
    (fullChart_inj ha hU hK) (fun z hz => ⟨hz.1.le, hz.2.le⟩ :
      ring r ⊆ P615.cring r) hΓ
  rw [ha.image] at hΔ
  obtain ⟨q, hq, -, hlim⟩ := fullChart_mark ha
  exact ⟨q, a, Δ, hq.symm ▸ ha.toRingChart, hlim, hq.symm ▸ hΔ⟩

end CriticalFK.P626

#print axioms CriticalFK.P626.outer_chart_loops
