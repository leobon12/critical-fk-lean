import CriticalFK.P2189Near
import CriticalFK.P2114Plan
import CriticalFK.P1473Glue

/-! P2189: `P2114.Gap6`, small moves of the cuts keep strict orders. Almost surely no mark is a jump time of a caller (`P1160.quiet_ae`), so the sides are continuous there; the rest is `strict_order`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2189
open I01 P2069 P1995 P598 P2067 P1645 P2114
open P1153 (path)
open P2036 (nd jmp)

/-- No jump, so continuous. -/
theorem cont_of {w : S12.SidePath} {s : F14.Side} {t : ℝ≥0} (h : jmp w (ix s) t = 0) : ContinuousAt (sideVal w s) t := by
  have h1 : Function.leftLim (sideVal w s) t = sideVal w s t := (sub_eq_zero.1 h).symm
  have h2 : Tendsto (sideVal w s) (𝓝[<] t) (𝓝 (sideVal w s t)) := h1 ▸ P1311.cd_left w (ix s) t
  exact continuousAt_iff_continuous_left'_right'.2 ⟨h2,(P1675.cadlag_val w s).1 t⟩

/-- **One good sample with marks.** -/
theorem typ_of {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks} {h : ℕ} (S : P1860.Fit x ω) (Q : P1160.Quiet (x.primary.limit ω) u)
    (A : eventuallyAdmissible x.primary ω h u) : Typ (surfaceInput x ω) (mosaicRequests h) u := by
  have F := P2066.facts_of S
  obtain ⟨j,hj⟩ := (show ∀ᶠ j in atTop, finiteMosaicAdmissible (x.primary.finite j ω) (x.primary.scale j) h u from A).exists
  refine ⟨P2135.tree_fine S,fun b n k k' τ h1 h2 => born_side S h1 h2,fun i r e lo hi k hr he b p t hp ht hl s => ?_⟩
  have hlt : lo < hi := by
    refine P2110.chart_bands (k := k) hj ⟨i,r,hr,?_⟩
    cases r <;> cases e <;> cases he <;> simp [MosaicRequest.times]
  cases node_one (F.node_at b) hp
  have hG := (Q lo hi k hlt b _ (F.tree.node b)).1
  rw [← ht, Real.toNNReal_coe] at hG
  refine cont_of ?_
  rcases eq_or_ne t 0 with rfl | h0
  · exact P2066.jmp_zero _ _
  rw [P2066.G_sum _ (pos_iff_ne_zero.2 h0)] at hG
  rcases F.one b t hl with h1 | h1 <;> cases s
  · exact h1
  · rw [h1, zero_add] at hG; exact hG
  · rw [h1, add_zero] at hG; exact hG
  · exact h1

/-- **`P2114.Gap6`.** -/
theorem Gap6_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2114.Gap6 := by
  intro κ Ω _ x hx _ h
  have := P599.Cut.markLaw_sfinite
  have := (P589.surface_core κ x hx).1
  have hS : ∀ᵐ ω ∂x.primary.law, P1860.Fit x ω := (P1860.fit_ae hT hF hx).mono fun _ h => h.1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS,P1160.quiet_ae (P1819.tree_measurable hx) (hS.mono fun ω S => S.sam.fine.good)] with p a1 a2 A
  exact strict_order (typ_of a1 a2 A)

end CriticalFK.P2189
#print axioms CriticalFK.P2189.Gap6_of
#check @CriticalFK.P2189.Gap6_of
