import CriticalFK.P210FinA
import CriticalFK.P210Bar

/-! P210 (Lemma 6.5): the bases of the nodes are intervals of the boundary, which decrease along a
chain; a region with a small base whose curve stays in a disk lies in the disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

variable {z : Cvs} {c : Curve} {p : Pocket}

theorem continuous_exh : Continuous exh :=
  N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)

theorem shore_param (τ : Side) : sideShore τ = exh '' {r | τ.sign * r ≤ 0} ∪ {pt 0} := by
  ext w
  constructor
  · intro hw
    by_cases h0 : w = pt 0
    · exact Or.inr h0
    · obtain ⟨r, rfl⟩ := exists_exh (shore_subset _ hw) (shore_half hw) h0
      exact Or.inl ⟨r, exh_shore.1 hw, rfl⟩
  · rintro (⟨r, hr, rfl⟩ | rfl)
    · exact exh_shore.2 hr
    · exact shore_real (s := τ) (x := 0) (by simp)

theorem shore_minus (τ : Side) {e : Sph} (he : e = pt 0 ∨ e = pole) : IsPreconnected (sideShore τ \ {e}) := by
  refine (N5_3.side_ray_preconnected τ).subset_closure (fun w hw => ⟨subset_closure hw, ?_⟩) sdiff_subset
  obtain ⟨x, hx, rfl⟩ := hw
  have hx' : 0 < τ.sign * x := hx
  rcases he with rfl | rfl
  · intro h
    have h1 : (x : ℂ) = 0 := OnePoint.coe_injective h
    rw [Complex.ofReal_eq_zero.1 h1] at hx'; simp at hx'
  · exact OnePoint.coe_ne_infty _

/-- The image of a shore on the boundary is an interval between the images of the ends. -/
theorem shore_interval {F : SphereMap} (hF : Cht F) {τ : Side} (hr : ∀ w ∈ sideShore τ, F w ∉ half) (h0 : ∀ w ∈ sideShore τ, F w ≠ pt 0) :
    ∃ a b : ℝ, a < b ∧ F '' sideShore τ = exh '' Icc a b ∧ ({F (pt 0), F pole} : Set Sph) = {exh a, exh b} := by
  have m0 : pt 0 ∈ sideShore τ := shore_real (s := τ) (x := 0) (by simp)
  have m1 : pole ∈ sideShore τ := shore_pole τ
  have hne : pt 0 ≠ pole := OnePoint.coe_ne_infty _
  have hFc : ContinuousOn F (sideShore τ) := hF.cont.mono (shore_subset τ)
  have hcomp : IsCompact (F '' sideShore τ) := isClosed_closure.isCompact.image_of_continuousOn hFc
  have hsub : F '' sideShore τ ⊆ range exh := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨r, e⟩ := exists_exh (hF.maps_cl (shore_subset τ hw)) (hr w hw) (h0 w hw)
    exact ⟨r, e.symm⟩
  set θ : Sph → ℝ := fun w => (value (exchange w)).re with hθ
  have hθe : ∀ r, θ (exh r) = r := fun r => by
    show (value (exchange (exchange (realPt r)))).re = r
    rw [N3_2.exchange_exchange]; rfl
  have hθc : ContinuousOn θ (range exh) := by
    rintro _ ⟨r, rfl⟩
    have h1 : ContinuousAt value (exchange (exh r)) := by
      rw [show exchange (exh r) = pt (r : ℂ) from N3_2.exchange_exchange _]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact (Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := exchange) (g := value) h1 N17_2Rev.continuous_exchange.continuousAt)).continuousWithinAt
  set J : Set ℝ := θ '' (F '' sideShore τ) with hJ
  have hJc : IsCompact J := hcomp.image_of_continuousOn (hθc.mono hsub)
  have hback : ∀ S ⊆ F '' sideShore τ, exh '' (θ '' S) = S := fun S hS => by
    rw [image_image]
    refine (image_congr fun w hw => ?_).trans (image_id' S)
    obtain ⟨r, rfl⟩ := hsub (hS hw)
    show exh (θ (exh r)) = _; rw [hθe]
  have hJp : IsPreconnected J := (((N5_3.side_ray_preconnected τ).closure.image _ hFc).image _ (hθc.mono hsub))
  have hcut : ∀ e, (e = pt 0 ∨ e = pole) → IsPreconnected (J \ {θ (F e)}) := fun e he => by
    have he' : e ∈ sideShore τ := by rcases he with rfl | rfl <;> assumption
    have e1 : J \ {θ (F e)} = θ '' (F '' (sideShore τ \ {e})) := by
      ext r
      constructor
      · rintro ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, hne⟩
        exact ⟨_, ⟨w, ⟨hw, fun h => hne (by rw [mem_singleton_iff.1 h]; rfl)⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        refine ⟨⟨_, ⟨w, hw.1, rfl⟩, rfl⟩, fun h => hw.2 ?_⟩
        have h1 : θ (F w) = θ (F e) := h
        obtain ⟨r, er⟩ := hsub ⟨w, hw.1, rfl⟩
        obtain ⟨r', er'⟩ := hsub ⟨e, he', rfl⟩
        rw [← er, ← er', hθe, hθe] at h1
        exact hF.inj (shore_subset τ hw.1) (shore_subset τ he') (by rw [← er, ← er', h1])
    rw [e1]
    exact ((shore_minus τ he).image _ (hFc.mono sdiff_subset)).image _ (hθc.mono ((image_mono sdiff_subset).trans hsub))
  have hJn : J.Nonempty := ⟨_, _, ⟨_, m0, rfl⟩, rfl⟩
  have hJI : J = Icc (sInf J) (sSup J) := by
    refine Subset.antisymm (fun r hr => ⟨csInf_le hJc.bddBelow hr, le_csSup hJc.bddAbove hr⟩) ?_
    exact hJp.ordConnected.out (hJc.sInf_mem hJn) (hJc.sSup_mem hJn)
  have hend : ∀ e, (e = pt 0 ∨ e = pole) → θ (F e) = sInf J ∨ θ (F e) = sSup J := fun e he => by
    have he' : e ∈ sideShore τ := by rcases he with rfl | rfl <;> assumption
    have hq : θ (F e) ∈ J := ⟨_, ⟨e, he', rfl⟩, rfl⟩
    by_contra hcon
    push Not at hcon
    have h1 := (hcut e he).ordConnected.out ⟨hJc.sInf_mem hJn, fun h => hcon.1 h.symm⟩ ⟨hJc.sSup_mem hJn, fun h => hcon.2 h.symm⟩
      (hJI ▸ hq : θ (F e) ∈ Icc _ _)
    exact h1.2 rfl
  have hfe : ∀ e ∈ sideShore τ, exh (θ (F e)) = F e := fun e he => by
    obtain ⟨r, er⟩ := hsub ⟨e, he, rfl⟩
    rw [← er, hθe]
  have hdiff : θ (F (pt 0)) ≠ θ (F pole) := fun h => hne (hF.inj (shore_subset τ m0) (shore_subset τ m1) (by rw [← hfe _ m0, ← hfe _ m1, h]))
  have hle : sInf J ≤ sSup J := csInf_le_csSup hJn hJc.bddBelow hJc.bddAbove
  refine ⟨sInf J, sSup J, lt_of_le_of_ne hle fun h => ?_, by rw [← hJI, hJ, hback _ Subset.rfl], ?_⟩
  · rcases hend _ (Or.inl rfl) with h1 | h1 <;> rcases hend _ (Or.inr rfl) with h2 | h2 <;> exact hdiff (by rw [h1, h2]; try simp [h])
  · rcases hend _ (Or.inl rfl) with h1 | h1 <;> rcases hend _ (Or.inr rfl) with h2 | h2
    · exact absurd (h1.trans h2.symm) hdiff
    · rw [← hfe _ m0, ← hfe _ m1, h1, h2]
    · rw [← hfe _ m0, ← hfe _ m1, h1, h2, pair_comm]
    · exact absurd (h1.trans h2.symm) hdiff

/-- **A region with base and curve in a disk lies in the closed disk.** -/
theorem region_ball (hp : p.ofChord c) {F : SphereMap} (hF : Cht F) {a : ℂ} {r : ℝ}
    (hb : ∀ w ∈ p.base, F w ∈ pt '' Metric.ball a r) (ht : ∀ w ∈ c.trace, F w ∈ pt '' Metric.ball a r) :
    F '' closure (onSphere p.dom) ⊆ pt '' Metric.closedBall a r := by
  have hdh : onSphere p.dom ⊆ half := fun w hw => (N6_6Region.dom_in hp hw).1
  have hcomp : IsCompact (F '' closure (onSphere p.dom)) := isClosed_closure.isCompact.image_of_continuousOn (hF.cont.mono (closure_mono hdh))
  have hcase : ∀ w ∈ closure (onSphere p.dom), w ∈ onSphere p.dom ∨ F w ∈ pt '' Metric.ball a r := fun w hw => by
    rcases N6_6Region.closed_cases hp hw with h | h | ⟨t, ht', rfl⟩
    · exact Or.inl h
    · exact Or.inr (hb w h)
    · exact Or.inr (ht _ (N9_8.run_mem_trace c t))
  have hrange : F '' closure (onSphere p.dom) ⊆ range pt := by
    rintro _ ⟨w, hw, rfl⟩
    rcases hcase w hw with h | ⟨v, -, e⟩
    · obtain ⟨v, -, e⟩ := hF.maps (hdh h); exact ⟨v, e⟩
    · exact ⟨v, e⟩
  set W : Set ℂ := pt ⁻¹' (F '' onSphere p.dom) with hW
  have hreg : F '' onSphere p.dom = pt '' W := by
    rw [hW, image_preimage_eq_inter_range]; exact (inter_eq_left.2 ((image_mono subset_closure).trans hrange)).symm
  have hWo : IsOpen W := by
    have h1 : W = localCoord F '' points p.dom := by
      ext v
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, e⟩
        have hu' : u ∈ H := pt_half.1 (hdh ⟨u, hu, rfl⟩)
        exact ⟨u, hu, OnePoint.coe_injective ((hF.at_pt hu').1.trans e)⟩
      · rintro ⟨u, hu, rfl⟩
        have hu' : u ∈ H := pt_half.1 (hdh ⟨u, hu, rfl⟩)
        exact ⟨pt u, ⟨u, hu, rfl⟩, ((hF.at_pt hu').1).symm⟩
    have h2 : points p.dom ⊆ H := fun u hu => pt_half.1 (hdh ⟨u, hu, rfl⟩)
    rw [h1]
    exact SmallGammaGeodesics.CC.isOpen_image_conf p.dom.isOpen (hF.hol.mono h2) (hF.coord_inj.mono h2)
  have hcomp' : IsCompact (pt ⁻¹' (F '' closure (onSphere p.dom))) := OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hcomp hrange
  have hWsub : W ⊆ pt ⁻¹' (F '' closure (onSphere p.dom)) := preimage_mono (image_mono subset_closure)
  have hWb : Bornology.IsBounded W := hcomp'.isBounded.subset hWsub
  have hWcl : closure W ⊆ pt ⁻¹' (F '' closure (onSphere p.dom)) := closure_minimal hWsub hcomp'.isClosed
  have hfr : ∀ v ∈ frontier W, ‖v - a‖ ≤ r := fun v hv => by
    rw [hWo.frontier_eq] at hv
    obtain ⟨w, hw, e⟩ := hWcl hv.1
    rcases hcase w hw with h | ⟨u, hu, e'⟩
    · exact absurd (show v ∈ W from ⟨w, h, e⟩) hv.2
    · have : u = v := OnePoint.coe_injective (e'.trans e)
      rw [← this]; exact (mem_ball_iff_norm.1 hu).le
  have hin : ∀ v ∈ closure W, ‖v - a‖ ≤ r := fun v hv =>
    Complex.norm_le_of_forall_mem_frontier_norm_le hWb ((differentiable_id.sub_const a).diffContOnCl) hfr hv
  rintro _ ⟨w, hw, rfl⟩
  rcases hcase w hw with h | h
  · obtain ⟨v, hv⟩ := hrange ⟨w, hw, rfl⟩
    refine ⟨v, mem_closedBall_iff_norm.2 (hin v (subset_closure ?_)), hv⟩
    exact ⟨w, h, hv.symm⟩
  · exact image_mono Metric.ball_subset_closedBall h

end CriticalFK.P210
