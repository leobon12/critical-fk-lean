import CriticalFK.P1202Sample

/-! P1202: mean and variance on the side of a wall with the pole, read at the direct parent. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1202
open S10 P202 P209 P801 P1086 P1140

/-- A function which is locally constant near the support of a test is integrable against it. -/
theorem integrable_locConst {f : ℂ → ℝ} {φ : PlaneTest}
    (h : ∀ z ∈ tsupport (φ : ℂ → ℝ), ∀ᶠ w in 𝓝 z, f w = f z) :
    Integrable fun z => f z * φ z := by
  refine Continuous.integrable_of_hasCompactSupport ?_ φ.hasCompactSupport.mul_left
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
  · have h1 : ContinuousAt f z := continuousAt_const.congr ((h z hz).mono fun w hw => hw.symm)
    exact h1.mul φ.continuous.continuousAt
  · have h1 : (fun w => f w * φ w) =ᶠ[𝓝 z] fun _ => 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hz).mono fun w hw => by
        show f w * φ w = 0
        rw [hw]; simp
    exact continuousAt_const.congr h1.symm

namespace Good
variable {p : Bool} {ω : WallSample} (H : Good p ω)
include H
variable {W P : Wall} {s t : Side} (h : Par ω.2 W s P t)
include h

/-- The mean at a point of the support of a test: far side or sibling. -/
theorem point_cases {z : ℂ} (hz : pt z ∈ hol ω.2 W s) :
    (pt z ∈ P.side t.opp ∧
      layerMean (sideWindow W s) (carpetLayer (ω, W) s) z =
        P.datum t.opp - (P.datum t - W.datum s) ∧
      layerMean (sideWindow P t) (carpetLayer (ω, P) t) z = 0) ∨
    (pt z ∉ P.side t.opp ∧
      layerMean (sideWindow W s) (carpetLayer (ω, W) s) z =
        layerMean (sideWindow P t) (carpetLayer (ω, P) t) z - (P.datum t - W.datum s)) := by
  have hW := h.child.1
  rw [H.hol_outer h] at hz
  rcases hz with hz | ⟨V, u, h1, h2, h3, hz⟩
  · refine Or.inl ⟨hz, ?_, ?_⟩
    · rw [H.mean_child hW (h.parent_child H.valid H.noPole)
        (subset_union_left.trans (h.parent_sub H.valid H.noPole)) hz, (H.gap h).2 P h.occ,
        H.self_mean h.occ]
    · refine layerMean_of_notMem fun n hn => ?_
      have h1 := cell_le' _ _ _ hn
      change z ∈ points (sideWindow P t) at h1
      rw [points_sideWindow (H.val h.occ)] at h1
      exact (sides (H.val h.occ) t).disj.le_bot ⟨h1, hz⟩
  · refine Or.inr ⟨fun hz' => (sides (H.val h.occ) t).disj.le_bot ⟨h2 hz, hz'⟩, ?_⟩
    obtain ⟨h7, h8⟩ := h.sibling_child H.valid H.noPole h1 h2 h3
    rw [H.mean_child hW h7 h8 hz, H.mean_child h.occ h1 h2 hz, (H.gap h).2 V h1.1]

theorem locConst {z : ℂ} (hz : pt z ∈ hol ω.2 W s) :
    ∀ᶠ w in 𝓝 z, layerMean (sideWindow P t) (carpetLayer (ω, P) t) w =
      layerMean (sideWindow P t) (carpetLayer (ω, P) t) z := by
  have hW := h.child.1
  rcases (H.hol_outer h) ▸ hz with hz | ⟨V, u, h1, h2, h3, hz⟩
  · have ho : IsOpen (pt ⁻¹' P.side t.opp) :=
      (side_open (H.val h.occ) _).preimage OnePoint.continuous_coe
    have hzero : ∀ w ∈ pt ⁻¹' P.side t.opp,
        layerMean (sideWindow P t) (carpetLayer (ω, P) t) w = 0 := by
      intro w hw
      refine layerMean_of_notMem fun n hn => ?_
      have h1 := cell_le' _ _ _ hn
      change w ∈ points (sideWindow P t) at h1
      rw [points_sideWindow (H.val h.occ)] at h1
      exact (sides (H.val h.occ) t).disj.le_bot ⟨h1, hw⟩
    filter_upwards [ho.mem_nhds hz] with w hw
    rw [hzero w hw, hzero z hz]
  · have ho : IsOpen (pt ⁻¹' V.side u) :=
      (side_open (H.val h1.1) _).preimage OnePoint.continuous_coe
    filter_upwards [ho.mem_nhds hz] with w hw
    rw [H.mean_child h.occ h1 h2 hw, H.mean_child h.occ h1 h2 hz]

/-- **The mean.** -/
theorem mean_eq {φ : PlaneTest} (hφ : ∀ z ∈ tsupport (φ : ℂ → ℝ), pt z ∈ hol ω.2 W s) :
    ∫ z, layerMean (sideWindow W s) (carpetLayer (ω, W) s) z * φ z =
      (∫ z, layerMean (sideWindow P t) (carpetLayer (ω, P) t) z * φ z) +
        P.datum t.opp * (∫ z in points (sideWindow P t.opp), φ z) -
        (P.datum t - W.datum s) * mass φ := by
  have hφi : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hm : MeasurableSet (points (sideWindow P t.opp)) := (sideWindow P t.opp).isOpen.measurableSet
  have i1 : Integrable fun z => layerMean (sideWindow P t) (carpetLayer (ω, P) t) z * φ z :=
    integrable_locConst fun z hz => H.locConst h (hφ z hz)
  have i2 : Integrable fun z => P.datum t.opp * (points (sideWindow P t.opp)).indicator φ z :=
    (hφi.indicator hm).const_mul _
  have i3 : Integrable fun z => (P.datum t - W.datum s) * φ z := hφi.const_mul _
  have hmass : mass φ = ∫ z, φ z := rfl
  have i4 : Integrable fun z => layerMean (sideWindow P t) (carpetLayer (ω, P) t) z * φ z +
      P.datum t.opp * (points (sideWindow P t.opp)).indicator φ z := i1.add i2
  rw [← integral_indicator hm, hmass, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i1 i2, ← integral_sub i4 i3]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show layerMean (sideWindow W s) (carpetLayer (ω, W) s) z * φ z =
    layerMean (sideWindow P t) (carpetLayer (ω, P) t) z * φ z +
      P.datum t.opp * (points (sideWindow P t.opp)).indicator φ z - (P.datum t - W.datum s) * φ z
  by_cases hz : φ z = 0
  · simp [hz, indicator]
  · have h1 := hφ z (subset_tsupport _ hz)
    rcases H.point_cases h h1 with ⟨h2, h3, h4⟩ | ⟨h2, h3⟩
    · rw [h3, h4, indicator_of_mem (by rw [points_sideWindow (H.val h.occ)]; exact h2)]; ring
    · rw [h3, indicator_of_notMem (by rw [points_sideWindow (H.val h.occ)]; exact h2)]; ring

/-- **The variance.** -/
theorem var_eq {φ : PlaneTest} (hφ : ∀ z ∈ tsupport (φ : ℂ → ℝ), pt z ∈ hol ω.2 W s) :
    greenCov (points (sideWindow W s) \ (carpetLayer (ω, W) s).trace) φ φ =
      greenCov (points (sideWindow P t) \ (carpetLayer (ω, P) t).trace) φ φ +
        greenCov (points (sideWindow P t.opp)) φ φ := by
  have hW := h.child.1
  have hc : Continuous pt := OnePoint.continuous_coe
  have hPv := H.val h.occ
  rw [H.off_eq hW, H.off_eq h.occ, H.hol_outer h, H.hol_inner h, preimage_union, preimage_union,
    points_sideWindow hPv]
  have h1 := h.parent_sub H.valid H.noPole
  have hsub : ∀ {A : Set Sph}, A ⊆ W.side s → pt ⁻¹' A ⊆ points (sideWindow W s) := fun hA => by
    rw [points_sideWindow (H.val hW)]; exact preimage_mono hA
  refine green_exchange (sideWindow_adm (H.val hW) s)
    ((side_open hPv _).preimage hc) ((H.sib_open).preimage hc) ((side_open (H.val hW) _).preimage hc)
    (((sides hPv t).disj.symm.mono_right sib_sub).preimage pt) ((H.sib_inner h).preimage pt)
    (hsub (subset_union_left.trans h1)) (hsub ?_) ?_ ?_
  · rintro z ⟨V, u, h1, h2, h3, hz⟩
    exact (h.sibling_child H.valid H.noPole h1 h2 h3).2 hz
  · intro z hz
    have := hφ z hz
    rwa [H.hol_outer h] at this
  · exact ((sides hPv t).disj.symm.mono_right (h.inner_sub H.valid H.noPole)).preimage pt

end Good
end CriticalFK.P1202
