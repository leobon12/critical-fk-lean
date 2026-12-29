import CriticalFK.P461Lift
import MoT.Sk15JoinG
import MoT.ForTestWall
import IGBlueprint.Lib.N47_2FinLawPal
import IGBlueprint.Lib.N9_3FinJoin
import IGBlueprint.Lib.N1_1Curve

/-! P461, part 18: every loop which the trunk meets lies in a piece of the trunk, and the chart of the piece is as in part 14. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal
open QuantumZipper (H Hbar)
open IGBlueprint (pt pole half value Side Sph Curve IsComp halfChord realPt localCoord)
open MoT (Piece IsPiece walls rayCurve RawChain)
namespace CriticalFK.P461
open S05 S44

/-- The trunk time of the clock time `v < 1`. -/
def toTime (v : ℝ) : ℝ≥0 := (v / (1 - v)).toNNReal

theorem toTime_clock {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) : ((toTime v : ℝ)) / (1 + toTime v) = v := by
  have h1 : 0 < 1 - v := by linarith [hv.2]
  rw [toTime, Real.coe_toNNReal _ (div_nonneg hv.1 h1.le)]
  field_simp; ring

theorem toTime_mono {v w : ℝ} (hv : 0 ≤ v) (hvw : v < w) (hw : w < 1) : toTime v < toTime w := by
  refine (Real.toNNReal_lt_toNNReal_iff (div_pos (hv.trans_lt hvw) (by linarith))).2 ?_
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem clock_mem (w : ℝ≥0) : (w : ℝ) / (1 + w) ∈ Ico (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) < 1 + w := by positivity
  exact ⟨by positivity, by rw [div_lt_one h1]; linarith⟩

theorem pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  rfl

section
variable {h : IGBlueprint.HField} (hs : (line h).Simple) (hh : halfChord (line h))
include hs hh

theorem pt_trunk (w : ℝ≥0) : pt (trunkAt h w) = (line h).run ((w : ℝ) / (1 + w)) :=
  pt_value (IGBlueprint.Lib.N47_2FinLaw.run_ne_pole hs hh (clock_mem w))

theorem trunk_toTime {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) : pt (trunkAt h (toTime v)) = (line h).run v := by
  rw [pt_trunk hs hh, toTime_clock hv]

theorem trunk_mem (w : ℝ≥0) : pt (trunkAt h w) ∈ (line h).trace := by
  rw [pt_trunk hs hh]; exact mem_image_of_mem _ (Ico_subset_Icc_self (clock_mem w))

theorem trace_cases {z : ℂ} (hz : pt z ∈ (line h).trace) : ∃ w, trunkAt h w = z := by
  obtain ⟨v, hv, he⟩ := hz
  rcases eq_or_lt_of_le hv.2 with h1 | h1
  · rw [h1] at he
    exact absurd (he.symm.trans hh.2.1) (OnePoint.coe_ne_infty z)
  · exact ⟨toTime v, OnePoint.coe_injective ((trunk_toTime hs hh ⟨hv.1, h1⟩).trans he)⟩

omit hs hh in
theorem ray_real (s : Side) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) : ∃ y : ℝ, (rayCurve s).run v = pt (y : ℂ) := by
  rcases eq_or_lt_of_le hv.1 with h1 | h1
  · exact ⟨0, by rw [← h1, MoT.For.rayCurve_eq]; exact (IGBlueprint.Lib.N14_1.alongRay_start s).trans (by simp)⟩
  · exact MoT.For.ray_run_inner s ⟨h1, hv.2⟩

/-- **The chart of a piece.** The trunk runs along the ray opposite to the side of the piece. -/
theorem chrt_of_piece {s : Side} {p : Piece} (hp : IsPiece half (walls (MoT.sideOf s) fun _ => line h) p) :
    ∃ u, Chrt h (pt ⁻¹' p.U) (localCoord p.F) u s.opp.sign := by
  obtain ⟨hU, hch⟩ := hp
  rw [MoT.Sk15.compl_walls] at hU
  obtain ⟨hin, hrin⟩ := hch s.opp
  obtain ⟨hout, hrout⟩ := hch s
  rw [MoT.Sk15.wall_inner] at hin hrin
  rw [MoT.Sk15.wall_outer] at hout hrout
  set F := p.F with hF
  set τ := s.opp.sign with hτdef
  have hτ : τ = 1 ∨ τ = -1 := by cases s <;> simp [hτdef, Side.opp, Side.sign]
  have hττ : τ * τ = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  have hsτ : s.sign = -τ := by cases s <;> simp [hτdef, Side.opp, Side.sign]
  have hfb := hin.1.1.2.2.1
  have hUsub : p.U ⊆ half \ (line h).trace := by
    obtain ⟨z, -, he⟩ := hU; rw [he]; exact connectedComponentIn_subset _ _
  -- the three kinds of boundary points
  have hray : ∀ x : ℝ, 0 < τ * x → p.u s.opp (τ * x) ∈ Ioo (p.a s.opp) (p.b s.opp) ∧ F (pt x) = (line h).run (p.u s.opp (τ * x)) := fun x hx => by
    obtain ⟨-, -, -, -, -, him, hrun⟩ := hrin
    refine ⟨him ▸ mem_image_of_mem _ hx, ?_⟩
    have := hrun _ hx
    rw [← mul_assoc, hττ, one_mul] at this; exact this
  have hray1 : ∀ x : ℝ, 0 < τ * x → p.u s.opp (τ * x) ∈ Ico (0 : ℝ) 1 := fun x hx =>
    ⟨hrin.1.trans (hray x hx).1.1.le, (hray x hx).1.2.trans_le hrin.2.2.1⟩
  have hoth : ∀ x : ℝ, τ * x ≤ 0 → ∃ y : ℝ, F (pt x) = pt (y : ℂ) := fun x hx => by
    rcases eq_or_lt_of_le hx with h1 | h1
    · have hx0 : x = 0 := by
        have := congrArg (fun y => τ * y) h1; simpa [← mul_assoc, hττ] using this
      obtain ⟨y, hy⟩ := ray_real s (v := p.a s) ⟨hrout.1, hrout.2.1.trans_le hrout.2.2.1⟩
      exact ⟨y, by rw [hx0, ofReal_zero]; exact hout.2.1.trans hy⟩
    · obtain ⟨h0, hab, hb1, -, -, him, hrun⟩ := hrout
      have h2 : 0 < s.sign * x := by rw [hsτ]; linarith
      have h3 : p.u s (s.sign * x) ∈ Ioo (p.a s) (p.b s) := him ▸ mem_image_of_mem _ h2
      obtain ⟨y, hy⟩ := ray_real s (v := p.u s (s.sign * x)) ⟨h0.trans h3.1.le, h3.2.trans_le hb1⟩
      refine ⟨y, ?_⟩
      have h4 := hrun _ h2
      rw [← mul_assoc, hsτ, neg_mul_neg, hττ, one_mul, ← hsτ, hy] at h4; exact h4
  have hreal : ∀ w : ℂ, w.im = 0 → w = (w.re : ℂ) := fun w hw => Complex.ext (by simp) (by simpa using hw)
  have hfin : ∀ w ∈ Hbar, pt (localCoord F w) = F (pt w) := fun w hw => by
    refine pt_value ?_
    show F (pt w) ≠ pole
    rcases eq_or_lt_of_le (show 0 ≤ w.im from hw) with h1 | h1
    · rw [hreal w h1.symm]
      by_cases h2 : 0 < τ * w.re
      · rw [(hray _ h2).2]; exact IGBlueprint.Lib.N47_2FinLaw.run_ne_pole hs hh (hray1 _ h2)
      · obtain ⟨y, hy⟩ := hoth _ (not_lt.1 h2)
        rw [hy]; exact OnePoint.coe_ne_infty _
    · obtain ⟨z, -, hz⟩ := (hUsub (hfb.mapsTo (mem_image_of_mem pt h1))).1
      rw [← hz]; exact OnePoint.coe_ne_infty _
  have hcl : ∀ w ∈ Hbar, pt w ∈ closure half := fun w hw => by
    have h1 : w ∈ closure (H : Set ℂ) := by rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]; exact hw
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h1)
  have hHH : H ⊆ Hbar := QuantumZipper.H_subset_Hbar
  have hFc : ContinuousOn (fun w => F (pt w)) Hbar := hin.1.2.comp OnePoint.continuous_coe.continuousOn hcl
  refine ⟨fun x => toTime (p.u s.opp (τ * x)), ⟨hτ, fun w hw => ?_, fun w hw => ?_, fun w hw v hv he => ?_, ?_, fun x hx hA => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_,
    fun x y hx hy hxy => ?_, ?_, fun x hx => ?_, fun z hz => ?_⟩⟩
  · -- continuity
    have h1 : ContinuousAt value (F (pt w)) := by rw [← hfin w hw]; exact IGBlueprint.Lib.N1_1.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => F (pt w)) h1 (hFc w hw)
  · refine (hin.1.1.2.2.2.2 w (mem_image_of_mem pt hw) ?_).differentiableWithinAt
    rw [← hfin w (hHH hw)]; exact OnePoint.coe_ne_infty _
  · have h1 : F (pt w) = F (pt v) := by rw [← hfin w (hHH hw), ← hfin v (hHH hv), he]
    exact OnePoint.coe_injective (hfb.injOn (mem_image_of_mem pt hw) (mem_image_of_mem pt hv) h1)
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      show pt _ ∈ p.U
      rw [hfin w (hHH hw)]; exact hfb.mapsTo (mem_image_of_mem pt hw)
    · intro hz
      obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hfb.surjOn (show pt z ∈ p.U from hz)
      exact ⟨w, hw, OnePoint.coe_injective ((hfin w (hHH hw)).trans he)⟩
  · have h1 : pt (localCoord F x) ∈ p.U := hA
    rw [hfin x hx.ge, hreal x hx] at h1
    by_cases h2 : 0 < τ * x.re
    · rw [(hray _ h2).2] at h1
      exact (hUsub h1).2 (mem_image_of_mem _ (Ico_subset_Icc_self (hray1 _ h2)))
    · obtain ⟨y, hy⟩ := hoth _ (not_lt.1 h2)
      rw [hy] at h1
      obtain ⟨z, hz, he⟩ := (hUsub h1).1
      rw [OnePoint.coe_injective he] at hz
      have h3 : 0 < ((y : ℝ) : ℂ).im := hz
      simp at h3
  · exact hin.1.1.2.1.1.preimage OnePoint.continuous_coe
  · intro z hz
    obtain ⟨w, hw, he⟩ := (hUsub hz).1
    rw [← OnePoint.coe_injective he]; exact hw
  · exact fun v hv => (hUsub hv).2 (trunk_mem hs hh v)
  · intro N hN hNH hNt ⟨q, hq, hqA⟩ z hz
    obtain ⟨z0, -, he⟩ := hU
    have h1 : pt q ∈ connectedComponentIn (half \ (line h).trace) z0 := he ▸ hqA
    show pt z ∈ p.U
    rw [he, connectedComponentIn_eq h1]
    refine (hN.image pt OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn (mem_image_of_mem pt hq) ?_ (mem_image_of_mem pt hz)
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨mem_image_of_mem pt (hNH hw), fun ht => ?_⟩
    obtain ⟨v, hv⟩ := trace_cases hs hh ht
    exact hNt v (hv ▸ hw)
  · refine OnePoint.coe_injective ?_
    show pt _ = pt _
    rw [hfin _ (show (0 : ℝ) ≤ (x : ℂ).im by simp), (hray x hx).2, trunk_toTime hs hh (hray1 x hx)]
  · exact toTime_mono (hray1 x hx).1 (hrin.2.2.2.2.1 hx hy hxy) (hray1 y hy).2
  · have h1 : ContinuousOn (fun x : ℝ => p.u s.opp (τ * x)) {x | 0 < τ * x} := hrin.2.2.2.1.comp (by fun_prop) fun x hx => hx
    refine continuous_real_toNNReal.comp_continuousOn (h1.div (continuousOn_const.sub h1) fun x hx => ?_)
    have := (hray1 x hx).2; linarith
  · obtain ⟨y, hy⟩ := hoth x hx
    show (value (F (pt x))).im = 0
    rw [hy]; exact ofReal_im y
  · have hne : pt z ≠ F pole := fun he => by
      rw [hout.2.2] at he
      rcases eq_or_lt_of_le hrout.2.2.1 with h1 | h1
      · rw [h1, MoT.For.rayCurve_eq] at he
        exact OnePoint.coe_ne_infty z (he.trans (IGBlueprint.Lib.N14_1.alongRay_finish s))
      · obtain ⟨y, hy⟩ := ray_real s (v := p.b s) ⟨hrout.1.trans hrout.2.1.le, h1⟩
        rw [OnePoint.coe_injective (he.trans hy)] at hz
        simp [QuantumZipper.H] at hz
    obtain ⟨V1, V2, hV1, hV2, hz1, hF2, hd⟩ := t2_separation hne
    have hpole : pole ∈ closure half := by
      have h0 : Tendsto (fun t : ℝ => pt ((t : ℂ) * I)) atTop (𝓝 pole) :=
        IGBlueprint.Lib.N9_3Fin.tendsto_pt_pole_norm.comp (tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_abs_atTop_atTop))
      refine mem_closure_of_tendsto h0 ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact mem_image_of_mem pt (show 0 < ((t : ℂ) * I).im by simpa using ht)
    obtain ⟨O, hO, hpO, hOs⟩ := mem_nhdsWithin.1 ((hin.1.2 pole hpole).tendsto (hV2.mem_nhds hF2))
    have h1 := IGBlueprint.Lib.N9_3Fin.tendsto_pt_pole_norm.eventually (hO.mem_nhds hpO)
    rw [eventually_comap] at h1
    obtain ⟨R, hR⟩ := eventually_atTop.1 h1
    obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 (hV1.preimage OnePoint.continuous_coe) z hz1
    refine ⟨δ, hδ, R, fun w hw hwd => not_lt.1 fun hlt => ?_⟩
    have h2 : F (pt w) ∈ V2 := hOs ⟨hR _ hlt.le w rfl, hcl w hw⟩
    have h3 : pt (localCoord F w) ∈ V1 := hδV hwd
    rw [hfin w hw] at h3
    exact disjoint_left.1 hd h3 h2

end
end CriticalFK.P461
