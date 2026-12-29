import CriticalFK.P1729Turn
import CriticalFK.P1729Ring
import CriticalFK.P1702Plan

/-! P1729: `P1702.Gap2`: the placements are positive from some size on. In the chart of the blue disk the finite central ring is uniformly near the
unit circle with its labels, which turns once; the blue side holds the centre, the red side the point ∞. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1729
open ST1 S03 S48 I01 P1637 P1702 P192

/-- Points of the sphere near the unit circle, read in the plane. -/
theorem plane_near : ∃ δ > 0, ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ s : ST3.Sphere, dist s (OnePoint.some ζ) < δ → s ≠ OnePoint.infty ∧ ‖planeValue s - ζ‖ < 1 := by
  let U : Set (ST3.Sphere × ℂ) := {p | p.1 ≠ OnePoint.infty ∧ ‖planeValue p.1 - p.2‖ < 1}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨s, ζ⟩ ⟨h1, h2⟩
    have h3 : ContinuousAt (fun p : ST3.Sphere × ℂ => ‖planeValue p.1 - p.2‖) (s, ζ) :=
      ((ContinuousAt.comp (f := Prod.fst) (x := (s, ζ)) (planeValue_continuousAt h1) continuousAt_fst).sub continuousAt_snd).norm
    exact (continuousAt_fst.eventually (isOpen_ne.mem_nhds h1)).and (h3.eventually (gt_mem_nhds h2))
  have hK : IsCompact ((fun ζ : ℂ => ((OnePoint.some ζ : ST3.Sphere), ζ)) '' sphere (0:ℂ) 1) :=
    (isCompact_sphere _ _).image (OnePoint.continuous_coe.prodMk continuous_id)
  obtain ⟨δ, hδ, h⟩ := hK.exists_thickening_subset_open hU (by
    rintro _ ⟨ζ, -, rfl⟩
    exact ⟨OnePoint.coe_ne_infty ζ, by change ‖ζ - ζ‖ < 1; simp⟩)
  refine ⟨δ, hδ, fun ζ hζ s hs => ?_⟩
  refine h (a := (s, ζ)) (Metric.mem_thickening_iff.2 ⟨_, ⟨ζ, mem_sphere_zero_iff_norm.2 hζ, rfl⟩, ?_⟩)
  change dist (s, ζ) ((OnePoint.some ζ : ST3.Sphere), ζ) < δ
  rw [Prod.dist_eq, dist_self]
  exact max_lt hs hδ

/-- A point outside of the image of a disc has a distance from it. -/
theorem gap_from (f : S08.SphereClosureMap) {P : ST3.Sphere} (hP : P ∉ range f) : ∃ d > 0, ∀ s ∈ range f, d ≤ dist P s := by
  have h1 : IsOpen (range f)ᶜ := (isCompact_range f.continuous).isClosed.isOpen_compl
  obtain ⟨d, hd, h2⟩ := Metric.isOpen_iff.1 h1 P hP
  exact ⟨d, hd, fun s hs => not_lt.1 fun h => h2 (mem_ball'.2 h) hs⟩

theorem red_pos {z : PalmSample} (h : FiniteGood z) (h1 : (1:ℝ) < palmBlue z) : 0 < palmRed z := by
  by_contra h0
  have h2 := h.window
  unfold centralWindow at h2
  rw [show palmRed z = 0 by omega, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos (by linarith)] at h2
  have h3 := Real.rpow_lt_rpow_of_exponent_lt h1 (show (3 / 4 : ℝ) < 1 by norm_num)
  rw [Real.rpow_one] at h3
  linarith

section ready
variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {x : RawSurfaceData Y} {q : Y → Core Z} {e : Y → Bool → S08.SphereClosureMap} {y : Y}

/-- A placed point of a side, away from the image of the other disc and from the ring, lies in the flags of this side. -/
theorem Ready.on_side (h : Ready Φ x q e y) (s : Bool) {P : ST3.Sphere} (hP : P ∉ range (e y (!s))) : ∀ᶠ j in atTop,
    ∀ (c : P191.CutCode) (e' : TutteSide (representative (x.finiteMarked j y).1.2.1) ≃ RingDart c.2.2.1 c.2.2.2),
      CutDarts (x.finiteMarked j y) (x.primary.finite j y).2.2 c e' →
      (∀ v i b, e' (.inl v) = .inr (i, b) → ∀ p, ∃ m < palmBlue (x.primary.finite j y), |(m : ℝ) - wordRank c.2.1 i true| ≤ 1 ∧
        flagInclusion (representative (x.primary.finite j y).2.1.1.1).1.val v p ∈ (centralPanel (x.primary.finite j y)).slice m (m + 1)) →
      (∀ side, ∃ d, finiteCaller (x.primary.finite j y) (sideAddress side []) = some d ∧ ∀ u a, e' (.inl u) = sideDart c side a →
        ∀ p, flagInclusion (representative (x.primary.finite j y).2.1.1.1).1.val u p ∈ d.disk.cell) →
      ∃ u p, x.primary.placement y j (flagInclusion _ u p) = P ∧ P495.InCodeSide (x := x.finiteMarked j y) (c := c) e' s u := by
  obtain ⟨d, hd, hfar⟩ := gap_from (e y (!s)) hP
  have hw := h.seen.2.2.2.1
  have hrim : ∀ t, rim Φ q e y t ∈ range (e y (!s)) := fun t => by
    have m0 : ∀ s t, (Φ.rooted ((q y).2.2 s) []).label t ∈ closedBall (0 : ℂ) 1 := fun s t =>
      mem_closedBall_zero_iff.2 (P660.label_norm (rooted_regular h.start (h.regular s [])) t).le
    cases s
    · unfold rim
      rw [hw.2.2.2.2 t, ext_apply _ (m0 _ _)]; exact mem_range_self _
    · unfold rim
      rw [ext_apply _ (m0 _ _)]; exact mem_range_self _
  filter_upwards [Ready.ring_near h hd, h.placed.callers d hd (!s) []] with j h1 ⟨c₀, h2, h3⟩ c e' hcut hring hcell
  obtain ⟨⟨u, p⟩, hup⟩ := Quotient.exists_rep ((x.primary.placement y j).symm P)
  have hup' : x.primary.placement y j (flagInclusion (representative (x.primary.finite j y).2.1.1.1).1.val u p) = P :=
    (Homeomorph.symm_apply_eq _).1 hup.symm |>.symm
  refine ⟨u, p, hup', ?_⟩
  obtain ⟨a1, bl, a2⟩ := P495.cut_dart_regions hcut
  have other : ¬ P495.InCodeSide (x := x.finiteMarked j y) (c := c) e' (!s) u := by
    rintro ⟨a, ha⟩
    obtain ⟨d₀, b1, b2⟩ := hcell (!s)
    obtain rfl := Option.some.inj (b1.symm.trans h2)
    obtain ⟨w, hw1, hw2⟩ := h3.2.2.1 _ (b2 u a ha p)
    have hM := P913.view_maps (h.good (!s)) [] []
    have hw3 : S08.closureExtension (e y (!s)) (Φ.view ((q y).2.2 (!s)) [] w) ∈ range (e y (!s)) := by
      rw [ext_apply _ (hM hw1)]; exact mem_range_self _
    have hw4 := hfar _ hw3
    have hw5 : dist (x.primary.placement y j (flagInclusion (representative (x.primary.finite j y).2.1.1.1).1.val u p))
      (S08.closureExtension (e y (!s)) (Φ.view ((q y).2.2 (!s)) [] w)) < d := hw2
    rw [hup'] at hw5
    linarith
  have ring : P84.comp (representative (x.finiteMarked j y).1.2.1) u ≠ (x.finiteMarked j y).2.1 := fun hc => by
    obtain ⟨⟨i, b⟩, he⟩ := (a1 u).1 hc
    obtain ⟨m, m1, -, m2⟩ := hring u i b he p
    have h4 := h1 m m1 _ m2
    rw [hup'] at h4
    exact absurd h4 (not_lt.2 (hfar _ (hrim _)))
  rcases a2.cover u with h4 | h4 | h4
  · cases s
    · exact h4
    · exact absurd h4 other
  · cases s
    · exact absurd h4 other
    · exact h4
  · exact absurd h4 ring

theorem Ready.positive (h : Ready Φ x q e y) : ∀ᶠ j in atTop, S09.PositivePlacement (x.finiteMarked j y).1 (x.primary.placement y j) := by
  obtain ⟨g, hg, hgw⟩ := id h.upright
  have hw := h.seen.2.2.2.1
  have hreg := Ready.rooted h
  have hx : ‖(Φ.rooted ((q y).2.2 false) []).1.2‖ = 1 := mem_sphere_zero_iff_norm.1 hreg.1
  obtain ⟨l, lc, l0, l1, -, -, hl⟩ := P481.label_clock hreg.2.1 hx
  have hn : ∀ t, ‖(Φ.rooted ((q y).2.2 false) []).label t‖ = 1 := P660.label_norm hreg
  have hrim : ∀ t, rim Φ q e y t = g (OnePoint.some ((Φ.rooted ((q y).2.2 false) []).label t)) := fun t => by
    unfold rim; rw [ext_apply _ (mem_closedBall_zero_iff.2 (hn t).le), hgw]
  obtain ⟨δ, hδ, hplane⟩ := plane_near
  obtain ⟨δ', hδ', hmod⟩ := P660.uniform (f := g.symm) hδ
  obtain ⟨β, hβ, hr⟩ := Ready.rim_modulus h (half_pos hδ')
  have hin : g (OnePoint.some 0) ∉ range (e y (!false)) := by
    rintro ⟨v, hv⟩
    have h0 : (0:ℂ) ∈ closedBall (0:ℂ) 1 := by simp
    have h1 : e y false ⟨0, h0⟩ ∈ range (e y false) ∩ range (e y true) := ⟨mem_range_self _, v, by rw [hgw]; exact hv⟩
    rw [hw.2.2.2.1] at h1
    obtain ⟨w, hw1, hw2⟩ := h1
    rw [ext_apply _ (sphere_subset_closedBall hw1)] at hw2
    have h2 := congrArg Subtype.val (hw.1 hw2)
    change w = 0 at h2
    rw [h2] at hw1; simp at hw1
  have hout : g OnePoint.infty ∉ range (e y (!true)) := by
    rintro ⟨v, hv⟩
    change e y false v = _ at hv
    rw [hgw] at hv
    exact OnePoint.coe_ne_infty _ (g.injective hv)
  have hsmall : ∀ᶠ j in atTop, 3 / (palmBlue (x.primary.finite j y) : ℝ) < β := by
    have h1 := (Ready.blue_large h).eventually_gt_atTop (3 / β)
    filter_upwards [h1] with j hj
    have h2 : (0:ℝ) < palmBlue (x.primary.finite j y) := lt_trans (by positivity) hj
    rw [div_lt_iff₀ hβ] at hj
    rw [div_lt_iff₀ h2]; linarith
  filter_upwards [Ready.on_side h false hin, Ready.on_side h true hout, Ready.ring_near h (half_pos hδ'), hsmall,
    (Ready.blue_large h).eventually_gt_atTop 1] with j j1 j2 j3 j4 j5
  obtain ⟨c, e', hcut, hc, hring, hcell⟩ := cut_data (h.finite j)
  have hk : c.1.1 = palmBlue (x.primary.finite j y) := by rw [hc]
  have hl' : c.1.2 = palmRed (x.primary.finite j y) := by rw [hc]
  have hK : (0:ℝ) < palmBlue (x.primary.finite j y) := by linarith
  refine positive_at (x := x.finiteMarked j y) hcut (hk ▸ (h.finite j).blue) (hl' ▸ red_pos (h.finite j) j5) (x.primary.placement y j) g hg.symm
    (P660.label_shift (Φ.rooted ((q y).2.2 false) [])) hx lc l0 l1 hl (fun v i b hv p τ hτ => ?_) (j1 c e' hcut hring hcell) (j2 c e' hcut hring hcell)
  obtain ⟨m, m1, m2, m3⟩ := hring v i b hv p
  have h1 := j3 m m1 _ m3
  have hkr : (c.1.1 : ℝ) = palmBlue (x.primary.finite j y) := congrArg Nat.cast hk
  rw [hkr] at hτ
  have h2 : |(m:ℝ) / palmBlue (x.primary.finite j y) - τ| < β := by
    refine lt_of_le_of_lt ?_ j4
    have h3 : |(m:ℝ) / palmBlue (x.primary.finite j y) - (wordRank c.2.1 i true : ℝ) / palmBlue (x.primary.finite j y)| ≤
        1 / palmBlue (x.primary.finite j y) := by
      rw [← sub_div, abs_div, abs_of_pos hK]; exact div_le_div_of_nonneg_right m2 hK.le
    have h4 := abs_sub_le ((m:ℝ) / palmBlue (x.primary.finite j y)) ((wordRank c.2.1 i true : ℝ) / palmBlue (x.primary.finite j y)) τ
    rw [abs_sub_comm ((wordRank c.2.1 i true : ℝ) / palmBlue (x.primary.finite j y)) τ] at h4
    have h5 : 3 / (palmBlue (x.primary.finite j y) : ℝ) = 1 / palmBlue (x.primary.finite j y) + 2 / palmBlue (x.primary.finite j y) := by
      rw [← add_div]; norm_num
    linarith
  have h3 := (dist_triangle _ _ _).trans_lt (add_lt_add h1 (hr _ _ h2))
  rw [add_halves, hrim] at h3
  have h4 := hmod _ _ h3
  rw [g.symm_apply_apply] at h4
  exact hplane _ (hn τ) _ h4

end ready

/-- **The target.** -/
theorem Gap2_of : CriticalFK.P1702.Gap2 := fun _ _ _ _ _ _ _ _ _ _ _ _ h => Ready.positive h

end CriticalFK.P1729
#print axioms CriticalFK.P1729.Gap2_of
