import CriticalFK.P434Agree
import CriticalFK.P434Univ

/-! P434, part 13: the piece on the left. When the curves agree in a large ball and the limit curve does not touch the left ray, the piece of the
curve which contains `z` is on the left, and its normalized chart is close to the one of the limit curve. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric

namespace CriticalFK.P434

open IGBlueprint IGBlueprint.Lib MoT

local notation "Hb" => QuantumZipper.Hbar

variable {r ρ : ℝ} {c d : Curve} {q p : Pocket} {z : ℂ}

theorem pt_mem_of {w : ℂ} (hw : w ∈ Hb) : pt w ∈ closure half := N4_5.pt_mem_closure_half hw

/-- The chart is finite off infinity, if its last point is infinity. -/
theorem chart_finite (hq : q.ofChord c) (hl : c.run q.last = pole) {w : ℂ} (hw : w ∈ Hb) : q.chart (pt w) ≠ pole := fun h => by
  have h1 := hq.2.2.2.2.1.2 (pt_mem_of hw) N4_5.pole_mem_closure_half (h.trans (hq.2.2.2.2.1.1.2.2.trans hl).symm)
  exact OnePoint.coe_ne_infty w h1

theorem coord_cont (hq : q.ofChord c) (hl : c.run q.last = pole) : ContinuousOn (localCoord q.chart) Hb := fun _ hw =>
  ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w : ℂ => q.chart (pt w)) (N4_5.continuousAt_value (chart_finite hq hl hw))
    ((hq.2.2.2.2.1.1.1.2 _ (pt_mem_of hw)).comp OnePoint.continuous_coe.continuousWithinAt fun _ hv => pt_mem_of hv)

theorem chart_real (hq : q.ofChord c) (hs : q.side = .left) (x : ℝ) :
    (0 ≤ x → q.chart (realPt x) ∈ c.trace) ∧ (x < 0 → q.chart (realPt x) ∈ Side.left.physicalRay) := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rcases hx.eq_or_lt with rfl | hx
    · have : q.chart (realPt 0) = c.run q.first := hq.2.2.2.2.1.1.2.1
      rw [this]; exact N9_8.run_mem_trace c _
    · have h1 : q.chart (realPt x) ∈ bank q.chart q.side.opp := mem_image_of_mem _ ⟨x, by rw [hs]; show 0 < (1 : ℝ) * x; linarith, rfl⟩
      rw [hq.2.2.2.2.2.2.2.1] at h1
      exact N9_8.openTrace_part_subset c _ _ h1
  · have h1 : q.chart (realPt x) ∈ q.base := mem_image_of_mem _ ⟨x, by rw [hs]; show 0 < (-1 : ℝ) * x; linarith, rfl⟩
    have := hq.2.2.2.2.2.1 h1
    rwa [hs] at this

/-- The two pockets of `z` and what is used of them. -/
structure Two (r ρ : ℝ) (c d : Curve) (z : ℂ) (q p : Pocket) : Prop where
  hc : N5_3Fin.Good c
  hd : N5_3Fin.Good d
  mq : Marked c z q
  mp : Marked d z p
  side : q.side = .left
  first : q.first = 0
  last : q.last = 1
  miss : Disjoint c.trace Side.left.physicalRay
  one : 1 < ρ
  small : ∀ w ∈ Hb ∩ closedBall 0 ρ, q.chart (pt w) ∈ pt '' ball (0 : ℂ) r
  agree : Agree r c d

namespace Two

variable (h : Two r ρ c d z q p)
include h

theorem run_last : c.run q.last = pole := by rw [h.last]; exact h.hc.2.2.1

theorem small' {w : ℂ} (hw : w ∈ Hb ∩ ball 0 ρ) : q.chart (pt w) ∈ pt '' ball (0 : ℂ) r := h.small w ⟨hw.1, ball_subset_closedBall hw.2⟩

theorem inside {w : ℂ} (hw : w ∈ H ∩ ball 0 ρ) : q.chart (pt w) ∈ onSphere p.dom := by
  have hsub : (fun w : ℂ => q.chart (pt w)) '' (H ∩ ball 0 ρ) ⊆ half \ d.trace := by
    rintro _ ⟨v, hv, rfl⟩
    have h1 : q.chart (pt v) ∈ onSphere q.dom := dom_mem h.mq.1 hv.1
    have h2 := N6_6Region.dom_in h.mq.1 h1
    exact ⟨h2.1, fun h3 => h2.2 ((h.agree.trace_iff (h.small' ⟨le_of_lt (show 0 < v.im from hv.1), hv.2⟩)).2 h3)⟩
  have hconn : IsPreconnected ((fun w : ℂ => q.chart (pt w)) '' (H ∩ ball 0 ρ)) := by
    refine ((N27_1Fin.convex_H.inter (convex_ball 0 ρ)).isPreconnected).image _ ?_
    exact h.mq.1.2.2.2.2.1.1.1.2.comp OnePoint.continuous_coe.continuousOn fun v hv => subset_closure (mem_image_of_mem pt hv.1)
  obtain ⟨w₀, h0, h0', h0z⟩ := h.mq.2
  obtain ⟨w₁, h1, -, h1z⟩ := h.mp.2
  have hz0 : pt z ∈ (fun w : ℂ => q.chart (pt w)) '' (H ∩ ball 0 ρ) :=
    ⟨w₀, ⟨h0, by rw [mem_ball_zero_iff, h0']; exact h.one⟩, h0z⟩
  have hz1 : pt z ∈ onSphere p.dom := h1z ▸ dom_mem h.mp.1 h1
  have hcomp : onSphere p.dom = connectedComponentIn (half \ d.trace) (pt z) := by
    obtain ⟨x, hx, e⟩ := (P289.piece_of_pocket h.hd h.mp.1).choose_spec.1.1
    rw [(P289.piece_of_pocket h.hd h.mp.1).choose_spec.2.1, S12E1.half_walls] at e
    rw [e] at hz1 ⊢
    exact connectedComponentIn_eq hz1
  rw [hcomp]
  exact hconn.subset_connectedComponentIn hz0 hsub (mem_image_of_mem _ hw)

theorem inside' {w : ℂ} (hw : w ∈ Hb ∩ ball 0 ρ) : q.chart (pt w) ∈ closure (onSphere p.dom) := by
  have h1 : w ∈ closure (H ∩ ball (0 : ℂ) ρ) := by
    have := S03A4.closure_half (x₀ := 0) (ρ := ρ)
    rw [Complex.ofReal_zero] at this
    exact this hw
  have h2 : ContinuousWithinAt (fun w : ℂ => q.chart (pt w)) (H ∩ ball 0 ρ) w :=
    ((h.mq.1.2.2.2.2.1.1.1.2 _ (pt_mem_of hw.1)).comp OnePoint.continuous_coe.continuousWithinAt
      fun v hv => subset_closure (mem_image_of_mem pt hv.1))
  exact h2.mem_closure h1 fun v hv => h.inside hv

/-- The real points of the half-disk are not in the open pocket. -/
theorem outside {x : ℝ} (hx : (x : ℂ) ∈ ball (0 : ℂ) ρ) : q.chart (realPt x) ∉ onSphere p.dom := fun hn => by
  have h1 := N6_6Region.dom_in h.mp.1 hn
  rcases le_or_gt 0 x with h2 | h2
  · have h3 := (chart_real h.mq.1 h.side x).1 h2
    exact h1.2 ((h.agree.trace_iff (h.small' ⟨le_of_eq (Complex.ofReal_im x).symm, hx⟩)).1 h3)
  · obtain ⟨y, -, e⟩ := (chart_real h.mq.1 h.side x).2 h2
    rw [← e] at h1
    obtain ⟨v, hv, ev⟩ := h1.1
    have hv' : 0 < v.im := hv
    rw [OnePoint.coe_injective (show pt v = pt (y : ℂ) from ev), Complex.ofReal_im] at hv'
    exact lt_irrefl _ hv'

/-- A point of the left ray in the ball is not on the second curve. -/
theorem miss' {x : Sph} (hx : x ∈ Side.left.physicalRay) (hr : x ∈ pt '' ball (0 : ℂ) r) : x ∉ d.trace := fun hd =>
  disjoint_left.1 h.miss ((h.agree.trace_iff hr).2 hd) hx

theorem side_left : p.side = .left := by
  have hx : ((-(1 / 2) : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, Complex.norm_real]
    have := h.one
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]; linarith
  have hxb : ((-(1 / 2) : ℝ) : ℂ) ∈ Hb ∩ ball (0 : ℂ) ρ := ⟨le_of_eq (Complex.ofReal_im _).symm, hx⟩
  have h1 := (chart_real h.mq.1 h.side (-(1 / 2))).2 (by norm_num)
  have h2 : q.chart (realPt (-(1 / 2))) ∈ frontier (onSphere p.dom) := by
    rw [(N4_1.isOpen_onSphere p.dom).frontier_eq]
    exact ⟨h.inside' hxb, h.outside hx⟩
  have h3 := h.miss' h1 (h.small' hxb)
  rw [S12G.frontier_pocket h.hd.1 h.mp.1, S12G.closure_base h.mp.1] at h2
  rcases h2 with ⟨t, -, e⟩ | e | e | e
  · exact absurd (e ▸ N9_8.run_mem_trace d t) h3
  · exact absurd (e ▸ N9_8.run_mem_trace d _) h3
  · exact absurd (e ▸ N9_8.run_mem_trace d _) h3
  · obtain ⟨y, hy, ey⟩ := h.mp.1.2.2.2.2.2.1 e
    obtain ⟨x, hx', ex⟩ := h1
    have hxy : y = x := by
      have := OnePoint.coe_injective (ey.trans ex.symm)
      exact_mod_cast this
    subst hxy
    have a1 : 0 < (-1 : ℝ) * y := hx'
    cases hps : p.side
    · rfl
    · rw [hps] at hy
      have a2 : 0 < (1 : ℝ) * y := hy
      linarith

theorem first_zero : d.run p.first = pt 0 := by
  have h0 : ((0 : ℝ) : ℂ) ∈ Hb ∩ ball (0 : ℂ) ρ :=
    ⟨le_of_eq (Complex.ofReal_im _).symm, by rw [Complex.ofReal_zero]; exact mem_ball_self (by linarith [h.one])⟩
  have h1 := h.inside' h0
  have h2 : q.chart (pt ((0 : ℝ) : ℂ)) = pt 0 := by
    rw [Complex.ofReal_zero, h.mq.1.2.2.2.2.1.1.2.1, h.first]; exact h.hc.2.1
  rw [h2, ← (show d.run 0 = pt 0 from h.hd.2.1)] at h1
  have h3 := ((S12G.pocket_shape h.hd h.mp.1).times 0 ⟨le_rfl, zero_le_one⟩).1 h1
  rw [le_antisymm h3.1 h.mp.1.1]; exact h.hd.2.1

theorem ne_last {w : ℂ} (hw : w ∈ Hb ∩ ball 0 ρ) : q.chart (pt w) ≠ p.chart pole := fun e => by
  have h1 : p.chart pole = d.run p.last := h.mp.1.2.2.2.2.1.1.2.2
  have h2 := h.small' hw
  rw [e, h1] at h2
  obtain ⟨x, hx, h3, h4 | ⟨h4, y, hy, h5, -⟩⟩ := S12G.base_eq h.hd h.mp.1
  · rw [h4.2.1] at h2
    exact pole_notMem_ball h2
  · refine h.miss' (x := d.run p.last) ?_ h2 (N9_8.run_mem_trace d _)
    rw [h5]
    refine ⟨y, ?_, rfl⟩
    rw [h.side_left] at hx hy
    exact lt_of_le_of_lt hx hy

/-- The transition map. -/
def tr (_ : Two r ρ c d z q p) : ℂ → ℂ := fun w => value (InverseOn p.chart (closure half) (q.chart (pt w)))

theorem tr_spec {w : ℂ} (hw : w ∈ Hb ∩ ball 0 ρ) : h.tr w ∈ Hb ∧ p.chart (pt (h.tr w)) = q.chart (pt w) ∧
    InverseOn p.chart (closure half) (q.chart (pt w)) = pt (h.tr w) := by
  have h1 := h.inside' hw
  rw [N77_3Fin.closure_eq h.mp.1.2.2.2.2.1.1.1] at h1
  obtain ⟨h2, h3⟩ := N14_1.inverseOn_spec h1
  have h4 : InverseOn p.chart (closure half) (q.chart (pt w)) ≠ pole := fun e => h.ne_last hw (by rw [← h3, e])
  have h5 : pt (h.tr w) = InverseOn p.chart (closure half) (q.chart (pt w)) := N4_5.pt_value' h4
  exact ⟨N1_1.mem_closure_half (h5 ▸ h2), by rw [h5, h3], h5.symm⟩

theorem tr_mem {w : ℂ} (hw : w ∈ H ∩ ball 0 ρ) : h.tr w ∈ H := by
  have hw' : w ∈ Hb ∩ ball 0 ρ := ⟨le_of_lt (show 0 < w.im from hw.1), hw.2⟩
  obtain ⟨h1, h2, -⟩ := h.tr_spec hw'
  have h3 := h.inside hw
  obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := h.mp.1.2.2.2.2.1.1.1.1.2.2.1.surjOn h3
  have := h.mp.1.2.2.2.2.1.2 (subset_closure (mem_image_of_mem pt hv)) (pt_mem_of h1) (e.trans h2.symm)
  rwa [← OnePoint.coe_injective this]

theorem tr_real {w : ℂ} (hw : w ∈ ball 0 ρ) (hi : w.im = 0) : (h.tr w).im = 0 := by
  obtain ⟨h1, h2, -⟩ := h.tr_spec ⟨le_of_eq hi.symm, hw⟩
  refine le_antisymm (not_lt.1 fun h3 => ?_) h1
  have h4 : p.chart (pt (h.tr w)) ∈ onSphere p.dom := dom_mem h.mp.1 h3
  have e : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
  rw [h2] at h4
  rw [e] at h4 hw
  exact h.outside hw h4

theorem tr_zero : h.tr 0 = 0 := by
  have h0 : (0 : ℂ) ∈ Hb ∩ ball (0 : ℂ) ρ := ⟨le_refl (0 : ℝ), mem_ball_self (by linarith [h.one])⟩
  obtain ⟨h1, h2, -⟩ := h.tr_spec h0
  have h3 : q.chart (pt 0) = p.chart (pt 0) := by
    rw [h.mq.1.2.2.2.2.1.1.2.1, h.mp.1.2.2.2.2.1.1.2.1, h.first_zero, h.first]; exact h.hc.2.1
  exact OnePoint.coe_injective (h.mp.1.2.2.2.2.1.2 (pt_mem_of h1) (pt_mem_of h0.1) (h2.trans h3))

theorem tr_cont : ContinuousOn h.tr (Hb ∩ ball 0 ρ) := fun w hw => by
  have h1 : ContinuousOn (InverseOn p.chart (closure half)) (closure (onSphere p.dom)) := by
    rw [N77_3Fin.closure_eq h.mp.1.2.2.2.2.1.1.1]
    exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact h.mp.1.2.2.2.2.1.1.1.2 h.mp.1.2.2.2.2.1.2
  have h2 : ContinuousWithinAt (fun w : ℂ => q.chart (pt w)) (Hb ∩ ball 0 ρ) w :=
    (h.mq.1.2.2.2.2.1.1.1.2 _ (pt_mem_of hw.1)).comp OnePoint.continuous_coe.continuousWithinAt fun v hv => pt_mem_of hv.1
  have h3 : InverseOn p.chart (closure half) (q.chart (pt w)) ≠ pole := by
    rw [(h.tr_spec hw).2.2]; exact OnePoint.coe_ne_infty _
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w : ℂ => InverseOn p.chart (closure half) (q.chart (pt w))) (N4_5.continuousAt_value h3)
    (ContinuousWithinAt.comp (f := fun w : ℂ => q.chart (pt w)) (h1 _ (h.inside' hw)) h2 fun v hv => h.inside' hv)

theorem tr_inj : InjOn h.tr (H ∩ ball 0 ρ) := fun v hv w hw e => by
  have hv' : v ∈ Hb ∩ ball 0 ρ := ⟨le_of_lt (show 0 < v.im from hv.1), hv.2⟩
  have hw' : w ∈ Hb ∩ ball 0 ρ := ⟨le_of_lt (show 0 < w.im from hw.1), hw.2⟩
  have h1 := (h.tr_spec hv').2.1
  rw [e, (h.tr_spec hw').2.1] at h1
  exact (OnePoint.coe_injective (h.mq.1.2.2.2.2.1.2 (pt_mem_of hw'.1) (pt_mem_of hv'.1) h1)).symm

theorem tr_diff : DifferentiableOn ℂ h.tr (H ∩ ball 0 ρ) := by
  obtain ⟨⟨qd, -, -⟩, -⟩ := S34J1.chart_local h.mq.1.2.2.2.2.1.1.1
  obtain ⟨⟨pd, -, pi, -⟩, pl⟩ := S34J1.chart_local h.mp.1.2.2.2.2.1.1.1
  have e : EqOn h.tr (Function.invFunOn (localCoord p.chart) H ∘ localCoord q.chart) (H ∩ ball 0 ρ) := fun w hw => by
    have hw' : w ∈ Hb ∩ ball 0 ρ := ⟨le_of_lt (show 0 < w.im from hw.1), hw.2⟩
    have h1 : localCoord p.chart (h.tr w) = localCoord q.chart w := congrArg value (h.tr_spec hw').2.1
    have hex : ∃ a ∈ H, localCoord p.chart a = localCoord q.chart w := ⟨_, h.tr_mem hw, h1⟩
    exact pi (h.tr_mem hw) (Function.invFunOn_mem hex) (h1.trans (Function.invFunOn_eq hex).symm)
  refine DifferentiableOn.congr (fun w hw => ?_) e
  have hw' : w ∈ Hb ∩ ball 0 ρ := ⟨le_of_lt (show 0 < w.im from hw.1), hw.2⟩
  have h1 : localCoord p.chart (h.tr w) = localCoord q.chart w := congrArg value (h.tr_spec hw').2.1
  have h2 := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn QuantumZipper.isOpen_H pd pi (h.tr_mem hw)
  rw [h1] at h2
  exact h2.differentiableAt.comp_differentiableWithinAt w ((qd w hw.1).mono inter_subset_left)

/-- **The chart of the second curve from the one of the first**, by a map which is close to the identity on fixed balls. -/
theorem near : ∃ K : ℂ → ℂ, DifferentiableOn ℂ K (ball 0 ρ) ∧ InjOn K (ball 0 ρ) ∧ K 0 = 0 ∧ (∃ l : ℝ, 0 < l ∧ deriv K 0 = l) ∧
    (∃ w : ℂ, ‖w‖ = 1 ∧ ‖K w‖ = 1) ∧ ∀ w ∈ H ∩ ball 0 ρ, localCoord p.chart (K w) = localCoord q.chart w := by
  obtain ⟨K, k1, k2, k3, k4⟩ := reflected (by linarith [h.one]) h.tr_diff h.tr_inj (fun w hw => h.tr_mem hw) h.tr_cont
    (fun w hw => h.tr_real hw) h.tr_zero
  have hsub : ∀ {w : ℂ}, w ∈ H ∩ ball 0 ρ → w ∈ Hb ∩ ball 0 ρ := fun {w} hw => ⟨le_of_lt (show 0 < w.im from hw.1), hw.2⟩
  refine ⟨K, k1, k2, (k3 ⟨le_refl (0 : ℝ), mem_ball_self (by linarith [h.one])⟩).trans h.tr_zero, k4, ?_, fun w hw => ?_⟩
  · obtain ⟨w₀, h0, h0', h0z⟩ := h.mq.2
    obtain ⟨w₁, h1, h1', h1z⟩ := h.mp.2
    have hw : w₀ ∈ H ∩ ball 0 ρ := ⟨h0, by rw [mem_ball_zero_iff, h0']; exact h.one⟩
    refine ⟨w₀, h0', ?_⟩
    rw [k3 (hsub hw)]
    obtain ⟨h2, h3, -⟩ := h.tr_spec (hsub hw)
    have := h.mp.1.2.2.2.2.1.2 (pt_mem_of h2) (subset_closure (mem_image_of_mem pt h1)) (h3.trans (h0z.trans h1z.symm))
    rw [OnePoint.coe_injective this, h1']
  · rw [k3 (hsub hw)]
    exact congrArg value (h.tr_spec (hsub hw)).2.1

end Two

/-- The size of the image of a half-disk. -/
theorem exists_size (hq : q.ofChord c) (hl : c.run q.last = pole) (ρ : ℝ) :
    ∃ r : ℝ, ∀ w ∈ Hb ∩ closedBall 0 ρ, q.chart (pt w) ∈ pt '' ball (0 : ℂ) r := by
  have hK : IsCompact (Hb ∩ closedBall (0 : ℂ) ρ) := by
    refine (isCompact_closedBall _ _).inter_left ?_
    exact isClosed_le continuous_const Complex.continuous_im
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn ((coord_cont hq hl).mono inter_subset_left)).isBounded.exists_norm_le
  refine ⟨M + 1, fun w hw => ⟨localCoord q.chart w, ?_, N4_5.pt_value' (chart_finite hq hl hw.1)⟩⟩
  rw [mem_ball_zero_iff]
  linarith [hM _ (mem_image_of_mem _ hw)]

/-- **Convergence of the piece on the left.** -/
theorem left_tendsto {D : ℕ → Curve} (hc : N5_3Fin.Good c) (hD : ∀ n, N5_3Fin.Good (D n)) (hq : Marked c z q) (hs : q.side = .left)
    (h0 : q.first = 0) (h1 : q.last = 1) (hm : Disjoint c.trace Side.left.physicalRay) (ha : ∀ r : ℝ, ∀ᶠ n in atTop, Agree r c (D n))
    {p : ℕ → Pocket} (hp : ∀ᶠ n in atTop, Marked (D n) z (p n)) :
    (∀ᶠ n in atTop, (p n).side = .left) ∧ TendstoLocallyUniformlyOn (fun n => localCoord (p n).chart) (localCoord q.chart) atTop H := by
  have hl : c.run q.last = pole := by rw [h1]; exact hc.2.2.1
  have htwo : ∀ ρ : ℝ, 1 < ρ → ∃ r, ∀ᶠ n in atTop, Two r ρ c (D n) z q (p n) := fun ρ hρ => by
    obtain ⟨r, hr⟩ := exists_size hq.1 hl ρ
    refine ⟨r, ?_⟩
    filter_upwards [ha r, hp] with n n1 n2
    exact ⟨hc, hD n, hq, n2, hs, h0, h1, hm, hρ, hr, n1⟩
  refine ⟨?_, tendsto_of_near ((coord_cont hq.1 hl).mono fun w hw => le_of_lt (show 0 < w.im from hw)) fun R hR ε hε => ?_⟩
  · obtain ⟨r, hr⟩ := htwo 2 (by norm_num)
    exact hr.mono fun n hn => hn.side_left
  · obtain ⟨ρ, hρ, hRρ, hk⟩ := near_id hR hε
    obtain ⟨r, hr⟩ := htwo ρ hρ
    filter_upwards [hr] with n hn
    obtain ⟨K, k1, k2, k3, k4, k5, k6⟩ := hn.near
    have hb : ball (0 : ℂ) R ⊆ ball 0 ρ := ball_subset_ball hRρ
    exact ⟨K, k1.mono hb, k2.mono hb, hk K k1 k2 k3 k4 k5, fun w hw => k6 w ⟨hw.1, hb hw.2⟩⟩

end CriticalFK.P434
