import CriticalFK.P472Curve
import CriticalFK.P1702Limit
import CriticalFK.P1860Law
import CriticalFK.P228Common

/-! P2042, part 2: **the pieces which a good cut takes off are the interiors of their closures** (`reg_child`), and this property is kept by injective continuous maps of the closed disk (`reg_image`). So a piece on
the sphere is known when its closure is known. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2042
open S05 S07
open InteractingSLE.WangWu

/-- An open set without slits. -/
def Reg {Y : Type*} [TopologicalSpace Y] (X : Set Y) : Prop := interior (closure X) = X

theorem Reg.isOpen {Y : Type*} [TopologicalSpace Y] {X : Set Y} (h : Reg X) : IsOpen X := by
  have h' : interior (closure X) = X := h
  rw [← h']; exact isOpen_interior

theorem Reg.eq {Y : Type*} [TopologicalSpace Y] {A B : Set Y} (hA : Reg A) (hB : Reg B) (h : closure A = closure B) : A = B := by
  have h1 : interior (closure A) = A := hA
  have h2 : interior (closure B) = B := hB
  rw [← h1, ← h2, h]

/-- The disk, and what an injective continuous map makes of it. -/
theorem reg_image {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : ℂ → Y} (hf : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (closedBall 0 1)) (hr : Reg (f '' ball 0 1))
    {X : Set ℂ} (hX : X ⊆ ball 0 1) (h : Reg X) : Reg (f '' X) := by
  have hb : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hcX : closure X ⊆ closedBall 0 1 := closure_minimal (hX.trans hb) isClosed_closedBall
  have hK : IsCompact (closure X) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hcX
  have hc : closure (f '' X) ⊆ f '' closure X := closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn (hf.mono hcX)).isClosed
  have ho : IsOpen (f '' X) := by
    have e : f '' X = f '' ball 0 1 \ f '' (closedBall 0 1 \ X) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hX hx, rfl⟩, fun ⟨x', h1, h2⟩ => h1.2 (hi h1.1 (hb (hX hx)) h2 ▸ hx)⟩
      · rintro ⟨⟨x, hx, rfl⟩, h2⟩
        exact ⟨x, by by_contra k; exact h2 ⟨x, ⟨hb hx, k⟩, rfl⟩, rfl⟩
    rw [e]
    exact hr.isOpen.sdiff (((isCompact_closedBall (0 : ℂ) 1).diff h.isOpen).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  refine Subset.antisymm (fun y hy => ?_) (interior_maximal subset_closure ho)
  obtain ⟨x, hx, rfl⟩ := hc (interior_subset hy)
  have h1 : f x ∈ f '' ball 0 1 := by
    have h2 : interior (closure (f '' ball 0 1)) = f '' ball 0 1 := hr
    rw [← h2]; exact interior_mono (closure_mono (image_mono hX)) hy
  obtain ⟨x', h2, h3⟩ := h1
  obtain rfl : x' = x := hi (hb h2) (hcX hx) h3
  have h4 : ball (0 : ℂ) 1 ∩ f ⁻¹' interior (closure (f '' X)) ⊆ closure X := fun v hv => by
    obtain ⟨v', h5, h6⟩ := hc (interior_subset hv.2)
    rw [← hi (hcX h5) (hb hv.1) h6]; exact h5
  have h5 : IsOpen (ball (0 : ℂ) 1 ∩ f ⁻¹' interior (closure (f '' X))) := (hf.mono hb).isOpen_inter_preimage isOpen_ball isOpen_interior
  have h6 : interior (closure X) = X := h
  exact ⟨x', h6 ▸ interior_maximal h4 h5 ⟨h2, hy⟩, rfl⟩

theorem reg_ball : Reg (ball (0 : ℂ) 1) := by
  show interior (closure (ball (0 : ℂ) 1)) = _
  rw [closure_ball _ one_ne_zero, interior_closedBall _ one_ne_zero]

/-- The inside of a Jordan curve. -/
theorem reg_jordan {J : Set ℂ} (hJ : LQGMetric.JordanMap.IsJordanCurve J) : Reg (jordanIn J) := by
  refine Subset.antisymm (fun w hw => ?_) (interior_maximal subset_closure (isOpen_jordanIn hJ))
  by_contra hn
  have h1 : w ∈ J := by
    rw [← frontier_jordanIn hJ, frontier, (isOpen_jordanIn hJ).interior_eq]; exact ⟨interior_subset hw, hn⟩
  rw [← frontier_jordanOut hJ] at h1
  obtain ⟨v, h2, h3⟩ := mem_closure_iff.1 (frontier_subset_closure h1) _ isOpen_interior hw
  obtain ⟨u, h4, h5⟩ := mem_closure_iff.1 (interior_subset h2) _ (isOpen_jordanOut hJ) h3
  exact disjoint_left.1 (disjoint_jordanIn_jordanOut J) h5 h4

variable {h : IGBlueprint.HField} {d : MarkedD} {g : Geometry}

/-- **A child of a good cut.** -/
theorem reg_child (E : P472.Full4 h d g) (hP : Polarity (branchPath (cutReadout 2 (d, g)))) {n : ℕ} {c : PinchDisk S05.D}
    (hc : (cutReadout 2 (d, g)).exploration.offspring n = some c) : Reg (c.chart '' ball 0 1) := by
  have hJ := (E.jumps hP n c hc).1
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d g n).map (pinchChild 2 d g) = some c from hc)
  have D := E.env.child n x hx
  have hC := P147.child_chart E.env.smp.marks E.env.smp.crit.gen.tame E.env.smp.crit.gen.full0 hc
  obtain ⟨k1, k2⟩ := P231.raw_conf E.env.smp.marks E.env.smp.crit.fine hx
  obtain ⟨-, -, h3, h4⟩ := P112.pinch_run E.env.smp.marks E.env.smp.crit.gen.tame E.env.smp.crit.gen.full0 hx
  set y := incomingPrime d g x
  set c := pinchChild 2 d g x with hcd
  have hper : 0 < x.perimeter := D.per
  have H := D.circle
  have hprime : ∀ q, c.prime q = S04.boundaryLabel x.disk.1.2.2 y ((if x.side != x.positive then q else -q) / x.perimeter) := fun q => rfl
  -- the labels cover the circle
  have hcov : ∀ z ∈ S04.boundaryCircle, ∃ q ∈ Icc 0 x.perimeter, c.prime q = z := fun z hz' => by
    set τ := P91.cdf (x.disk.1.2.2 : Measure ℂ) x.perimeter y (S04.turn y z)
    have hτ : τ ∈ Icc (0 : ℝ) 1 := P91.cdf_mem hper H ⟨(P91.turn_mem y z).1, (P91.turn_mem y z).2.le⟩
    have hl : S04.boundaryLabel x.disk.1.2.2 y τ = z := P91.label_cdf_turn hper H h3 hz'
    by_cases hε : (x.side != x.positive) = true
    · refine ⟨τ * x.perimeter, ⟨mul_nonneg hτ.1 hper.le, by nlinarith [hτ.2]⟩, ?_⟩
      rw [hprime, ite_eq_left hε, mul_div_cancel_right₀ _ hper.ne', hl]
    · refine ⟨(1 - τ) * x.perimeter, ⟨mul_nonneg (by linarith [hτ.2]) hper.le, by nlinarith [hτ.1]⟩, ?_⟩
      rw [hprime, ite_eq_right hε]
      have : -((1 - τ) * x.perimeter) / x.perimeter = τ - 1 := by field_simp; ring
      rw [this, ← P91.label_add_one, sub_add_cancel, hl]
  have hends : c.chart (c.prime x.perimeter) = c.chart (c.prime 0) := hJ.2.2.1.symm
  have hprime' : c.prime x.perimeter = c.prime 0 := by
    rw [hprime, hprime]
    by_cases hε : (x.side != x.positive) = true
    · rw [ite_eq_left hε, ite_eq_left hε, div_self hper.ne', zero_div, ← P91.label_add_one _ y 0, zero_add]
    · rw [ite_eq_right hε, ite_eq_right hε, neg_zero, zero_div, neg_div, div_self hper.ne', ← P91.label_add_one, neg_add_cancel]
  have hcov' : ∀ z ∈ S04.boundaryCircle, ∃ q ∈ Ico 0 x.perimeter, c.prime q = z := fun z hz => by
    obtain ⟨q, hq, e⟩ := hcov z hz
    rcases eq_or_lt_of_le hq.2 with h | h
    · exact ⟨0, ⟨le_rfl, hper⟩, by rw [← hprime', ← h, e]⟩
    · exact ⟨q, ⟨hq.1, h⟩, e⟩
  have hcont : ContinuousOn c.chart (closedBall 0 1) := hC.cont
  have hjc : LQGMetric.JordanMap.IsJordanCurve (c.chart '' sphere 0 1) := by
    refine ⟨c.chart, hcont.mono sphere_subset_closedBall, fun z hz w hw e => ?_, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hcov' z (mem_sphere_zero_iff_norm.1 hz)
    obtain ⟨r, hr, rfl⟩ := hcov' w (mem_sphere_zero_iff_norm.1 hw)
    rw [hJ.2.2.2 hq hr e]
  have hball : MapsTo c.chart (ball 0 1) (ball 0 1) := fun z hz => by
    have := k1.maps (P88.mem_disk.2 (mem_ball_zero_iff.1 hz))
    exact mem_ball_zero_iff.2 (P88.mem_disk.1 this)
  have hch : P485.Chart c.chart := ⟨hcont, fun z hz => mem_closedBall_zero_iff.2 (k2 z (mem_closedBall_zero_iff.1 hz)), hball, hC.diff, hC.bij.injOn⟩
  rw [P1702.ball_inner hch hjc]
  exact reg_jordan hjc

end CriticalFK.P2042
#print axioms CriticalFK.P2042.reg_child
