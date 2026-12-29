import CriticalFK.P539Input
import CriticalFK.P539Transport
import CriticalFK.P539Tail
import CriticalFK.P350Units
import CriticalFK.P54Local

/-! P539: the clauses of an ordinary extraction for one sample of the new space, from one sample of the old space with the
same reading. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P539
open I01 S09 ST3

variable {L : ST2.State × Loop → ℝ} {ρ : ST2.SphereProbability → ST2.State}

/-- The reading of the limit determines the surface and the height. -/
theorem same_of_reading {S S' : SphereMarked} {a b : ℝ} (hS : Facts L ρ S) (hS' : Facts L ρ S')
    (e : limitRead L (S,a) = limitRead L (S',b)) : SameSurface S S' ∧ a = b := by
  have e1 : (P513.normalized S.1).1.2 = (P513.normalized S'.1).1.2 := congrArg (fun v : Reading => v.1.1.1) e
  have e2 : (P513.normalized S.1).2 = (P513.normalized S'.1).2 := congrArg (fun v : Reading => v.1.1.2) e
  have e3 : P192.sideRead false S = P192.sideRead false S' := congrArg (fun v : Reading => v.2.1.1) e
  have e4 : P192.sideRead true S = P192.sideRead true S' := congrArg (fun v : Reading => v.2.1.2) e
  refine ⟨⟨Prod.ext ?_ e2, congrArg (fun v : Reading => v.1.2) e, fun c => ?_⟩, congrArg (fun v : Reading => v.2.2.1) e⟩
  · rw [← hS.state, ← hS'.state, e1]
  · have h : P192.sideRead c S = P192.sideRead c S' := by cases c <;> assumption
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h

/-- The comparisons of the maps of one old sample pass to the new sample. -/
theorem near_move {j : ℕ → ℕ} (hj : StrictMono j) {z z' : ℕ → PalmSample} {s : ℕ → ℕ} (hs : StrictMono s) {i : ℤ}
    {S S' : SphereMarked} {a b : ℝ} (hS : Facts L ρ S) (hS' : Facts L ρ S') (h : Near z (per j 0) S a)
    (e : limitRead L (shiftBy i (S',b)) = limitRead L (S,a)) (hz : ∀ᶠ n in atTop, z' n = z (s n)) :
    MarkedComparison (fun n => markOf (z' n)) S' ∧
      Tendsto (fun n => pairAreaUnit (per j i (s n)) * (2 * ((z' n).1 + 1) : ℝ)) atTop (𝓝 (Real.exp (2 * b))) ∧
      Normalizes z' S' := by
  obtain ⟨h1, h2⟩ := same_of_reading (S := S) (S' := S') hS hS' (b := b + -((i : ℝ) * Real.log 2)) e.symm
  have ht := hs.tendsto_atTop
  refine ⟨tail_marked ht hz (move_marked hS.good hS'.good h1 h.marked), ?_,
    tail_normalizes ht hz (move_normalizes hS.good hS'.good h1 h.normal)⟩
  have h3 := areaUnit_quot (per_tendsto hj 0) (zpow_pos two_pos i) (per_quot hj i)
  have h4 := (h.area.div h3 (Real.exp_pos _).ne').comp ht
  rw [← Real.exp_sub, Real.log_zpow, h2, show 2 * (b + -((i : ℝ) * Real.log 2)) - 2 * -((i : ℝ) * Real.log 2) = 2 * b by ring]
    at h4
  refine h4.congr' ?_
  filter_upwards [hz, ht.eventually ((per_tendsto hj 0).eventually_gt_atTop 1),
    ht.eventually ((per_tendsto hj i).eventually_gt_atTop 1)] with n hn k1 k2
  have k (i : ℤ) (k1 : 1 < per j i (s n)) : pairAreaUnit (per j i (s n)) ≠ 0 := by
    have := (Real.log_pos k1).ne'
    have := Real.pi_pos.ne'
    have := (per_pos j i (s n)).ne'
    unfold pairAreaUnit
    positivity
  have k3 := k 0 k1
  have k4 := k i k2
  simp only [Function.comp_apply, Pi.div_apply, hn]
  field_simp

theorem palmValue_scale {t w : ℝ} (hw : 0 < w) (z : PalmSample) (q k : ℕ) :
    P705.palmValue (t * w) z q k = ENNReal.ofReal w⁻¹ * P705.palmValue t z q k := by
  have h0 : ENNReal.ofReal w⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hw)).ne'
  rw [P705.palmValue, P705.palmValue, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine iInf_congr fun v => ?_
  rw [← ENNReal.ofReal_mul (inv_pos.2 hw).le]
  congr 1
  rw [← div_div, div_eq_inv_mul]

theorem weight_zero (ξ : ℝ) : S18.weight ξ 0 = 1 := by simp [S18.weight]

variable {Ω : Type} [MeasurableSpace Ω]

/-- The metric of a sample whose height is moved. -/
theorem metric_move (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) (i : ℤ)
    {ω ω' : Ω} (h1 : x.limit ω' = x.limit ω) (h2 : x.height ω' = x.height ω + -((i : ℝ) * Real.log 2))
    (a b : prototypeChart.1) :
    x.metric ξ D ω (a,b) = ENNReal.ofReal ((S18.weight ξ.val i)⁻¹) * x.metric ξ D ω' (a,b) := by
  have e : x.field ω' = shift (x.field ω) (-((i : ℝ) * Real.log 2)) := by
    unfold OrdinaryData.field OrdinaryData.state
    rw [h1, h2]
    exact (MoT.S04C3.shift_shift _ _ _).symm
  unfold OrdinaryData.metric
  rw [e, P54.restrict_shift le_top, P350.localMetric_shift ξ D hD, ← mul_assoc, ← P350.weight_inv,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp

/-- The walks of a sample which shows the same maps from some size on. -/
theorem passage_agree (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) {ω ω' : Ω}
    (h : ∀ᶠ n in atTop, x.finite 0 n ω' = x.finite i n ω) :
    Agree (x.passage ξ i) ω (x.passage ξ 0) ω' (ENNReal.ofReal ((S18.weight ξ i)⁻¹)) := by
  filter_upwards [h] with n hn
  refine ⟨?_, ?_, fun w => ?_⟩
  · change (fun w => walkAvailable (x.finite i n ω).2.1 w prototypeChart) =
      fun w => walkAvailable (x.finite 0 n ω').2.1 w prototypeChart
    rw [hn]
  · change (fun w => walkDraw (x.finite i n ω).2.1 w prototypeChart) =
      fun w => walkDraw (x.finite 0 n ω').2.1 w prototypeChart
    rw [hn]
  · change ENNReal.ofReal ((w.steps.length : ℝ) / (x.unit n * S18.weight ξ i)) =
      _ * ENNReal.ofReal ((w.steps.length : ℝ) / (x.unit n * S18.weight ξ 0))
    rw [weight_zero, mul_one, ← ENNReal.ofReal_mul (inv_nonneg.2 (P705.weight_pos ξ i).le), ← div_div, div_eq_inv_mul]

end CriticalFK.P539
