import CriticalFK.P125Family
import CriticalFK.P125Meas
import CriticalFK.P125Moment
import CriticalFK.P129WDist

/-! P125. Measurability of the costs, and the annulus crossing problem. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT MoT.S03F1
open scoped ENNReal Classical

namespace CriticalFK.P125
open S06 (scale boxCenter terminal connectorBox nodeCost mesh setCost windingCost localProxy)
open S04 (pinnedLaw)

lemma center_im (n : ℕ) (x : ℝ) : (boxCenter n x).im = 4 * scale n := by simp [S06.boxCenter]

lemma near_half {n : ℕ} {x : ℝ} {z : ℂ} (h : dist z (boxCenter n x) < 4 * scale n) : z ∈ points hWin := by
  rw [dist_eq_norm] at h
  have h1 := (Complex.abs_im_le_norm _).trans_lt h
  rw [Complex.sub_im, center_im, abs_lt] at h1
  show 0 < z.im
  linarith [h1.1]

lemma ring_open (c : ℂ) (a b : ℝ) : IsOpen {u : ℂ | a < dist u c ∧ dist u c < b} := by
  have h : Continuous fun u : ℂ => dist u c := by fun_prop
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

lemma box_open (n : ℕ) (x : ℝ) : IsOpen (connectorBox n x) :=
  (isOpen_lt (f := fun z : ℂ => |z.re - x|) (by fun_prop) continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))

lemma box_half (n : ℕ) (x : ℝ) : connectorBox n x ⊆ points hWin := fun z hz => by
  have h : scale n / 8 < z.im := hz.2.1
  have := scale_pos n
  show 0 < z.im
  linarith

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem node_aem {D : Ω → ℂ → ℂ → ℝ≥0∞} (hm : ∀ x ∈ hWin, ∀ y ∈ hWin, AEMeasurable (fun ω => D ω x y) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun q : ℂ × ℂ => D ω q.1 q.2) ((hWin : Set ℂ) ×ˢ (hWin : Set ℂ))) (n : ℕ) (x : ℝ) :
    AEMeasurable (fun ω => nodeCost (D ω) n x) P := by
  have hw : ∀ (m : ℕ) (y : ℝ), AEMeasurable (fun ω => windingCost (D ω) (boxCenter m y) (scale m)) P := fun m y =>
    aem_winding hm hc fun z hz => near_half (hz.2.trans (by linarith [scale_pos m]))
  unfold S06.nodeCost
  refine (hw n x).add (Finset.aemeasurable_fun_sum _ fun j _ => (hw _ _).add ?_)
  exact aem_setCost hm hc (box_open n x) (box_half n x) Metric.isClosed_closedBall.measurableSet
    Metric.isClosed_closedBall.measurableSet
end

lemma cost_aem (hD : S06.D4_6_proxy_repaired) {U A B : Set ℂ} (hg : Good U A B) (hU : U ⊆ points Vw) :
    AEMeasurable (fun T => setCost (localProxy Vw T) U A B) boxLaw := by
  obtain ⟨h1, h2, -⟩ := hD.2.2.2.2.2.2.2
  refine aem_setCost (U := Vw) (fun x _ y _ => ?_) ?_ hg.oU hU hg.kA.measurableSet hg.kB.measurableSet
  · exact ((measurable_pi_apply y).comp ((measurable_pi_apply x).comp (h1 Vw).1)).aemeasurable
  · filter_upwards [h2 Vw _ (loc_even_sub (P := wp) (G := id) Vw_half wp_norm.1) Vw_conn] with T h
    exact h.2.2.2.2.1

lemma half_conn : IsConnected (points hWin) :=
  ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩

lemma pin_interior (hD : S06.D4_6_proxy_repaired) :
    ∀ᵐ g ∂pinnedLaw, S06.InteriorMetric (points hWin) (localProxy hWin (restrictField hWin g)) := by
  obtain ⟨h1, h2, -⟩ := hD.2.2.2.2.2.2.2
  have ca : Measurable fun h : PlaneField => -circleAvg h 4 0 := (measurable_circleAvg_left 4 0).neg
  have h3 := h2 hWin _ (loc_even_shift (P := wp) (G := id) wp_norm.1 ca) half_conn
  have mr : Measurable (restrictField hWin : PlaneField → Fld hWin) := Lib.N2_3R.measurable_restrictField le_top
  have e : (wp.map fun h : PlaneField => evenFld hWin (shift (id h) (-circleAvg h 4 0))) = pinnedLaw.map (restrictField hWin) := by
    rw [P96.pinnedLaw_eq, Measure.map_map mr P96.measurable_T4]
    exact congrArg (fun f => wp.map f) (funext fun h => (rest_even hWin _).symm)
  rw [e] at h3
  exact ae_of_ae_map mr.aemeasurable h3

lemma pin_eval (hD : S06.D4_6_proxy_repaired) (x y : ℂ) :
    Measurable fun g : PlaneField => localProxy hWin (restrictField hWin g) x y :=
  ((measurable_pi_apply y).comp ((measurable_pi_apply x).comp (hD.2.2.2.2.2.2.2.1 hWin).1)).comp
    (Lib.N2_3R.measurable_restrictField le_top)

lemma rank_two : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat

theorem ring_good (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Good {u | r / 2 < dist u c ∧ dist u c < 3 * r} (Metric.sphere c r) (Metric.sphere c (2 * r)) := by
  have ns : ∀ a : ℝ, 0 < a → ¬ (Metric.sphere c a).Subsingleton := fun a ha h => by
    have h1 := h (x := c + a) (by simp [abs_of_pos ha]) (y := c - a) (by simp [abs_of_pos ha])
    have h2 := congrArg Complex.re h1
    simp at h2; linarith
  refine ⟨?_, ?_, isCompact_sphere _ _, isCompact_sphere _ _, isConnected_sphere rank_two _ hr.le,
    isConnected_sphere rank_two _ (by linarith), ?_, ?_, ?_, ns _ hr, ns _ (by linarith)⟩
  · exact ring_open c _ _
  · have h1 : IsConnected (Ioo (r / 2) (3 * r) ×ˢ Metric.sphere (0 : ℂ) 1) :=
      (isConnected_Ioo (by linarith)).prod (isConnected_sphere rank_two _ zero_le_one)
    have h2 := h1.image (fun q : ℝ × ℂ => (q.1 : ℂ) * q.2 + c) (by fun_prop)
    convert h2 using 1
    ext u
    constructor
    · rintro ⟨a, b⟩
      have h0 : 0 < dist u c := by linarith
      have h0' : ((dist u c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
      refine ⟨(dist u c, (u - c) / (dist u c : ℝ)), ⟨⟨a, b⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, ← dist_eq_norm,
          div_self h0.ne']
      · show ((dist u c : ℝ) : ℂ) * ((u - c) / (dist u c : ℝ)) + c = u
        rw [mul_div_cancel₀ _ h0']; ring
    · rintro ⟨⟨a, v⟩, ⟨⟨h3, h4⟩, h5⟩, rfl⟩
      have h6 : 0 < a := lt_trans (by linarith) h3
      have : dist ((a : ℂ) * v + c) c = a := by
        rw [dist_eq_norm, add_sub_cancel_right, norm_mul, mem_sphere_zero_iff_norm.1 h5, Complex.norm_real,
          Real.norm_of_nonneg h6.le, mul_one]
      show r / 2 < dist ((a : ℂ) * v + c) c ∧ dist ((a : ℂ) * v + c) c < 3 * r
      rw [this]; exact ⟨h3, h4⟩
  · intro u hu
    rw [Metric.mem_sphere] at hu
    show _ < dist u c ∧ dist u c < _
    rw [hu]; constructor <;> linarith
  · intro u hu
    rw [Metric.mem_sphere] at hu
    show _ < dist u c ∧ dist u c < _
    rw [hu]; constructor <;> linarith
  · refine disjoint_left.2 fun u h1 h2 => ?_
    rw [Metric.mem_sphere] at h1 h2; linarith

lemma ring_box : {u : ℂ | 1 / 128 / 2 < dist u (ctr 1 0) ∧ dist u (ctr 1 0) < 3 * (1 / 128)} ⊆ points Vw := by
  rintro u ⟨-, h⟩
  rw [dist_eq_norm] at h
  have h3 := (Complex.abs_re_le_norm _).trans_lt h
  have h4 := (Complex.abs_im_le_norm _).trans_lt h
  have e1 : (ctr 1 0).re = 0 := by simp [ctr]
  have e2 : (ctr 1 0).im = 4 / 128 := by simp [ctr]
  rw [Complex.sub_re, e1, abs_lt] at h3
  rw [Complex.sub_im, e2, abs_lt] at h4
  refine mem_Vw.2 ⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- Images of sets given by the distance from a centre. -/
lemma aff_image {ρ : ℝ} (hρ : 0 < ρ) (x c : ℂ) (S : Set ℝ) :
    aff ρ x '' {u | dist u c ∈ S} = {z | dist z (aff ρ x c) / ρ ∈ S} := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    show dist (aff ρ x u) (aff ρ x c) / ρ ∈ S
    rwa [dist_aff hρ, mul_div_cancel_left₀ _ hρ.ne']
  · intro hz
    refine ⟨(z - x) / ρ, ?_, aff_inv hρ z⟩
    show dist ((z - x) / ρ) c ∈ S
    have := dist_aff hρ x ((z - x) / ρ) c
    rw [aff_inv hρ] at this
    have hz' : dist z (aff ρ x c) / ρ ∈ S := hz
    rwa [this, mul_div_cancel_left₀ _ hρ.ne'] at hz'

end CriticalFK.P125
