import CriticalFK.P471CriticalUntouched
import CriticalFK.P114Protect
import CriticalFK.P471ApproachGeometry
import InteractingSLE.SLE8.TraceBridge

/-! P750: a real point of the half-plane is alive exactly when the remaining domain contains the
disk near its image on the circle. The parent chart is affine over the circle seen from the target. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P750
open S05 S04 P114
open P112 (Marks)
open P106 (Gen drv dom)
open QuantumZipper (H fwdMap fwdMapInv fwdHull)
variable {d : MarkedD} {g : Geometry}

/-- The disk near `z` belongs to the remaining domain at the time `s`. -/
def Nbd (d : MarkedD) (g : Geometry) (s : ℝ≥0) (z : ℂ) : Prop :=
  ∃ ε > 0, IGBlueprint.D ∩ Metric.ball z ε ⊆ targetComponent d g s

theorem ma_zero (d : MarkedD) : Ma d 0 = d.1.2 := by
  have hm := P110.ne_zero_of_norm (P101.mid_norm d.1.2 d.2)
  unfold Ma P110.Mo
  rw [mul_zero, zero_add, zero_add, mul_one, mul_div_cancel_right₀ _ hm]

theorem ma_affine (hd : Marks d) : ∃ a b : ℝ, 0 < a ∧ ∀ y : ℝ, Ma d y = pp d.2 (a * y + b) := by
  set m := P101.mid d.1.2 d.2 with hm
  have hi : 0 < m.im := P101.mid_im hd.1 hd.2.1 hd.2.2
  have h1 : ‖m‖ = 1 := P101.mid_norm _ _
  have hs : d.1.2 * m ^ 2 = d.2 := P101.mid_sq hd.1 hd.2.1
  have hn : m.re * m.re + m.im * m.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h1, one_pow]
  refine ⟨m.im⁻¹, m.re / m.im, inv_pos.2 hi, fun y => ?_⟩
  have hi0 : (m.im : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
  have hden : (y : ℂ) + m ≠ 0 := P110.mo_den hi (by simp)
  have em : m = (m.re : ℂ) + m.im * Complex.I := (Complex.re_add_im m).symm
  have hn' : (m.re : ℂ) * m.re + m.im * m.im = 1 := by exact_mod_cast hn
  have e1 : ((m.im⁻¹ * y + m.re / m.im : ℝ) : ℂ) - Complex.I = (y + m.re - m.im * Complex.I) / m.im := by
    push_cast; field_simp
  have e2 : ((m.im⁻¹ * y + m.re / m.im : ℝ) : ℂ) + Complex.I = (y + m) / m.im := by
    rw [show (y : ℂ) + m = y + ((m.re : ℂ) + m.im * Complex.I) by rw [← em]]
    push_cast; field_simp; ring
  have e3 : m * y + 1 = m * (y + m.re - m.im * Complex.I) := by
    have : m * (m.re - m.im * Complex.I) = 1 := by
      calc m * (m.re - m.im * Complex.I)
          = ((m.re : ℂ) + m.im * Complex.I) * (m.re - m.im * Complex.I) := by rw [← em]
        _ = m.re * m.re + m.im * m.im - m.im * m.im * (Complex.I * Complex.I + 1) := by ring
        _ = 1 := by rw [hn', Complex.I_mul_I]; ring
    linear_combination -this
  unfold Ma P110.Mo pp S04.cayley
  rw [← hm, e1, e2, div_div_div_cancel_right₀ hi0, e3, ← hs]
  ring

/-- The inverse of the parent chart near a point of the circle. -/
theorem inverse_near (hd : Marks d) (X : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ z ∈ IGBlueprint.D ∩ Metric.ball (Ma d X) ε, ∃ w ∈ H, Ma d w = z ∧ ‖w - X‖ < δ := by
  set m := P101.mid d.1.2 d.2 with hm
  have hi : 0 < m.im := P101.mid_im hd.1 hd.2.1 hd.2.2
  have h1 : ‖m‖ = 1 := P101.mid_norm _ _
  have hx : ‖d.1.2‖ = 1 := hd.1
  have hne : Ma d X ≠ d.1.2 * m ^ 2 := P110.mo_ne hx h1 hi (by simp)
  have hback : P110.Mi d.1.2 m (Ma d X) = X := by
    have hden : (X : ℂ) + m ≠ 0 := P110.mo_den hi (by simp)
    have hv := sub_ne_zero.2 hne
    have hx0 := P110.ne_zero_of_norm hx
    have hm0 := P110.ne_zero_of_norm h1
    have hs := P110.sq_ne hi h1
    have a1 : d.1.2 - Ma d X = d.1.2 * X * (1 - m * m) / (X + m) := by
      rw [show Ma d X = d.1.2 * m * (m * X + 1) / (X + m) from rfl, eq_div_iff hden, sub_mul,
        div_mul_cancel₀ _ hden]
      ring
    have a2 : Ma d X - d.1.2 * m ^ 2 = d.1.2 * m * (1 - m * m) / (X + m) := by
      rw [show Ma d X = d.1.2 * m * (m * X + 1) / (X + m) from rfl, eq_div_iff hden, sub_mul,
        div_mul_cancel₀ _ hden]
      ring
    rw [P110.Mi, a1, a2, ← mul_div_assoc, div_div_div_cancel_right₀ hden,
      div_eq_iff (mul_ne_zero (mul_ne_zero hx0 hm0) hs)]
    ring
  have hc : ContinuousAt (P110.Mi d.1.2 m) (Ma d X) := by
    unfold P110.Mi
    exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hne)
  obtain ⟨ε, hε, hb⟩ := Metric.continuousAt_iff.1 hc δ hδ
  refine ⟨ε, hε, fun z hz => ⟨P110.Mi d.1.2 m z, ?_, ?_, ?_⟩⟩
  · exact P110.mi_im hx h1 hi (mem_ball_zero_iff.1 hz.1)
  · refine P110.mo_mi hx h1 hi ?_
    rintro rfl
    have := mem_ball_zero_iff.1 hz.1
    rw [norm_mul, norm_pow, hx, h1] at this; norm_num at this
  · have := hb hz.2
    rwa [hback, dist_eq_norm] at this

theorem nbd_iff (hd : Marks d) (hg : Gen g) (s : ℝ≥0) {X : ℝ} (hX : X ≠ 0) :
    Alv (drv g) X s ↔ Nbd d g s (Ma d X) := by
  rw [alv_iff hg.drv_cont hg.drv_zero hX s.coe_nonneg]
  constructor
  · intro h
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ h
    obtain ⟨ε, hε, hi⟩ := inverse_near hd X hδ
    refine ⟨ε, hε, fun z hz => ?_⟩
    obtain ⟨w, hw, rfl, hwX⟩ := hi z hz
    rw [mem_dom_iff hd hg s hw]
    exact fun k => hb (by rwa [Metric.mem_ball, dist_eq_norm]) (subset_closure k)
  · rintro ⟨ε, hε, hsub⟩ h
    have hc := (ma_diff hd (show (0 : ℝ) ≤ (X : ℂ).im by simp)).continuousAt
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 hc ε hε
    obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.1 h δ hδ
    have hwH : w ∈ H := QuantumZipper.fwdHull_mono.2 _ hw
    exact (mem_dom_iff hd hg s hwH).1
      (hsub ⟨(ma_bij hd).mapsTo hwH, hb (by rwa [dist_comm])⟩) hw

/-- All points with a neighbourhood in the remaining domain: a collar for the chart of this domain. -/
theorem nbd_rel (hd : Marks d) (hg : Gen g) (s : ℝ≥0) :
    Rel (tch d g s) {z | Nbd d g s z} d.2 (tgt d g s) := by
  obtain ⟨ht, he⟩ := tgt_spec hd hg.tame hg.full0 s
  refine ⟨conf_tch hd hg.tame hg.full0 s, (tch_cht hd hg.tame hg.full0 s).cont, ?_, ?_, hd.2.1, ht, he,
    P471.target_neighbourhood hd hg.tame s⟩
  · refine Metric.isOpen_iff.2 fun z hz => ?_
    obtain ⟨ε, hε, hs⟩ := hz
    refine ⟨ε / 2, half_pos hε, fun w hw => ⟨ε / 2, half_pos hε, fun x hx => hs ⟨hx.1, ?_⟩⟩⟩
    have h1 := Metric.mem_ball.1 hw
    have h2 := Metric.mem_ball.1 hx.2
    exact Metric.mem_ball.2 ((dist_triangle x w z).trans_lt (by linarith))
  · rintro z ⟨⟨ε, hε, hs⟩, hz⟩
    rw [(tch_cht hd hg.tame hg.full0 s).bij.image_eq]
    exact hs ⟨hz, Metric.mem_ball_self hε⟩

/-- An alive point read in the chart of the remaining domain. -/
theorem alive_chart (hd : Marks d) (hg : Gen g) {s : ℝ≥0} {a b : ℝ} (hA : Aff d g s a b) {y : ℝ}
    (hy : Alv (drv g) y s) :
    tch d g s (pp (tgt d g s) (a * (fwdMap (drv g) s y).re + b)) = Ma d y := by
  obtain ⟨a0, b0, h0⟩ := exists_aff hd hg 0
  have e : QuantumZipper.RS.shiftDrive (drv g) ((0 : ℝ≥0) : ℝ) = drv g := by
    funext t
    simp [QuantumZipper.RS.shiftDrive, hg.drv_zero]
  have hA' : Aff d g (0 + s) a b := by rwa [zero_add]
  have h := rel_line hd hg h0 hA' (y := y) (by rwa [e])
  rw [e, zero_add] at h
  have ht := (tgt_spec hd hg.tame hg.full0 s).1
  rw [(rel_spec hd hg.tame hg.full0 (zero_le : (0 : ℝ≥0) ≤ s)).2.2.1 _ (pp_norm ht _).le, h]
  -- the chart at the time `0`
  have hne : (𝓝[H] (y : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (InteractingSLE.closure_H ▸ (show (0 : ℝ) ≤ (y : ℂ).im by simp))
  have ht0 := (tgt_spec hd hg.tame hg.full0 0).1
  have hid : Tendsto (fun w : ℂ => w) (𝓝[H] (y : ℂ)) (𝓝 (y : ℂ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have L1 := (((tch_cht hd hg.tame hg.full0 0).cont _
    (mem_closedBall_zero_iff.2 (pp_norm ht0 (a0 * y + b0)).le)).tendsto).comp
      (tendsto_nhdsWithin_iff.2 ⟨h0.lim hid, by
        filter_upwards [self_mem_nhdsWithin] with w hw
        refine Metric.ball_subset_closedBall ?_
        have h2 := P106.cayley_bij.mapsTo (show (a0 : ℂ) * w + b0 ∈ H by
          show 0 < ((a0 : ℂ) * w + b0).im
          rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
          exact mul_pos h0.pos hw)
        rw [mem_ball_zero_iff] at h2 ⊢
        rwa [norm_mul, ht0, one_mul]⟩)
  have L2 : Tendsto (Ma d) (𝓝[H] (y : ℂ)) (𝓝 (Ma d y)) :=
    (ma_diff hd (show (0 : ℝ) ≤ (y : ℂ).im by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique L1 (L2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hz0 : fwdMapInv (drv g) ((0 : ℝ≥0) : ℝ) w = w := by
    exact InteractingSLE.SLE8.fwdMapInv_zero_eq_self hg.drv_cont hg.drv_zero hw
  show Ma d w = tch d g 0 _
  rw [h0.map w hw, hz0]

end CriticalFK.P750
