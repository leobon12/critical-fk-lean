import CriticalFK.P1251Disc
import CriticalFK.P1187Side

/-! P1251: near the unit circle the loss of variance vanishes, if the smaller set contains a ring in
the chart of the larger one; hence the averaged error bounds the means over circles. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal
open QuantumZipper (H)
open InteractingSLE InteractingSLE.GFF InteractingSLE.LocalSets
namespace CriticalFK.P1251
open P25 P25.Disc
open P1187 (errF errFL J)

/-- A small disc in the chart of a cell is a cell. -/
theorem sub_cell {V : Set ℂ} {z : ℂ} {φ f : ℂ → ℂ} (h : Cell V z φ f) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hb : ball c r ⊆ ball 0 1) :
    Cell (f '' ball c r) (f c) (fun y => (r : ℂ)⁻¹ * (φ y - c)) fun x => f (c + r * x) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hV : f '' ball c r ⊆ V := by rintro _ ⟨x, hx, rfl⟩; exact h.mf (hb hx)
  have hin : ∀ x ∈ ball (0 : ℂ) 1, c + r * x ∈ ball c r := fun x hx => by
    rw [mem_ball_zero_iff] at hx
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    nlinarith
  refine ⟨isOpen_image isOpen_ball (h.df.mono hb) (h.injf.mono hb),
    (((h.dφ.mono hV).sub_const c).const_mul _), ?_, ?_, fun x hx => ⟨_, hin x hx, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff]
    simp only [h.left x (hb hx)]
    rw [norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_one]
    simpa [dist_eq_norm] using hx
  · exact h.df.comp (by fun_prop) fun x hx => hb (hin x hx)
  · intro x hx
    simp only [h.left _ (hb (hin x hx)), add_sub_cancel_left]
    rw [← mul_assoc, inv_mul_cancel₀ hrc, one_mul]
  · rintro _ ⟨x, hx, rfl⟩
    simp only [h.left x (hb hx)]
    rw [← mul_assoc, mul_inv_cancel₀ hrc, one_mul, add_sub_cancel]
  · simp

/-- The conformal radius in the small disc. -/
theorem cr_sub {V : Set ℂ} {z : ℂ} {φ f : ℂ → ℂ} (h : Cell V z φ f) {c : ℂ} {r : ℝ} (hr : 0 < r)
    {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) :
    cr (fun y => (r : ℂ)⁻¹ * (φ y - c)) (f x) =
      (r ^ 2 - ‖x - c‖ ^ 2) / (r * (1 - ‖x‖ ^ 2)) * cr φ (f x) := by
  have hd := (h.dφ.differentiableAt (h.isOpen.mem_nhds (h.mf hx)))
  have e : deriv (fun y => (r : ℂ)⁻¹ * (φ y - c)) (f x) = (r : ℂ)⁻¹ * deriv φ (f x) := by
    rw [deriv_const_mul _ (hd.sub_const c), deriv_sub_const]
  have hp := h.deriv_pos (h.mf hx)
  have h1 : ‖x‖ < 1 := by simpa using hx
  have h2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [cr, cr, e, h.left x hx, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hr.le]
  field_simp

/-- **No loss near the circle.** -/
theorem loss {S C : Set ℂ} (hS : IsOpen (H \ S)) (hC : IsOpen (H \ C))
    {z : ℂ} {φ f : ℂ → ℂ} (h : Cell (connectedComponentIn (H \ S) z) z φ f) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) (hR : ∀ x ∈ ball (0 : ℂ) 1, R < ‖x‖ → f x ∈ H \ C) {η : ℝ}
    (hη : 0 < η) : ∃ R' < 1, ∀ x ∈ ball (0 : ℂ) 1, R' < ‖x‖ → ∀ (T : ℝ) (w : ℂ → ℝ),
      ENNReal.ofReal |w (f x)| ≤ errFL η T S C w (f x) := by
  set V := connectedComponentIn (H \ S) z with hV
  have hVS : V ⊆ H \ S := connectedComponentIn_subset _ _
  set r : ℝ := (1 - R) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set q : ℝ := Real.exp (-η ^ 2) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_lt_zero.2 (pow_pos hη 2))
  refine ⟨1 - 2 * r * (1 - q), by nlinarith [mul_pos hr0 (sub_pos.2 hq1)], fun x hx hxR T w => ?_⟩
  have hx1 : ‖x‖ < 1 := by simpa using hx
  set d : ℝ := 1 - ‖x‖ with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hd2 : d < 2 * r * (1 - q) := by rw [hd]; linarith
  have hd3 : d < 2 * r := by nlinarith
  have hxn : ‖x‖ = 1 - d := by rw [hd]; ring
  have hx0 : 0 < ‖x‖ := by rw [hxn]; linarith
  -- the tangent disc
  set c : ℂ := (((1 - r) / ‖x‖ : ℝ) : ℂ) * x with hc
  have hcn : ‖c‖ = 1 - r := by
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hx0.le),
      div_mul_cancel₀ _ hx0.ne']
  have hxc : ‖x - c‖ = |r - d| := by
    have : x - c = ((1 - (1 - r) / ‖x‖ : ℝ) : ℂ) * x := by rw [hc]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← abs_of_pos hx0, ← abs_mul,
      abs_of_pos hx0, sub_mul, div_mul_cancel₀ _ hx0.ne', hxn]
    congr 1; ring
  have hxb : x ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, hxc, abs_lt]; constructor <;> linarith
  have hb : ball c r ⊆ ball 0 1 := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' y c
    linarith
  have hbR : ∀ y ∈ ball c r, R < ‖y‖ := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy
    have := norm_le_norm_add_norm_sub' c y
    rw [norm_sub_rev] at this
    have : 1 - 2 * r = R := by rw [hr]; ring
    linarith
  have hD := sub_cell h hr0 hb
  set D : Set ℂ := f '' ball c r with hDd
  have hDC : D ⊆ H \ C := by
    rintro _ ⟨y, hy, rfl⟩; exact hR y (hb hy) (hbR y hy)
  have hDV : D ⊆ V := by rintro _ ⟨y, hy, rfl⟩; exact h.mf (hb hy)
  have hyD : f x ∈ D := ⟨x, hxb, rfl⟩
  have hyV : f x ∈ V := hDV hyD
  -- the ratio of the radii
  have hcr : q * cr φ (f x) ≤ cr (fun y => (r : ℂ)⁻¹ * (φ y - c)) (f x) := by
    rw [cr_sub h hr0 hx]
    refine mul_le_mul_of_nonneg_right ?_ (h.cr_pos hyV).le
    rw [hxc, sq_abs, hxn, le_div_iff₀ (mul_pos hr0 (by nlinarith))]
    have e1 : r ^ 2 - (r - d) ^ 2 - q * (r * (1 - (1 - d) ^ 2)) =
        d * ((2 * r * (1 - q) - d) + q * r * d) := by ring
    have : 0 ≤ d * ((2 * r * (1 - q) - d) + q * r * d) := by
      have : 0 ≤ q * r * d := by positivity
      exact mul_nonneg hd0.le (by linarith)
    linarith
  obtain ⟨s1, -, s3⟩ := cell_facts hS (z := z) rfl
  have hVH : V ⊆ H := hVS.trans sdiff_subset
  have hDH : D ⊆ H := hDV.trans hVH
  have hc1 := hD.cr_pos hyD
  have hc2 := h.cr_pos hyV
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : 0 < δ,
      ENNReal.ofReal |w (f x)| ≤ errF δ hδ η T S C w (f x) := by
    have hball : ∀ᶠ δ in 𝓝[>] (0 : ℝ), closedBall (f x) δ ⊆ D := by
      obtain ⟨ε, hε, hε2⟩ := Metric.isOpen_iff.1 hD.isOpen _ hyD
      filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
      exact (closedBall_subset_ball hδ.2).trans hε2
    filter_upwards [eventually_Fr hC (hDC hyD), hball] with δ hF hB hδ
    have hi : δ < (f x).im := by have := hF.1; linarith
    have e1 := rcov_cell hDH hD subset_rfl (by rw [sdiff_self]; exact isOpen_empty) hδ hB hB
    have e2 := rcov_cell sdiff_subset h hVS s1 hδ (hB.trans hDV) (hB.trans hDV)
    rw [greenDiff_diag hDH hD hyD] at e1
    rw [greenDiff_diag hVH h hyV] at e2
    have hmono : rcov (H \ C) δ (f x) (f x) ≤ rcov D δ (f x) (f x) := by
      have h1 := zeroGFFTestCov_mono hD.isOpen hC hDC sdiff_subset (bumpTestH δ hδ (f x))
      rw [coe_bumpTestH_of_lt hδ hi] at h1
      have := bumpMass_pos
      rw [rcov, rcov]
      gcongr
    have e3 : rd δ hδ S C (f x) =
        rcov (H \ C) δ (f x) (f x) - rcov (H \ S) δ (f x) (f x) := by
      rw [rd, covJ_eq hδ _ hi hi, covJ_eq hδ _ hi hi, rcov, rcov, ← sub_div]; congr 1; ring
    have hlog := Real.log_le_log (by positivity) hcr
    rw [Real.log_mul hq0.ne' hc2.ne', hq, Real.log_exp] at hlog
    have hm : f x ∈ {y | Fr (2 * δ) C y ∧ rd δ hδ S C y ≤ η ^ 2} := ⟨hF, by
      rw [e3]; linarith⟩
    unfold errF
    rw [indicator_of_mem hm]
    exact le_self_add
  exact le_liminf_of_le (by isBoundedDefault) ((dn_lim.eventually hev).mono fun n hn => hn (dn_pos n))

/-- **One side**: a small averaged error gives a circle with a small mean of `|w|`, as near to the
unit circle as we like. -/
theorem side_small {S C : Set ℂ} (hS : IsOpen (H \ S))
    (hC : IsOpen (H \ C)) {z : ℂ} {φ f : ℂ → ℂ}
    (h : Cell (connectedComponentIn (H \ S) z) z φ f) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) (hR : ∀ x ∈ ball (0 : ℂ) 1, R < ‖x‖ → f x ∈ H \ C)
    {w : ℂ → ℝ} (hw : ContinuousOn w (H \ C)) {t T ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hs : ∃ᶠ j in atTop, J t T (rn j) S C z w ≤ ENNReal.ofReal ε * mass (ball 0 (rn j)))
    {r₁ : ℝ} (h1 : r₁ < 1) :
    ∃ s, r₁ < s ∧ R < s ∧ 0 < s ∧ s < 1 ∧ Real.circleAverage (fun x => |w (f x)|) 0 s ≤ 2 * ε := by
  obtain ⟨R', hR', hL⟩ := loss hS hC h hR0 hR1 hR ht
  obtain ⟨a, ha, ha1⟩ := exists_between (max_lt (max_lt h1 hR1) (max_lt hR' one_half_lt_one))
  simp only [max_lt_iff] at ha
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ha
  have ha0 : 0 < a := by linarith
  have hl : Tendsto rn atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun b hb => rn_ev hb, fun b hb => ?_⟩
    exact Eventually.of_forall fun k => (rn_lt k).trans hb
  have key : ∀ j, ∫⁻ x in {x : ℂ | a < ‖x‖ ∧ ‖x‖ < rn j},
      ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal |w (f x)| ≤ J t T (rn j) S C z w := by
    intro j
    have hae : ∀ᵐ y : ℂ, y ≠ z := by rw [ae_iff]; simp
    calc _ ≤ ∫⁻ x in {x : ℂ | a < ‖x‖ ∧ ‖x‖ < rn j},
          ENNReal.ofReal (wt ‖x‖) * errFL t T S C w (f x) := by
          refine setLIntegral_mono' ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).measurableSet fun x hx => ?_
          gcongr
          exact hL x (by simpa using hx.2.trans (rn_lt j)) (a3.trans hx.1) T w
      _ ≤ ∫⁻ x in ball (0 : ℂ) (rn j), ENNReal.ofReal (wt ‖x‖) * errFL t T S C w (f x) :=
          lintegral_mono_set fun x hx => by simpa using hx.2
      _ = _ := h.lintegral_dens (rn_lt j).le _
      _ = J t T (rn j) S C z w := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with y hy
          rw [W_eq hS rfl h (rn_lt j) hy]
  obtain ⟨s, s1, s2, s3⟩ := circle_small ha0 ha1 (g := fun x => |w (f x)|)
    ((hw.comp (h.df.continuousOn.mono fun x hx => by simpa using hx.2)
      fun x hx => hR x (by simpa using hx.2) (a2.trans hx.1)).abs) (fun x => abs_nonneg _) hε
    rn_lt hl (hs.mono fun j hj => (key j).trans hj)
  exact ⟨s, a1.trans s1, a2.trans s1, ha0.trans s1, s2, s3⟩

end CriticalFK.P1251
