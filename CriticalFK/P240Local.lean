import CriticalFK.P240Circle
import CriticalFK.P240Invert
import CriticalFK.P240Read
import CriticalFK.P11PoleCharts

/-! The circle averages of a Möbius image of a good sphere field, at a fixed radius, are locally bounded in
the centre, for almost every centre. The circles may come close to the images of both old marks. -/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P240
open IGBlueprint IGBlueprint.Lib MoT P60 N76_1Fin

theorem coeff_ne {a b c d : ℂ} (hd : a * d - b * c ≠ 0) :
    (a ≠ 0 ∨ b ≠ 0) ∧ (c ≠ 0 ∨ d ≠ 0) := by
  constructor
  · by_contra he
    simp only [not_or, not_ne_iff] at he
    simp [he.1, he.2] at hd
  · by_contra he
    simp only [not_or, not_ne_iff] at he
    simp [he.1, he.2] at hd

/-- A centre of the dense sequence whose chart has its pole away from the given circle. -/
theorem exists_centre {a b c d : ℂ} (hd : a * d - b * c ≠ 0) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ n, ‖(a - centre n * c) * z + (b - centre n * d)‖ ≠ ‖a - centre n * c‖ * r := by
  let S : Set ℂ := {κ | ‖(a - κ * c) * z + (b - κ * d)‖ ≠ ‖a - κ * c‖ * r}
  have ho : IsOpen S := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hw : ∃ w : ℂ, c * w + d ≠ 0 ∧ ‖z - w‖ ≠ r := by
    by_cases hz : c * z + d = 0
    · have hc : c ≠ 0 := by
        intro hc
        have : d = 0 := by simpa [hc] using hz
        simp [hc, this] at hd
      refine ⟨z + (r / 2 : ℝ), ?_, ?_⟩
      · have : c * (z + (r / 2 : ℝ)) + d = c * (r / 2 : ℝ) := by linear_combination hz
        rw [this]
        exact mul_ne_zero hc (Complex.ofReal_ne_zero.2 (by positivity))
      · rw [sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
    · exact ⟨z, hz, by simpa using hr.ne⟩
  obtain ⟨w, hw, hwr⟩ := hw
  have hne : S.Nonempty := by
    refine ⟨(a * w + b) / (c * w + d), ?_⟩
    have t1 := div_mul_cancel₀ (a * w + b) hw
    have t2 := div_mul_cancel₀ (a * d - b * c) hw
    have e1 : a - (a * w + b) / (c * w + d) * c = (a * d - b * c) / (c * w + d) := by
      apply mul_right_cancel₀ hw
      linear_combination (-c) * t1 - t2
    have e2 : (a * d - b * c) / (c * w + d) * z + (b - (a * w + b) / (c * w + d) * d) =
        (a * d - b * c) / (c * w + d) * (z - w) := by
      apply mul_right_cancel₀ hw
      linear_combination (-d) * t1 + w * t2
    change ‖_‖ ≠ ‖_‖ * r
    rw [e1, e2, norm_mul]
    exact fun h => hwr (mul_left_cancel₀ (norm_ne_zero_iff.2 (div_ne_zero hd hw)) h)
  exact (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open ho hne

/-- Additions to the correction of a chart are additions to the field. -/
theorem pull_correction {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) {b u : ℂ → ℝ}
    (hb : ContinuousOn b (points V)) (hu : ContinuousOn u (points V)) (h : Fld U) :
    pullAdd V f b h + regular V u = pullAdd V f (fun z => b z + u z) h := by
  have hbu : ContinuousOn (fun z => b z + u z) (points V) := hb.add hu
  refine S03S2.fext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  rw [S03S2.add_app, hψ.apply hf.diff hf.inj hf.maps hb,
    hψ.apply hf.diff hf.inj hf.maps hbu, S03S2.reg_apply (S03S2.loc_cont hu), add_assoc,
    ← integral_add (S03S2.int_test (S03S2.loc_cont hb) φ) (S03S2.int_test (S03S2.loc_cont hu) φ)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z => (add_mul _ _ _).symm)

/-- The regular part of the transformed field has a cubic logarithmic growth at both old marks. -/
theorem regular_part_bound (q : ℝ) {a b c d : ℂ} (hd : a * d - b * c ≠ 0) {u : ℂ → ℝ}
    (hu : LogBound u) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, c * x + d ≠ 0 → a * x + b ≠ 0 →
      |q * Real.log ‖deriv (P10.mobiusLocal a b c d) x‖ + u (P10.mobiusLocal a b c d x)| ≤
        C * (logWeight a b x + logWeight c d x) := by
  obtain ⟨C, hC, h⟩ := hu
  set D := |Real.log ‖a * d - b * c‖| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  refine ⟨|q| * (D + 2) + 4 * C, by positivity, fun x hx hy => ?_⟩
  have hx' := norm_ne_zero_iff.2 hx
  have hy' := norm_ne_zero_iff.2 hy
  set X := |Real.log ‖a * x + b‖| with hX
  set Y := |Real.log ‖c * x + d‖| with hY
  have hX0 : 0 ≤ X := abs_nonneg _
  have hY0 : 0 ≤ Y := abs_nonneg _
  have wX : logWeight a b x = (1 + X) ^ 3 := rfl
  have wY : logWeight c d x = (1 + Y) ^ 3 := rfl
  have h1 : |Real.log ‖deriv (P10.mobiusLocal a b c d) x‖| ≤ D + 2 * Y := by
    rw [(P10.mobiusLocal_deriv a b c d x hx).deriv, norm_div, norm_pow,
      Real.log_div (norm_ne_zero_iff.2 hd) (pow_ne_zero _ hx'), Real.log_pow]
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_mul]
    norm_num
    rfl
  have h2 : |Real.log ‖P10.mobiusLocal a b c d x‖| ≤ X + Y := by
    unfold P10.mobiusLocal
    rw [norm_div, Real.log_div hy' hx']
    exact abs_sub _ _
  have h3 : |u (P10.mobiusLocal a b c d x)| ≤ C * (4 * ((1 + X) ^ 3 + (1 + Y) ^ 3)) := by
    refine (h _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    refine (pow_le_pow_left₀ (by positivity)
      (show _ ≤ (1 + X) + (1 + Y) by linarith) 3).trans ?_
    nlinarith [mul_nonneg (show 0 ≤ (1 + X) + (1 + Y) by positivity) (sq_nonneg (X - Y))]
  have h4 : D + 2 * Y ≤ (D + 2) * ((1 + X) ^ 3 + (1 + Y) ^ 3) := by
    have e1 : 1 + Y ≤ (1 + Y) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have e2 : 0 ≤ (1 + X) ^ 3 := by positivity
    nlinarith [mul_nonneg hD0 hY0]
  rw [wX, wY]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h5 := mul_le_mul_of_nonneg_left (h1.trans h4) (abs_nonneg q)
  nlinarith

theorem circleAverage_abs_le {u : ℂ → ℝ} {z : ℂ} {r M : ℝ} (hr : 0 < r)
    (hu : ContinuousOn u (sphere z r)) (h : ∀ x ∈ sphere z r, |u x| ≤ M) :
    |Real.circleAverage u z r| ≤ M := by
  refine Real.abs_circleAverage_le_circleAverage_abs.trans ?_
  refine Real.circleAverage_mono_on_of_le_circle (hu.abs.circleIntegrable hr.le) ?_
  rw [abs_of_pos hr]
  exact h

/-- **The local bound.** -/
theorem local_bound {q r : ℝ} {f : ST2.Sphere ≃ₜ ST2.Sphere} {h hnew : PlaneField}
    (hh : SphereGood h) (hf : ST2.IsMobius f) (hT : ST2.FieldTransform q f hnew h) (hr : 0 < r)
    (z₀ : ℂ) : ∃ δ > 0, ∃ M : ℝ, ∀ᵐ z ∂(volume : Measure ℂ), z ∈ ball z₀ δ →
      |LQGMetric.circleAvg hnew r z| ≤ M := by
  obtain ⟨g, u, hg, huc, hul, rfl⟩ := hh
  obtain ⟨a, b, c, d, hd, hf⟩ := hf
  obtain ⟨hab, hcd⟩ := coeff_ne hd
  obtain ⟨n, hn⟩ := exists_centre hd z₀ hr
  obtain ⟨k, e, hk, hinv⟩ := hg n
  generalize centre n = κ at hn hinv
  let c' := a - κ * c
  let d' := b - κ * d
  let F := P10.mobiusLocal a b c d
  let G := P10.mobiusLocal c d c' d'
  have hd' : c * d' - d * c' ≠ 0 := by
    have : c * d' - d * c' = -(a * d - b * c) := by simp only [c', d']; ring
    rw [this]
    exact neg_ne_zero.2 hd
  obtain ⟨A⟩ := mobius_analytic_circles c d c' d' z₀ hr hn
  let W : Window := P10.mobiusWindow c' d'
  have hsW : sphere z₀ r ⊆ points W := affine_ne_on_circle hn
  have hG : Conf G W ⊤ := P10.mobiusLocal_conf c d c' d' hd'
  have hF := P10.mobiusLocal_conf a b c d hd
  obtain ⟨δ, hδ, hK⟩ := (isCompact_sphere z₀ r).exists_cthickening_subset_open W.isOpen hsW
  let t := min (min δ A.delta) 1
  have ht : 0 < t := lt_min (lt_min hδ A.delta_pos) one_pos
  have htA : t ≤ A.delta := (min_le_left _ _).trans (min_le_right _ _)
  have ht1 : t ≤ 1 := min_le_right _ _
  have hKt : cthickening t (sphere z₀ r) ⊆ points W :=
    (cthickening_mono ((min_le_left _ _).trans (min_le_left _ _)) _).trans hK
  have hKc : IsCompact (cthickening t (sphere z₀ r)) := (isCompact_sphere z₀ r).cthickening
  obtain ⟨C, hC⟩ := (hKc.image_of_continuousOn
    (hG.diff.continuousOn.mono hKt)).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hmN : MapsTo G (cthickening t (sphere z₀ r)) (points (chartBall N)) := by
    intro w hw
    change dist (G w) 0 < (N : ℝ) + 1
    have hb := hC (mem_image_of_mem G hw)
    exact lt_of_le_of_lt hb (by linarith)
  obtain ⟨g', α, hg', hα, hkα⟩ := hk N
  obtain ⟨M₁, hM₁⟩ := family_reading_bound hg' A ht htA hr hG.diff hG.inj hKt hmN
  obtain ⟨M₂, hM₂⟩ := hKc.exists_bound_of_continuousOn
    (hα.comp (hG.diff.continuousOn.mono hKt) hmN)
  let O : Set ℂ := {x | c * x + d ≠ 0 ∧ a * x + b ≠ 0}
  let Lq : ℂ → ℝ := fun w => q * Real.log ‖deriv F w‖
  have hLq : ContinuousOn Lq (points (P10.mobiusWindow c d)) :=
    continuousOn_const.mul ((hF.diff.deriv (P10.mobiusWindow c d).isOpen).continuousOn.norm.log
      fun w hw => norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn
        (P10.mobiusWindow c d).isOpen hF.diff hF.inj hw))
  have hFO : MapsTo F O ({0}ᶜ : Set ℂ) := fun w hw => div_ne_zero hw.2 hw.1
  have hβ : ContinuousOn (fun w => Lq w + u (F w)) O :=
    (hLq.mono fun w hw => hw.1).add
      (huc.comp (hF.diff.continuousOn.mono fun w hw => hw.1) hFO)
  obtain ⟨C₃, hC₃, hb₃⟩ := regular_part_bound q hd hul
  obtain ⟨M₃, hM₃⟩ := average_bound hab hcd z₀ hr hC₃ hβ hb₃
  refine ⟨t, ht, M₁ + (M₃ + (M₂ + |e|)), ?_⟩
  filter_upwards [ae_affine_gap a b hab r, ae_affine_gap c d hcd r] with z hnum hden hz
  have hzt : ‖z - z₀‖ < t := by simpa [dist_eq_norm] using hz
  have hcn := affine_ne_on_circle hnum
  have hcd' := affine_ne_on_circle hden
  let V : Window := ⟨thickening t (sphere z₀ r) ∩ O, isOpen_thickening.inter
    ((isOpen_ne.preimage (by fun_prop : Continuous fun x : ℂ => c * x + d)).inter
      (isOpen_ne.preimage (by fun_prop : Continuous fun x : ℂ => a * x + b)))⟩
  have hVt : points V ⊆ cthickening t (sphere z₀ r) :=
    inter_subset_left.trans (thickening_subset_cthickening _ _)
  have hVO : points V ⊆ O := inter_subset_right
  have hVs : sphere z r ⊆ points V := by
    intro w hw
    refine ⟨mem_thickening_iff.2 ⟨w - (z - z₀), ?_, ?_⟩, hcd' w hw, hcn w hw⟩
    · rw [mem_sphere, dist_eq_norm] at hw ⊢
      rw [← hw]; congr 1; ring
    · rw [dist_eq_norm, sub_sub_cancel]; exact hzt
  have cF : Conf F V deletedPlane := ⟨hF.diff.mono fun w hw => (hVO hw).1,
    hF.inj.mono fun w hw => (hVO hw).1, fun w hw => (mem_deleted _).2 (hFO (hVO hw))⟩
  have cG : Conf G V deletedPlane := ⟨hG.diff.mono (hVt.trans hKt), hG.inj.mono (hVt.trans hKt),
    fun w hw => (mem_deleted _).2 (div_ne_zero (hVO hw).1 (hKt (hVt hw)))⟩
  have cN : Conf G V (chartBall N) := ⟨cG.diff, cG.inj, hmN.mono_left hVt⟩
  have hLV : ContinuousOn Lq (points V) := hLq.mono fun w hw => (hVO hw).1
  have hud : ContinuousOn u (points deletedPlane) := huc.mono fun w hw => (mem_deleted w).1 hw
  have hFG : ∀ w ∈ points V, (invChart κ ∘ G) w = F w := by
    intro w hw
    have h1 : c * w + d ≠ 0 := (hVO hw).1
    have h2 : c' * w + d' ≠ 0 := hKt (hVt hw)
    change κ + 1 / ((c * w + d) / (c' * w + d')) = (a * w + b) / (c * w + d)
    rw [one_div_div, eq_div_iff h1]
    have t := div_mul_cancel₀ (c' * w + d') h1
    linear_combination (norm := (simp only [c', d']; ring)) t
  have huG : ContinuousOn (fun w => α (G w)) (points V) := hα.comp cN.diff.continuousOn cN.maps
  have huF : ContinuousOn (fun w => u (F w)) (points V) := hud.comp cF.diff.continuousOn cF.maps
  have hrel := P11.pullAdd_of_relation cF hLV (hT deletedPlane V F cF fun w hw => by
    rw [hf]
    change (if c * w + d = 0 then pole else pt (F w)) = pt (F w)
    rw [ite_eq_right (hVO hw).1])
  have hchain : pullAdd V F Lq g = pullAdd V G Lq (S03F1.comp deletedPlane (invChart κ) g) := by
    unfold S03F1.comp
    rw [N4_6FieldCompose.pullAdd_comp (invChart_conf κ).diff (invChart_conf κ).inj
      (invChart_conf κ).maps continuousOn_const cG.diff cG.inj cG.maps hLV]
    exact (N21_2Fin.pullAdd_congr_window g hFG fun w _ => zero_add _).symm
  have k1 : ContinuousOn (fun w => Lq w + α (G w)) (points V) := hLV.add huG
  have k2 : ContinuousOn (fun w => (Lq w + α (G w)) + e) (points V) := k1.add continuousOn_const
  have hB : ContinuousOn (fun w => ((Lq w + α (G w)) + e) + u (F w)) (points V) := k2.add huF
  have hfield : restrictField V hnew =
      pullAdd V G (fun w => ((Lq w + α (G w)) + e) + u (F w)) g' := by
    rw [hrel, S03S2.rest_add le_top,
      S03S2.rest_reg le_top ((locInt_of_logBound huc hul).locallyIntegrableOn _),
      S03S2.pull_add cF hLV _ hud, S03S2.pull_rest cF le_top hLV, hchain, hinv,
      S03S2.pull_add cG hLV _ continuousOn_const, S03S2.pull_rest cG le_top hLV,
      ← S03S2.pull_rest cN le_top hLV, hkα, S03S2.pull_add cN hLV _ hα,
      pull_correction cN hLV huG, pull_correction cN k1 continuousOn_const,
      pull_correction cN k2 huF]
  obtain ⟨p, hp⟩ := circle_value hg' hB cN.diff cN.inj cN.maps hfield A ht htA hr hzt hVs
  have i1 : ContinuousOn (fun w => Lq w + u (F w)) (sphere z r) := (hLV.add huF).mono hVs
  have i2 : ContinuousOn (fun w => α (G w) + e) (sphere z r) :=
    (huG.add continuousOn_const).mono hVs
  have hsplit : Real.circleAverage (fun w => ((Lq w + α (G w)) + e) + u (F w)) z r =
      Real.circleAverage (fun w => Lq w + u (F w)) z r +
        Real.circleAverage (fun w => α (G w) + e) z r := by
    rw [← Real.circleAverage_fun_add (i1.circleIntegrable hr.le) (i2.circleIntegrable hr.le)]
    congr 1
    funext w
    ring
  rw [hp, hsplit]
  refine (abs_add_le _ _).trans (add_le_add (hM₁ p) ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · exact hM₃ z (mem_closedBall.2 ((mem_ball.1 hz).le.trans ht1)) hcd' hcn
  · refine circleAverage_abs_le hr i2 fun x hx => (abs_add_le _ _).trans ?_
    exact add_le_add (hM₂ x (hVt (hVs hx))) le_rfl

end CriticalFK.P240
