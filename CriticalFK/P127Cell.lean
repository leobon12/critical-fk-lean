import CriticalFK.P127Free
import CriticalFK.P127Harm
import CriticalFK.S06StatementsProxy
import LQGMetric.Papers.GM.S1.FieldAux
import LQGMetric.Field.CircleAvgBridge
import CriticalFK.P127Circle

/-! P127: the annulus around a ball at its distance from the circle is cheaper than its radius with a
probability at most a power of the radius. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT QLE.Skel LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P127
open CriticalFK.S06 MoT.Anc MoT.S03F1 MoT.S03S2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem conn_disk : IsConnected (points dWin) := by
  rw [QLE.Gb.points_dWin]
  exact ⟨⟨0, Metric.mem_ball_self one_pos⟩, (convex_ball _ _).isPreconnected⟩

/-- The set cost of the unit annulus at `w`, `r`, divided by its scale. -/
def Xc (h : Ω → DistC) (w : ℂ) (r : ℝ) (ω : Ω) : ℝ≥0∞ :=
  setCost (fun u v => ENNReal.ofReal ((proxy (h ω)).1 (u, v))) ((fun u : ℂ => (r : ℂ) * u + w) '' univ)
    ((fun u : ℂ => (r : ℂ) * u + w) '' Metric.sphere 0 1) ((fun u : ℂ => (r : ℂ) * u + w) '' Metric.sphere 0 2) /
    ENNReal.ofReal (r ^ (xi0 * Q0) * Real.exp (xi0 * circleAvg (h ω) r w))

theorem Xc_moment (hC : U4_6_costs) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ w : ℂ, ∀ r > 0, AEMeasurable (Xc h w r) P ∧
      moment P (Xc h w r) (-1) ≤ ENNReal.ofReal C := by
  have ns : ∀ R : ℝ, 0 < R → ¬ (Metric.sphere (0 : ℂ) R).Subsingleton := fun R hR hs => by
    have h1 : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by simp [abs_of_pos hR]
    have h2 : (-R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by simp [abs_of_pos hR]
    have h3 := congrArg Complex.re (hs h1 h2)
    simp at h3
    linarith
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  obtain ⟨C, hC0, h⟩ := hC univ (Metric.sphere 0 1) (Metric.sphere 0 2) isOpen_univ isConnected_univ (isCompact_sphere _ _)
    (isCompact_sphere _ _) (isConnected_sphere hr 0 zero_le_one) (isConnected_sphere hr 0 zero_le_two) (subset_univ _) (subset_univ _)
    (Set.disjoint_left.2 fun x h1 h2 => by rw [mem_sphere_zero_iff_norm] at h1 h2; linarith) (ns 1 one_pos) (ns 2 two_pos) 1 one_pos
  refine ⟨C, hC0, fun P _ h' hh w r hr => ?_⟩
  obtain ⟨a, -, -, b, -⟩ := h P h' hh w r hr
  exact ⟨a, b⟩

theorem Xc_small [IsProbabilityMeasure P] {C : ℝ} {X : Ω → ℝ≥0∞} (mX : AEMeasurable X P) (h : moment P X (-1) ≤ ENNReal.ofReal C)
    {t : ℝ} (ht : 0 < t) : P {ω | X ω < ENNReal.ofReal t} ≤ ENNReal.ofReal (C * t) := by
  have h1 : {ω | X ω < ENNReal.ofReal t} ⊆ {ω | (ENNReal.ofReal t)⁻¹ ≤ X ω ^ (-1 : ℝ)} := fun ω hω => by
    show _ ≤ X ω ^ (-1 : ℝ)
    rw [ENNReal.rpow_neg_one]; exact ENNReal.inv_le_inv.2 (le_of_lt hω)
  have ht' := ENNReal.ofReal_pos.2 ht
  refine (measure_mono h1).trans ((meas_ge_le_lintegral_div (mX.pow_const _) (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.2 ht'.ne')).trans ?_)
  rw [ENNReal.div_eq_inv_mul, inv_inv, mul_comm, mul_comm C, ENNReal.ofReal_mul ht.le, mul_comm]
  exact mul_le_mul_right h _

omit [MeasurableSpace Ω] in
/-- The deterministic step. -/
theorem cross_ge {D E : ℂ → ℂ → ℝ≥0∞} {w : ℂ} {r a δ : ℝ} (hr : 0 < r) {h : Ω → DistC} {ω : Ω} {f : ℂ → ℝ}
    (hD : InteriorMetric (points dWin) D) (hE : InteriorMetric (points dWin) E)
    (hl : ∀ x ∈ points dWin, ∀ y ∈ points dWin, ENNReal.ofReal ((proxy (h ω)).1 (x, y)) ≤ D x y)
    (hw : ∀ p : InteriorPath (points dWin), length E p.1 0 1 = weightedLength D (fun z => ENNReal.ofReal (Real.exp (xi0 * f z))) p.1)
    (hB : Metric.closedBall w (2 * r) ⊆ points dWin) (h1 : ∀ y ∈ Metric.closedBall w (2 * r), δ * Real.log r ≤ f y)
    (h2 : δ * Real.log r ≤ circleAvg (h ω) r w) (h3 : ENNReal.ofReal (r ^ a) ≤ Xc h w r ω)
    (he : xi0 * δ + (a + (xi0 * Q0 + xi0 * δ)) = 1) : ENNReal.ofReal r ≤ cross E w r := by
  have hx := gamma0_spec.2.2.1
  have pw : ∀ b : ℝ, δ * Real.log r ≤ b → r ^ (xi0 * δ) ≤ Real.exp (xi0 * b) := fun b hb => by
    rw [Real.rpow_def_of_pos hr]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hb hx.le
    linarith
  set N := ENNReal.ofReal (r ^ (xi0 * Q0) * Real.exp (xi0 * circleAvg (h ω) r w)) with hN
  have hN0 : N ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have im : ∀ R : ℝ, Metric.sphere w (R * r) ⊆ (fun u : ℂ => (r : ℂ) * u + w) '' Metric.sphere 0 R := fun R x hx => by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    refine ⟨(x - w) / r, ?_, by field_simp; ring⟩
    rw [mem_sphere_zero_iff_norm, norm_div, ← dist_eq_norm, Metric.mem_sphere.1 hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    field_simp
  have s1 := setCost_le_cross (V := (fun u : ℂ => (r : ℂ) * u + w) '' univ) hD hl hr.le hB (by simpa using im 1) (im 2) (fun x _ => by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    exact ⟨(x - w) / r, mem_univ _, by field_simp; ring⟩)
  have s2 := cross_weight hE hw hr.le hB (c := ENNReal.ofReal (r ^ (xi0 * δ))) fun v hv => ENNReal.ofReal_le_ofReal (pw _ (h1 v hv))
  have s3 : ENNReal.ofReal (r ^ a) * N ≤ cross D w r := by
    refine le_trans ?_ s1
    rw [← ENNReal.div_mul_cancel hN0 ENNReal.ofReal_ne_top (b := setCost _ _ _ _)]
    exact mul_le_mul_left h3 N
  refine le_trans ?_ ((mul_le_mul_right s3 _).trans s2)
  have s4 : ENNReal.ofReal (r ^ (xi0 * Q0) * r ^ (xi0 * δ)) ≤ N :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pw _ h2) (by positivity))
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (mul_le_mul_right s4 _) _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr, ← Real.rpow_add hr,
    ← Real.rpow_add hr, he, Real.rpow_one]

/-- The estimate for one cell. -/
theorem cell_bound (hD : D4_6_proxy_repaired) (hW : U4_6_versions_repaired) (hC : U4_6_costs) :
    ∃ C κ' : ℝ, 0 < C ∧ 0 < κ' ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
      IsNormalizedWPGFF h P → ∀ (w : ℂ) (r : ℝ), 0 < r → r < 1 → (∀ z ∈ Metric.closedBall w (3 * r), ‖z‖ ≤ 1 - r) →
      (P.prod gam) {p | cross (localProxy dWin (Fs h p)) w r < ENNReal.ofReal r} ≤ ENNReal.ofReal (C * r ^ κ') := by
  obtain ⟨-, -, hx, hxQ⟩ := gamma0_spec
  obtain ⟨C1, hC1, hharm⟩ := harm_tail
  obtain ⟨C2, hC2, hcost⟩ := Xc_moment hC
  set a : ℝ := (1 - xi0 * Q0) / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set δ : ℝ := a / (2 * xi0) with hδ
  have hδ0 : 0 < δ := by positivity
  have he : xi0 * δ + (a + (xi0 * Q0 + xi0 * δ)) = 1 := by
    have : xi0 * δ = a / 2 := by rw [hδ]; field_simp
    rw [this, ha]; ring
  refine ⟨C1 + 1 + C2, min (δ ^ 2 / 2) a, by positivity, lt_min (by positivity) ha0, fun {Ω} _ P _ h hh w r hr hr1 hw => ?_⟩
  have mh : Measurable h := hh.1.measurable
  have fh : IsFree ⊤ kerC P h := (free_plane_iff mh).2 hh.1
  have hB3 : Metric.closedBall w (3 * r) ⊆ points dWin := fun z hz => mem_disk.2 (by linarith [hw z hz])
  have hB : Metric.closedBall w (2 * r) ⊆ points dWin := (Metric.closedBall_subset_closedBall (by linarith)).trans hB3
  obtain ⟨H, hH, -, hHe⟩ := CircleAvg.exists_isGFFCircleAverage_normalized hh
  obtain ⟨mX, hX⟩ := hcost P h hh w r hr
  let A1 : Set Seq := {x | ∃ y ∈ Metric.closedBall w (2 * r), (√2)⁻¹ * Yf x y < δ * Real.log r}
  let A2 : Set Ω := {ω | H r w ω ≤ δ * Real.log r}
  let A3 : Set Ω := {ω | Xc h w r ω < ENNReal.ofReal (r ^ a)}
  -- the almost sure facts
  have q1 := ae_of_ae_map ((measurable_rest mh).comp measurable_fst).aemeasurable ((local_spec hD).2.1 dWin _ (loc_fst mh fh) conn_disk)
  have q2 := ae_of_ae_map (measurable_Fs mh).aemeasurable ((local_spec hD).2.1 dWin _ (loc_Fs mh fh) conn_disk)
  have q3 := hW (P.prod gam) dWin (fun p => restrictField dWin (h p.1)) (Fs h) (fun p => hv p.2)
    ((measurable_rest mh).comp measurable_fst) (measurable_Fs mh) (loc_fst mh fh) (loc_Fs mh fh)
    (reg_ae.mono fun p hp => ⟨cont_hv hp, rfl⟩)
  have q4 : ∀ᵐ p ∂P.prod gam, ∀ z ∈ dWin, ∀ w ∈ dWin, localProxy dWin (restrictTo dWin (h p.1)) z w = (proxy (h p.1)).internal dWin z w :=
    Measure.quasiMeasurePreserving_fst.ae (((local_spec hD).1 dWin).2 P h (GM.isGFFPlusCont_of_normalized hh))
  have q5 : ∀ᵐ p ∂P.prod gam, H r w p.1 = circleAvg (h p.1) r w := Measure.quasiMeasurePreserving_fst.ae (hHe r hr w)
  have hsub : ∀ᵐ p ∂P.prod gam, p ∈ {p | cross (localProxy dWin (Fs h p)) w r < ENNReal.ofReal r} →
      p ∈ (univ ×ˢ A1) ∪ (A2 ×ˢ univ ∪ A3 ×ˢ univ) := by
    filter_upwards [q1, q2, q3, q4, q5] with p p1 p2 p3 p4 p5 hp
    by_contra hc
    simp only [mem_union, mem_prod, mem_univ, true_and, and_true, not_or] at hc
    obtain ⟨c1, c2, c3⟩ := hc
    refine absurd hp (not_lt.2 (cross_ge (h := h) (ω := p.1) (f := hv p.2) hr p1 p2 (fun x hx y hy => ?_) p3 hB (fun y hy => ?_) ?_ (not_lt.1 c3) he))
    · show _ ≤ localProxy dWin (restrictField dWin (h p.1)) x y
      rw [MoT.S03F2.restrictField_eq_restrictTo, p4 x hx y hy]
      refine le_trans (le_of_eq ?_) (MetricGeometry.edist_le_internalEDist _ _ _)
      rw [edist_dist]; rfl
    · by_contra hlt; exact c1 ⟨y, hy, not_le.1 hlt⟩
    · rw [← p5]; exact (not_le.1 c2).le
  refine (measure_mono_ae hsub).trans ?_
  have b1 : gam A1 ≤ _ := hharm δ hδ0 w r hr hr1 hw
  have b2 : P A2 ≤ _ := circle_tail hH hr
    (by linarith [hw w (Metric.mem_closedBall_self (by positivity))]) hδ0.le
  have b3 : P A3 ≤ _ := Xc_small mX hX (Real.rpow_pos_of_pos hr a)
  refine (measure_union_le _ _).trans ((add_le_add le_rfl (measure_union_le _ _)).trans ?_)
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one, mul_one]
  refine (add_le_add b1 (add_le_add b2 b3)).trans ?_
  have m1 : r ^ (δ ^ 2 / 2) ≤ r ^ min (δ ^ 2 / 2) a := Real.rpow_le_rpow_of_exponent_ge hr hr1.le (min_le_left _ _)
  have m2 : r ^ a ≤ r ^ min (δ ^ 2 / 2) a := Real.rpow_le_rpow_of_exponent_ge hr hr1.le (min_le_right _ _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have n1 := mul_le_mul_of_nonneg_left m1 hC1.le
  have n2 := mul_le_mul_of_nonneg_left m2 hC2.le
  linarith

end CriticalFK.P127
