import CriticalFK.P125Aem
import CriticalFK.P125Local
import CriticalFK.P125Unit
import CriticalFK.S06StatementsCostsLocal

/-! P125. The local connector costs of the pinned half-plane model under the endpoint tilt. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT MoT.S03F1
open scoped ENNReal Classical

namespace CriticalFK.P125
open S06 (scale boxCenter terminal connectorBox nodeCost mesh setCost windingCost localProxy xi0 Q0 chargeWeight modelProxy gamma0)
open S04 (pinnedLaw gaussianTilt semicircleAverage enlargedInterval)

lemma ex_ne_zero (x : ℝ) : ex x ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos x)).ne'

lemma ex_inv (x : ℝ) : (ex x)⁻¹ = ex (-x) := by
  unfold ex; rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg]

lemma quot_inv {a b : ℝ} {X L : ℝ≥0∞} (h : ex a * L ≤ X) : (X / ex b)⁻¹ ≤ ex (b - a) * L⁻¹ := by
  have h1 : ex (a - b) * L ≤ X / ex b := by
    rw [div_eq_mul_inv, ex_inv, sub_eq_add_neg, ex_add, mul_right_comm]
    exact mul_le_mul' h le_rfl
  refine (ENNReal.inv_le_inv.2 h1).trans (le_of_eq ?_)
  rw [ENNReal.mul_inv (.inl (ex_ne_zero _)) (.inl (ex_ne_top _)), ex_inv, neg_sub]

lemma comb {E a b : ℝ} {T : ℝ≥0∞} (h : E ≤ a + b) : 51 * ex E * T ≤ 51 * ex a * ex b * T := by
  refine (mul_le_mul' (mul_le_mul' le_rfl (ex_mono h)) le_rfl).trans (le_of_eq ?_)
  rw [ex_add]; ring

lemma log_scale (n : ℕ) : Real.log (128 * scale n) = Real.log 128 - ((n : ℝ) + 4) := by
  rw [Real.log_mul (by norm_num) (scale_pos n).ne', scale, Real.log_exp]; ring

lemma fac_ex (n : ℕ) (x : ℝ) (h : PlaneField) : ENNReal.ofReal (fac (128 * scale n) x h) =
    ex (xi0 * Q0 * (Real.log 128 - ((n : ℝ) + 4)) + xi0 * (√2 * inc (128 * scale n) x 4 0 h)) := by
  have hs := scale_pos n
  rw [fac, ex, Real.rpow_def_of_pos (by positivity), log_scale, ← Real.exp_add]
  congr 3; ring

lemma inc_split (n : ℕ) (x : ℝ) (h : PlaneField) :
    inc (scale n) x 4 0 h = inc (scale n) x (128 * scale n) x h + inc (128 * scale n) x 4 0 h := by
  unfold inc; ring

lemma semi_scale (n : ℕ) (x : ℝ) : ∀ᵐ h ∂wp, semicircleAverage (P96.T4 h) ((n : ℝ) + 4) x =
    √2 * (inc (scale n) x (128 * scale n) x h + inc (128 * scale n) x 4 0 h) := by
  filter_upwards [semi_ae ((n : ℝ) + 4) x] with h hh
  rw [hh, ← inc_split]; rfl

/-- The charges of the statement. -/
lemma charge {γ : ℝ} (h0 : gamma0 ∈ Ioo (0 : ℝ) 2) (hQ : LQGMetric.Q gamma0 = Q0) (h1 : gamma0 < γ) (h2 : γ ≤ 2) :
    2 ≤ LQGMetric.Q γ ∧ LQGMetric.Q γ ≤ Q0 := by
  have hγ : 0 < γ := h0.1.trans h1
  constructor
  · rw [LQGMetric.Q, div_add_div _ _ hγ.ne' two_ne_zero, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (γ - 2)]
  · rw [← hQ, LQGMetric.Q, LQGMetric.Q, div_add_div _ _ hγ.ne' two_ne_zero, div_add_div _ _ h0.1.ne' two_ne_zero,
      div_le_div_iff₀ (by positivity) (by linarith [h0.1])]
    have h3 : 0 ≤ (γ - gamma0) * (4 - gamma0 * γ) := by
      refine mul_nonneg (sub_nonneg.2 h1.le) ?_
      nlinarith [h0.1, h0.2]
    nlinarith

/-- The weight of the model proxy in the box. -/
lemma weight_le {γ : ℝ} (hc : 0 ≤ chargeWeight γ) (n : ℕ) (x : ℝ) {z : ℂ} (hz : z ∈ connectorBox n x) :
    ENNReal.ofReal ((2 : ℝ) ^ (xi0 * (Q0 - 2)) * (min 1 z.im) ^ (-chargeWeight γ)) ≤
      ex (xi0 * (Q0 - 2) * Real.log 2 + chargeWeight γ * (((n : ℝ) + 4) + Real.log 8)) := by
  have hs := scale_pos n
  have hs1 : scale n ≤ 1 := Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have h1 : scale n / 8 ≤ min 1 z.im := le_min (by linarith) (le_of_lt hz.2.1)
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.2 hc)) (by positivity)).trans (le_of_eq ?_))
  rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos (by positivity), ← Real.exp_add,
    Real.log_div hs.ne' (by norm_num), scale, Real.log_exp]
  congr 1; ring

lemma center_eq (n : ℕ) (x : ℝ) : boxCenter n x = aff (128 * scale n) (x : ℂ) (ctr 1 0) := by
  have := aff_ctr x x 1 (scale_pos n)
  rw [sub_self, zero_div, zero_div] at this
  simp only [ctr, Int.cast_zero, zero_div]
  rw [this, S06.boxCenter]; simp

lemma ring_image (n : ℕ) (x : ℝ) :
    aff (128 * scale n) (x : ℂ) '' {u : ℂ | 1 / 128 / 2 < dist u (ctr 1 0) ∧ dist u (ctr 1 0) < 3 * (1 / 128)} =
      {z | scale n / 2 < dist z (boxCenter n x) ∧ dist z (boxCenter n x) < 3 * scale n} ∧
    aff (128 * scale n) (x : ℂ) '' Metric.sphere (ctr 1 0) (1 / 128) = Metric.sphere (boxCenter n x) (scale n) ∧
    aff (128 * scale n) (x : ℂ) '' Metric.sphere (ctr 1 0) (2 * (1 / 128)) = Metric.sphere (boxCenter n x) (2 * scale n) := by
  have hs := scale_pos n
  have hρ : 0 < 128 * scale n := by positivity
  refine ⟨(aff_image hρ x (ctr 1 0) (Ioo (1 / 128 / 2) (3 * (1 / 128)))).trans ?_,
    (aff_image hρ x (ctr 1 0) {1 / 128}).trans ?_, (aff_image hρ x (ctr 1 0) {2 * (1 / 128)}).trans ?_⟩
  · ext z
    show (_ < dist z _ / _ ∧ dist z _ / _ < _) ↔ (_ < _ ∧ _ < _)
    rw [← center_eq, lt_div_iff₀ hρ, div_lt_iff₀ hρ]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  · ext z
    show dist z _ / _ = _ ↔ dist z _ = _
    rw [← center_eq, div_eq_iff hρ.ne']
    constructor <;> intro a <;> linarith
  · ext z
    show dist z _ / _ = _ ↔ dist z _ = _
    rw [← center_eq, div_eq_iff hρ.ne']
    constructor <;> intro a <;> linarith

lemma setCost_eq {D D' : ℂ → ℂ → ℝ≥0∞} {U A B : Set ℂ}
    (h : ∀ p : S06.InteriorPath U, S06.length D p.1 0 1 = S06.length D' p.1 0 1) : setCost D U A B = setCost D' U A B := by
  unfold S06.setCost
  exact iInf_congr fun p => by rw [h p]

/-- The two pointwise bounds. -/
theorem pointwise (hD : S06.D4_6_proxy_repaired) (n : ℕ) (x : ℝ) : ∀ᵐ h ∂wp,
    (setCost (localProxy hWin (restrictField hWin (P96.T4 h)))
        {z | scale n / 2 < dist z (boxCenter n x) ∧ dist z (boxCenter n x) < 3 * scale n}
        (Metric.sphere (boxCenter n x) (scale n)) (Metric.sphere (boxCenter n x) (2 * scale n)) /
        ex (xi0 * (semicircleAverage (P96.T4 h) ((n : ℝ) + 4) x - Q0 * ((n : ℝ) + 4))))⁻¹ ≤
      ex (-(xi0 * Q0 * Real.log 128)) * ex (xi0 * √2 * inc (scale n) x (128 * scale n) x h) *
        (setCost (localProxy Vw (evenFld Vw (rec (128 * scale n) x h)))
          {u : ℂ | 1 / 128 / 2 < dist u (ctr 1 0) ∧ dist u (ctr 1 0) < 3 * (1 / 128)}
          (Metric.sphere (ctr 1 0) (1 / 128)) (Metric.sphere (ctr 1 0) (2 * (1 / 128))))⁻¹ ∧
    ∀ γ : ℝ, 2 ≤ LQGMetric.Q γ → LQGMetric.Q γ ≤ Q0 →
      nodeCost (modelProxy γ (P96.T4 h)) n x /
        ex (xi0 * (semicircleAverage (P96.T4 h) ((n : ℝ) + 4) x - LQGMetric.Q γ * ((n : ℝ) + 4))) ≤
      51 * ex (xi0 * (Q0 - 2) * Real.log 2 + xi0 * (Q0 - 2) * Real.log 8 + xi0 * Q0 * Real.log 128) *
        ex (-(xi0 * √2) * inc (scale n) x (128 * scale n) x h) *
        tot (localProxy Vw (evenFld Vw (rec (128 * scale n) x h))) := by
  have hξ := hD.2.2.2.2.1
  have hs := scale_pos n
  have hρ : 0 < 128 * scale n := by positivity
  filter_upwards [chart hD hρ x, semi_scale n x] with h ⟨d, h1, h2⟩ h3
  rw [fac_ex] at h2
  have hch : Ch (localProxy hWin (restrictField hWin (P96.T4 h))) d (128 * scale n) x
    (ex (xi0 * Q0 * (Real.log 128 - ((n : ℝ) + 4)) + xi0 * (√2 * inc (128 * scale n) x 4 0 h))) := h2
  have hsc : ∀ {U A B : Set ℂ}, U ⊆ points Vw →
      setCost (localProxy Vw (evenFld Vw (rec (128 * scale n) x h))) U A B = setCost (ext d) U A B := fun hU =>
    setCost_eq fun p => by rw [length_ext]; exact h1 ⟨p.1, fun t ht => hU (p.2 t ht)⟩
  constructor
  · obtain ⟨e1, e2, e3⟩ := ring_image n x
    have h4 := set_ge hch hρ (A := Metric.sphere (ctr 1 0) (1 / 128)) (B := Metric.sphere (ctr 1 0) (2 * (1 / 128))) ring_box
    rw [e1, e2, e3] at h4
    refine (quot_inv h4).trans (le_of_eq ?_)
    rw [hsc ring_box, ← ex_add, h3]
    congr 2; ring
  · intro γ g1 g2
    have hc : 0 ≤ chargeWeight γ := mul_nonneg hξ.le (sub_nonneg.2 g2)
    have hbox : aff (128 * scale n) (x : ℂ) '' points Vw ⊆ points hWin := (box_eq n x).trans (box_half n x)
    have hdm := dm_weighted hch (w := fun z => ENNReal.ofReal ((2 : ℝ) ^ (xi0 * (Q0 - 2)) * (min 1 z.im) ^ (-chargeWeight γ)))
      (fun u hu => weight_le hc n x (box_eq n x ⟨u, hu, rfl⟩)) hbox
    have h5 := node_le (M := modelProxy γ (P96.T4 h)) hdm (mul_ne_zero (ex_ne_zero _) (ex_ne_zero _))
      (ENNReal.mul_ne_top (ex_ne_top _) (ex_ne_top _))
    have h6 : tot (localProxy Vw (evenFld Vw (rec (128 * scale n) x h))) = tot (ext d) :=
      Finset.sum_congr rfl fun q hq => hsc (fam_good hq).2
    have hcl : chargeWeight γ * Real.log 8 ≤ xi0 * (Q0 - 2) * Real.log 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hξ.le) (Real.log_nonneg (by norm_num))
    rw [div_eq_mul_inv, ex_inv, h6]
    refine (mul_le_mul' h5 le_rfl).trans ?_
    rw [← ex_add, show ∀ a b c e : ℝ≥0∞, a * (b * c) * e = a * (b * e) * c from fun a b c e => by ring, ← ex_add]
    refine comb ?_
    rw [h3]
    have hcw : chargeWeight γ = xi0 * (Q0 - LQGMetric.Q γ) := rfl
    have : chargeWeight γ * ((n : ℝ) + 4) = xi0 * (Q0 - LQGMetric.Q γ) * ((n : ℝ) + 4) := by rw [hcw]
    nlinarith

/-- **U4.6-costs, the local endpoint-tilted part.** -/
theorem U4_6_costs_whitney_of (hD : S06.D4_6_proxy_repaired) : S06.U4_6_costs_whitney := by
  intro B hB p hp
  have : IsProbabilityMeasure pinnedLaw := by
    rw [P96.pinnedLaw_eq]; exact (Measure.isProbabilityMeasure_map_iff P96.measurable_T4.aemeasurable).2 inferInstance
  have hrg := ring_good (ctr 1 0) (r := 1 / 128) (by norm_num)
  have push : ∀ F : Fld Vw → ℝ≥0∞, AEMeasurable F boxLaw → ∫⁻ T, F T ∂boxLaw = ∫⁻ h, F (evenFld Vw h) ∂wp := fun F hF =>
    lintegral_map' hF even_measurable.aemeasurable
  obtain ⟨C₁, hC₁, m1⟩ := main_moment (K := ex (-(xi0 * Q0 * Real.log 128))) (cost_aem hD hrg ring_box).inv
    (fun r hr => by
      rw [push _ ((cost_aem hD hrg ring_box).inv.pow_const r)]
      have := (unit_moments hD hrg ring_box hr).2
      simpa only [ENNReal.inv_rpow, ← ENNReal.rpow_neg, Pi.inv_apply] using this) (ex_ne_top _) (xi0 * √2) hB hp
  have ht : AEMeasurable (fun T => tot (localProxy Vw T)) boxLaw :=
    Finset.aemeasurable_fun_sum _ fun q hq => cost_aem hD (fam_good hq).1 (fam_good hq).2
  obtain ⟨C₂, hC₂, m2⟩ := main_moment
    (K := 51 * ex (xi0 * (Q0 - 2) * Real.log 2 + xi0 * (Q0 - 2) * Real.log 8 + xi0 * Q0 * Real.log 128)) ht
    (fun r hr => by
      rw [push _ (ht.pow_const r)]
      refine ne_top_of_le_ne_top (b := (fam.card : ℝ≥0∞) ^ r * ∑ q ∈ fam,
        ∫⁻ h, setCost (localProxy Vw (evenFld Vw h)) q.1 q.2.1 q.2.2 ^ r ∂wp) ?_ ?_
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr.le (ENNReal.natCast_ne_top _))
          (ENNReal.sum_ne_top.2 fun q hq => (unit_moments hD (fam_good hq).1 (fam_good hq).2 hr).1)
      · have mq : ∀ q ∈ fam, AEMeasurable (fun h => setCost (localProxy Vw (evenFld Vw h)) q.1 q.2.1 q.2.2 ^ r) wp :=
          fun q hq => ((cost_aem hD (fam_good hq).1 (fam_good hq).2).comp_measurable even_measurable).pow_const r
        rw [← lintegral_finsetSum' _ mq, ← lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hr.le (ENNReal.natCast_ne_top _))]
        exact lintegral_mono fun h => sum_rpow_le _ _ hr)
    (ENNReal.mul_ne_top (by norm_num) (ex_ne_top _)) (-(xi0 * √2)) hB hp
  obtain ⟨-, hγ₀, -, hQ, -⟩ := id hD
  refine ⟨(gamma0 + 2) / 2, ⟨by linarith [hγ₀.2], by linarith [hγ₀.2]⟩, (C₁ + C₂).toReal + 1, by positivity,
    fun γ hγ n x hx lam hlam => ?_⟩
  intro t N N₀ across
  obtain ⟨q1, q2⟩ := charge hγ₀ hQ (lt_trans (by linarith [hγ₀.2]) hγ.1) hγ.2
  have hle : ∀ C : ℝ≥0∞, C ≤ C₁ + C₂ → C ≤ ENNReal.ofReal ((C₁ + C₂).toReal + 1) := fun C hC => by
    refine hC.trans ?_
    rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨hC₁, hC₂⟩)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith
  have hac : gaussianTilt lam t x ≪ pinnedLaw := withDensity_absolutelyContinuous _ _
  have mN : ∀ Q : ℝ, Measurable fun h : PlaneField => ENNReal.ofReal (Real.exp (xi0 * (semicircleAverage h t x - Q * t))) := fun Q =>
    (Real.measurable_exp.comp (((P96.measurable_semicircle t x).sub_const _).const_mul _)).ennreal_ofReal
  have hev : ∀ x ∈ hWin, ∀ y ∈ hWin, AEMeasurable (fun g : PlaneField => localProxy hWin (restrictField hWin g) x y) pinnedLaw :=
    fun x _ y _ => (pin_eval hD x y).aemeasurable
  have hct := (pin_interior hD).mono fun g h => h.2.2.2.2.1
  have a1 : AEMeasurable across pinnedLaw := by
    refine AEMeasurable.div (aem_setCost hev hct ?_ ?_ Metric.isClosed_sphere.measurableSet
      Metric.isClosed_sphere.measurableSet) (mN Q0).aemeasurable
    · exact ring_open _ _ _
    · exact fun z hz => near_half (hz.2.trans (by linarith [scale_pos n]))
  have hwc : ContinuousOn (fun z : ℂ => ENNReal.ofReal ((2 : ℝ) ^ (xi0 * (Q0 - 2)) * (min 1 z.im) ^ (-chargeWeight γ)))
      (points hWin) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
      (ContinuousOn.rpow_const (by fun_prop) fun z hz => Or.inl (lt_min one_pos hz).ne'))
  have a2 : AEMeasurable (fun h => nodeCost (modelProxy γ h) n x / N h) pinnedLaw := by
    refine AEMeasurable.div (node_aem (fun a _ b _ => aem_wdist hev hct hwc a b) ?_ n x) (mN _).aemeasurable
    filter_upwards [pin_interior hD] with g hg
    exact P129.wdist_continuousOn hg hWin.isOpen hwc fun _ _ => ENNReal.ofReal_ne_top
  refine ⟨a1.mono_ac hac, a2.mono_ac hac, ?_, ?_⟩
  · refine (m1 n x hx lam hlam (fun h => across h ^ (-p)) (a1.pow_const _) ?_).trans (hle _ le_self_add)
    filter_upwards [pointwise hD n x] with h ⟨h1, _⟩
    rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow]
    exact ENNReal.rpow_le_rpow h1 hp.le
  · refine (m2 n x hx lam hlam (fun h => (nodeCost (modelProxy γ h) n x / N h) ^ p) (a2.pow_const _) ?_).trans
      (hle _ le_add_self)
    filter_upwards [pointwise hD n x] with h ⟨_, h2⟩
    exact ENNReal.rpow_le_rpow (h2 γ q1 q2) hp.le

end CriticalFK.P125
