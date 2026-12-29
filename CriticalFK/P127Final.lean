import CriticalFK.P127Env
import CriticalFK.P127Tilt
import CriticalFK.S06StatementsLower
import CriticalFK.S06

/-! P127: U4.9-positive, U4.9-uniform and L4.9. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P127
open CriticalFK.S06 CriticalFK.S04 MoT.Anc MoT.S03F1 MoT.S03S2

/-- Every disk field is above the field `Yo`, up to its constant. -/
theorem low_Gf (hW : U4_6_versions_repaired) {γ : ℝ} (hγ : γ ∈ Ioc gamma0 (2 : ℝ)) (hV : Measurable (shapePerimeter γ)) (s ε : ℝ) :
    ∀ᵐ ω ∂stripNoiseLaw, ENNReal.ofReal (Real.exp (-(xi0 * (qmax * Real.log 2 - cst γ s ω)))) * low dWin ε (Yo ω) ≤ low dWin ε (Gf γ s ω) := by
  refine weyl_low hW (f := fun ω z => (ufn γ ω.1 z - vb ω.1 (tau z)) + cst γ s ω) (M := fun ω => qmax * Real.log 2 - cst γ s ω)
    measurable_Yo ((measurable_Gf hV).comp (measurable_const.prodMk measurable_id)) loc_Yo (loc_Gf hV) ?_
    (Eventually.of_forall fun ω z hz => ?_) ε
  · filter_upwards [good_strip] with ω hb
    have c1 := cont_ufn γ hb
    have c2 : ContinuousOn (fun z => vb ω.1 (tau z)) (points dWin) := (cont_vb _).comp_continuousOn cont_tau
    have c3 : ContinuousOn (fun z => ufn γ ω.1 z - vb ω.1 (tau z)) (points dWin) := c1.sub c2
    refine ⟨c3.add continuousOn_const, ?_⟩
    rw [reg_add (loc_cont c3) (loc_cont continuousOn_const), ← add_assoc]
    have e : regular dWin (ufn γ ω.1) = regular dWin (fun z => vb ω.1 (tau z)) + regular dWin (fun z => ufn γ ω.1 z - vb ω.1 (tau z)) := by
      rw [← reg_add (loc_cont c2) (loc_cont c3)]
      exact reg_congr fun z _ => by ring
    show (S03F1.comp dWin uncayley ω.2 + regular dWin (ufn γ ω.1)) + regular dWin (fun _ => cst γ s ω) = _
    rw [e, ← add_assoc]
    rfl
  · have := ufn_ge hγ ω.1 hz
    linarith

/-- The perimeter constant is bounded below on the event that the perimeter of the shape is bounded. -/
theorem cst_ge {γ lo s B K : ℝ} (hγ : γ ∈ Ioc gamma0 (2 : ℝ)) (hlo : 0 < lo) (hs : lo ≤ s) (hb : 0 < boundaryScale γ) (hB : boundaryScale γ ≤ B)
    (hK : 0 < K) {ω : StripNoise} (h0 : 0 < shapePerimeter γ ω) (h1 : shapePerimeter γ ω < ENNReal.ofReal K) :
    -(2 / gamma0 * |Real.log (lo / B / K)|) ≤ cst γ s ω := by
  have g0 := gamma0_spec.1
  have hp : 0 < γ := g0.trans hγ.1
  have hB0 := hb.trans_le hB
  have v0 : 0 < (shapePerimeter γ ω).toReal := ENNReal.toReal_pos h0.ne' (h1.trans ENNReal.ofReal_lt_top).ne
  have v1 : (shapePerimeter γ ω).toReal ≤ K := ENNReal.toReal_le_of_le_ofReal hK.le h1.le
  have hs0 := hlo.trans_le hs
  have hx : lo / B / K ≤ s / boundaryScale γ / (shapePerimeter γ ω).toReal :=
    div_le_div₀ (by positivity) (div_le_div₀ hs0.le hs hb hB) v0 v1
  have hl := Real.log_le_log (by positivity) hx
  have h2 : 2 / γ ≤ 2 / gamma0 := div_le_div_of_nonneg_left zero_le_two g0 hγ.1.le
  unfold cst perimeterShift
  have h3 : -|Real.log (lo / B / K)| ≤ Real.log (s / boundaryScale γ / (shapePerimeter γ ω).toReal) := (neg_abs_le _).trans hl
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / γ by positivity)
  have h5 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (Real.log (lo / B / K)))
  linarith

theorem meas_perim (h : U4_2_untilted_limit) {γ : ℝ} (hγ : Subcritical γ ∨ γ = 2) : Measurable (shapePerimeter γ) :=
  (Measure.measurable_coe MeasurableSet.univ).comp (h.2.1 γ hγ).2.1

theorem version (hD : D4_6_proxy_repaired) {γ ε : ℝ} (hε : 0 < ε) (hV : Measurable (shapePerimeter γ)) :
    ParentLowerVersion γ ε (fun s ω => lowF dWin ε (Gf γ s ω)) := by
  refine ⟨(measurable_lowF hD dWin ε).comp (measurable_Gf hV), fun s _ => (shapeLaw_ac γ).ae_eq ?_⟩
  filter_upwards [good_strip, ae_of_ae_map ((measurable_Gf hV).comp (measurable_const.prodMk measurable_id)).aemeasurable
    (low_eq hD (loc_Gf (s := s) hV) conn_disk hε)] with ω h1 h2
  show lowF dWin ε (Gf γ s ω) = low dWin ε (chg γ dWin lch (S04.diskField γ s ω))
  rw [field_eq γ s h1]
  exact h2.symm

theorem parent_eq (hD : D4_6_proxy_repaired) {γ ε : ℝ} (hε : 0 < ε) (hV : Measurable (shapePerimeter γ)) {s : ℝ} (hs : 0 < s) :
    parentLower γ s ε =ᵐ[shapeLaw γ] fun ω => lowF dWin ε (Gf γ s ω) :=
  ((parentLower_of_exists γ ε ⟨_, version hD hε hV⟩).2 s hs).trans ((version hD hε hV).2 s hs).symm

theorem low_eq_Yo (hD : D4_6_proxy_repaired) {ε : ℝ} (hε : 0 < ε) : ∀ᵐ ω ∂stripNoiseLaw, low dWin ε (Yo ω) = lowF dWin ε (Yo ω) :=
  ae_of_ae_map measurable_Yo.aemeasurable (low_eq hD loc_Yo conn_disk hε)

theorem low_eq_Gf (hD : D4_6_proxy_repaired) {γ ε : ℝ} (hε : 0 < ε) (hV : Measurable (shapePerimeter γ)) (s : ℝ) :
    ∀ᵐ ω ∂stripNoiseLaw, low dWin ε (Gf γ s ω) = lowF dWin ε (Gf γ s ω) :=
  ae_of_ae_map ((measurable_Gf hV).comp (measurable_const.prodMk measurable_id)).aemeasurable (low_eq hD (loc_Gf (s := s) hV) conn_disk hε)

theorem sub_two : max gamma0 (√(8 / 3)) < 2 :=
  max_lt gamma0_spec.2.1 (by rw [Real.sqrt_lt' two_pos]; norm_num)

/-- **U4.9-positive.** -/
theorem U4_9_positive_of (h1 : CriticalFK.S06.D4_6_proxy_repaired) (h2 : CriticalFK.S06.U4_6_costs)
    (h3 : CriticalFK.S06.U4_6_versions_repaired) (h4 : CriticalFK.S04.U4_2_untilted_limit) : CriticalFK.S06.U4_9_positive := by
  intro lo hi hlo _ ε hε
  obtain ⟨γ₀, h5, h6⟩ := exists_between sub_two
  refine ⟨γ₀, ⟨(le_max_left _ _).trans_lt h5, h6⟩, fun γ hγ => ?_⟩
  have hS : Subcritical γ ∨ γ = 2 := (lt_or_eq_of_le hγ.2).imp (fun h => ⟨(le_max_right _ _).trans_lt (h5.trans hγ.1), h⟩) id
  have hV := meas_perim h4 hS
  have hg : γ ∈ Ioc gamma0 (2 : ℝ) := ⟨(le_max_left _ _).trans_lt (h5.trans hγ.1), hγ.2⟩
  have hpv := parentLower_of_exists γ ε ⟨_, version h1 hε hV⟩
  refine ⟨hpv, fun s hs => ⟨hpv.1.comp (measurable_const.prodMk measurable_id), ?_⟩⟩
  have hs0 := hlo.trans_le hs.1
  have hp : ∀ᵐ ω ∂stripNoiseLaw, 0 < lowF dWin ε (Gf γ s ω) := by
    filter_upwards [low_Gf h3 hg hV s ε, pos_Yo h1 h3 h2 hε, low_eq_Gf h1 hε hV s] with ω a b c
    rw [← c]
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' b.ne').trans_le a
  filter_upwards [(shapeLaw_ac γ).ae_le hp, parent_eq h1 hε hV hs0, hpv.2 s hs0] with ω a b c
  exact ⟨by rw [b]; exact a, c.le⟩

/-- **U4.9-uniform.** -/
theorem U4_9_uniform_of (h1 : CriticalFK.S06.D4_6_proxy_repaired) (h2 : CriticalFK.S06.U4_6_costs)
    (h3 : CriticalFK.S06.U4_6_versions_repaired) (h4 : CriticalFK.S04.U4_2_untilted_limit) (h5 : CriticalFK.S04.U4_2_unit_limit) :
    CriticalFK.S06.U4_9_uniform := by
  intro lo hi hlo _ ε hε
  obtain ⟨hcr, hlim, -⟩ := h5
  obtain ⟨γb, hγb, hbs⟩ := below_of_eventually ((hlim.eventually (lt_mem_nhds hcr)).and
    (hlim.eventually (ge_mem_nhds (show boundaryScaleCritical < 2 * boundaryScaleCritical by linarith)))) (max gamma0 (√(8 / 3))) sub_two
  obtain ⟨γ₁, hγ₁, hsub, htilt, htail⟩ := tilt_uniform h4 γb hγb.2
  have hg1 : gamma0 < γ₁ := (le_max_left _ _).trans_lt (hγb.1.trans hγ₁.1)
  set B := 2 * boundaryScaleCritical with hB
  have hbd : ∀ γ ∈ Ioc γ₁ (2 : ℝ), 0 < boundaryScale γ ∧ boundaryScale γ ≤ B := fun γ hγ => by
    unfold boundaryScale
    split_ifs with h
    · exact ⟨hcr, by rw [hB]; linarith⟩
    · exact hbs γ ⟨hγ₁.1.trans hγ.1, lt_of_le_of_ne hγ.2 h⟩
  refine ⟨γ₁, ⟨hg1, hγ₁.2⟩, fun η hη => ?_⟩
  obtain ⟨θ, hθ, hθt⟩ := htilt (η / 2) (by positivity)
  obtain ⟨K, hK, hKt⟩ := htail (θ / 2) (by positivity)
  have hYp : ∀ᵐ ω ∂stripNoiseLaw, 0 < lowF dWin ε (Yo ω) := by
    filter_upwards [pos_Yo h1 h3 h2 hε, low_eq_Yo h1 hε] with ω a b
    rwa [← b]
  obtain ⟨x, hx, hxt⟩ := small_set ((measurable_lowF h1 dWin ε).comp measurable_Yo) hYp (θ := θ / 2) (by positivity)
  set c0 := 2 / gamma0 * |Real.log (lo / B / K)| with hc0
  set e0 := Real.exp (-(xi0 * (qmax * Real.log 2 + c0))) with he0
  have he0p : 0 < e0 := Real.exp_pos _
  refine ⟨e0 * x, mul_pos he0p hx, fun γ hγ s hs => ?_⟩
  have hS : Subcritical γ ∨ γ = 2 := (lt_or_eq_of_le hγ.2).imp (fun h => ⟨hsub.1.trans hγ.1, h⟩) id
  have hV := meas_perim h4 hS
  have hg : γ ∈ Ioc gamma0 (2 : ℝ) := ⟨hg1.trans hγ.1, hγ.2⟩
  have hs0 := hlo.trans_le hs.1
  have k1 : shapeLaw γ {ω | parentLower γ s ε ω < ENNReal.ofReal (e0 * x)} ≤ shapeLaw γ {ω | lowF dWin ε (Gf γ s ω) < ENNReal.ofReal (e0 * x)} := by
    refine measure_mono_ae ?_
    filter_upwards [parent_eq h1 hε hV hs0] with ω a b
    show _ < _
    rw [← a]; exact b
  have k2 : stripNoiseLaw {ω | lowF dWin ε (Gf γ s ω) < ENNReal.ofReal (e0 * x)} ≤ ENNReal.ofReal θ := by
    have hsb : ∀ᵐ ω ∂stripNoiseLaw, ω ∈ {ω | lowF dWin ε (Gf γ s ω) < ENNReal.ofReal (e0 * x)} →
        ω ∈ {ω | ENNReal.ofReal K ≤ shapePerimeter γ ω} ∪ {ω | lowF dWin ε (Yo ω) < ENNReal.ofReal x} := by
      filter_upwards [low_Gf h3 hg hV s ε, low_eq_Yo h1 hε, low_eq_Gf h1 hε hV s, (h4.2.1 γ hS).2.2] with ω a1 a2 a3 a4 hω
      by_contra hc
      simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_lt] at hc
      have b1 := cst_ge hg hlo hs.1 (hbd γ hγ).1 (hbd γ hγ).2 hK a4.2.2.1 hc.1
      have b2 : e0 ≤ Real.exp (-(xi0 * (qmax * Real.log 2 - cst γ s ω))) := by
        refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ gamma0_spec.2.2.1.le))
        linarith
      rw [a2, a3] at a1
      refine absurd (show lowF dWin ε (Gf γ s ω) < _ from hω) (not_lt.2 (le_trans ?_ a1))
      rw [ENNReal.ofReal_mul he0p.le]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal b2) hc.2
    refine (measure_mono_ae hsb).trans ((measure_union_le _ _).trans ((add_le_add (hKt γ hγ) hxt).trans (le_of_eq ?_)))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  exact (k1.trans (hθt γ hγ _ k2)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).2 (by linarith))

/-- **L4.9.** -/
theorem L4_9_of (h1 : CriticalFK.S06.D4_6_proxy_repaired) (h2 : CriticalFK.S06.U4_6_costs)
    (h3 : CriticalFK.S06.U4_6_versions_repaired) (h4 : CriticalFK.S04.U4_2_untilted_limit) (h5 : CriticalFK.S04.U4_2_unit_limit) :
    CriticalFK.S06.L4_9 :=
  CriticalFK.S06.L4_9_of (U4_9_positive_of h1 h2 h3 h4) (U4_9_uniform_of h1 h2 h3 h4 h5)

end CriticalFK.P127
