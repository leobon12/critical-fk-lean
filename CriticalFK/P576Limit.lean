import CriticalFK.P574Raw
import CriticalFK.P574Typical
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The cut raw windows in the units `r`, `(2/π²) r log r` converge to the cut Cauchy path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open S08 P574

/-- Law of the raw window from 0, cut at `κ`. -/
def winLaw (κ : ℕ) (r : ℝ) : Measure VectorPath :=
  raw.map fun x => cut κ (win r (perAt r) 0 x)
/-- Law of the Cauchy path, cut at `κ`. -/
def limLaw (κ : ℕ) : Measure VectorPath := rawVectorLaw.map (cut κ)

lemma translate_zero (p : VectorPath) : translateVector (0,0) p = p := by
  have H : ∃ q : VectorPath, ∀ t, vectorEval q t = ((0,0) : ℝ × ℝ) + vectorEval p t :=
    ⟨p,fun t => by simp⟩
  unfold translateVector
  rw [dite_eq_left H]
  refine path_ext fun t => ?_
  have h : vectorEval H.choose t = vectorEval p t := by rw [H.choose_spec t]; simp
  refine PiLp.ext fun a => ?_
  match a with
  | 0 => exact congrArg Prod.fst h
  | 1 => exact congrArg Prod.snd h

lemma limit_zero : rawLimitLaw (0,0) = rawVectorLaw := by
  unfold rawLimitLaw
  have : translateVector (0,0) = id := funext translate_zero
  rw [this, Measure.map_id]

instance vector_probability : IsProbabilityMeasure rawVectorLaw := by
  rw [← limit_zero]; exact P162.rawLimit_probability _
lemma measurable_cutWin (κ : ℕ) (r : ℝ) (st : ℕ) :
    Measurable fun x => cut κ (win r (perAt r) st x) :=
  (continuous_cut κ).measurable.comp (measurable_win _ _ _)
instance winLaw_probability (κ : ℕ) (r : ℝ) : IsProbabilityMeasure (winLaw κ r) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_cutWin κ r 0).aemeasurable).2 inferInstance
instance limLaw_probability (κ : ℕ) : IsProbabilityMeasure (limLaw κ) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_cut κ).measurable.aemeasurable).2 inferInstance

/-- The law of the Cauchy path. -/
def vecLaw : ProbabilityMeasure VectorPath := ⟨rawVectorLaw,inferInstance⟩
def limP (κ : ℕ) : ProbabilityMeasure VectorPath := ⟨limLaw κ,inferInstance⟩
def winP (κ : ℕ) (r : ℝ) : ProbabilityMeasure VectorPath := ⟨winLaw κ r,inferInstance⟩

/-- The raw path in its own clock. -/
def clockLaw (p : ℝ) : ProbabilityMeasure VectorPath := ⟨raw.map (rawSequencePath p (0,0)),
  (Measure.isProbabilityMeasure_map_iff (P162.measurable_rawSequencePath p _).aemeasurable).2
    inferInstance⟩

lemma clock_tendsto :
    Tendsto clockLaw atTop (𝓝 vecLaw) := by
  have h5 := P162.L5_10e_of P73.E3_3_of
  refine tendsto_of_seq_tendsto fun u hu => ?_
  let u' : ℕ → ℝ := fun n => if 1 < u n then u n else 2
  have hu' : u' =ᶠ[atTop] u := by
    filter_upwards [hu.eventually_gt_atTop 1] with n hn
    simp [u', hn]
  have h1 : ∀ n, 1 < u' n := fun n => by
    by_cases h : 1 < u n
    · simp only [u', h, ite_true]
    · simp only [u', h, ite_false]; norm_num
  have hw := h5.2.2.2.2.1 u' h1 ((tendsto_congr' hu').mpr hu) (fun _ => (0,0)) (0,0)
    tendsto_const_nhds
  rw [limit_zero] at hw
  have ht : Tendsto (clockLaw ∘ u') atTop
      (𝓝 vecLaw) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have h := hw.2.2 f
    simp only [raw_eq] at h
    exact h
  exact ht.congr' (hu'.mono fun n hn => congrArg clockLaw hn)

/-- The inverse of the peeling clock. -/
def clockInv (r : ℝ) : ℝ := if h : 100 ≤ r then (peeling_inverse h).choose else r

lemma clockInv_spec {r : ℝ} (h : 100 ≤ r) : F05.peelingTime (clockInv r) = r ∧
    r / 5 ≤ clockInv r := by
  simp only [clockInv, h, dite_true]
  exact ⟨(peeling_inverse h).choose_spec.1, (peeling_inverse h).choose_spec.2.1⟩

lemma clockInv_tendsto : Tendsto clockInv atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 5))
  filter_upwards [eventually_ge_atTop 100] with r hr using (clockInv_spec hr).2

lemma ratio_tendsto : Tendsto (fun r => clockInv r / perAt r) atTop (𝓝 1) := by
  have hpp : 0 < Real.pi := Real.pi_pos
  have hL : Tendsto (fun r => Real.log (clockInv r)) atTop atTop :=
    Real.tendsto_log_atTop.comp clockInv_tendsto
  have h1 : Tendsto (fun x : ℝ => 1 + Real.log (Real.pi^2/2) / x - Real.log x / x) atTop (𝓝 1) := by
    have ha : Tendsto (fun x : ℝ => Real.log (Real.pi^2/2) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hb : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa using (tendsto_const_nhds.add ha).sub hb
  have h2 := (h1.comp hL).inv₀ one_ne_zero
  rw [inv_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 100, hL.eventually_gt_atTop 0] with r hr hlq
  obtain ⟨hs,hq⟩ := clockInv_spec hr
  set Q := clockInv r with hQ
  have hQ0 : 0 < Q := by linarith
  have hlr : 0 < Real.log r := Real.log_pos (by linarith)
  have hr0 : 0 < r := by linarith
  have hr' : r * Real.log Q = Real.pi^2 / 2 * Q := by
    conv_lhs => rw [← hs]
    rw [F05.peelingTime, div_mul_cancel₀ _ hlq.ne']
  have he : Real.log r = Real.log (Real.pi^2/2) + Real.log Q - Real.log (Real.log Q) := by
    have : r = Real.pi^2/2 * Q / Real.log Q := hs.symm
    rw [this, Real.log_div (by positivity) hlq.ne', Real.log_mul (by positivity) hQ0.ne']
  have hratio : Q / perAt r = Real.log Q / Real.log r := by
    rw [div_eq_div_iff (by unfold perAt; positivity) hlr.ne']
    have : perAt r * Real.log Q = 2 / Real.pi^2 * (r * Real.log Q) * Real.log r := by
      unfold perAt; ring
    rw [mul_comm (Real.log Q), this, hr']
    field_simp
  rw [hratio, Function.comp_apply, ← inv_div]
  congr 1
  rw [he, ← hQ]
  field_simp
  ring

theorem winLaw_tendsto (κ : ℕ) :
    Tendsto (winP κ) atTop (𝓝 (limP κ)) := by
  let δ : ℝ → ProbabilityMeasure ℝ := fun a => ⟨Measure.dirac a,inferInstance⟩
  have hδ : Continuous δ := continuous_diracProba
  let F : ℝ × VectorPath → VectorPath := fun p => scal κ p.1 p.2
  have hF : Continuous F := continuous_scal κ
  have h1 : Tendsto (fun r => (δ (clockInv r / perAt r), clockLaw (clockInv r))) atTop
      (𝓝 (δ 1, vecLaw)) :=
    ((hδ.tendsto 1).comp ratio_tendsto).prodMk_nhds (clock_tendsto.comp clockInv_tendsto)
  have h2 := (ProbabilityMeasure.continuous_map hF).tendsto _ |>.comp
    ((ProbabilityMeasure.continuous_prod (α := ℝ) (β := VectorPath)).tendsto _ |>.comp h1)
  have hmap : ∀ (a : ℝ) (μ : Measure VectorPath) [IsProbabilityMeasure μ],
      ((Measure.dirac a).prod μ).map F = μ.map (scal κ a) := by
    intro a μ _
    rw [Measure.dirac_prod, Measure.map_map hF.measurable (by fun_prop)]
    rfl
  have hlim : (ProbabilityMeasure.prod (δ 1) vecLaw).map F = limP κ :=
    Subtype.ext ((ProbabilityMeasure.toMeasure_map _).trans (hmap 1 rawVectorLaw))
  rw [← hlim]
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 100] with r hr
  obtain ⟨hs,hq⟩ := clockInv_spec hr
  refine Subtype.ext (((ProbabilityMeasure.toMeasure_map _).trans
    (hmap _ (clockLaw (clockInv r) : Measure VectorPath))).trans ?_)
  change (raw.map (rawSequencePath (clockInv r) (0,0))).map _ = winLaw κ r
  have hsc : Measurable (scal κ (clockInv r / perAt r) : VectorPath → VectorPath) :=
    (hF.comp (by fun_prop : Continuous fun w : VectorPath => (clockInv r / perAt r, w))).measurable
  rw [Measure.map_map hsc (P162.measurable_rawSequencePath _ _)]
  unfold winLaw
  congr 1
  funext x
  exact (win_scale (by linarith) hs κ x).symm

end CriticalFK.P576
