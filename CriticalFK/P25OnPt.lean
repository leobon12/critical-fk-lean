import CriticalFK.P25MeanPt

/-! P25, existence: the nodes whose cells contain a fixed point; the mean identity at the point. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P25

/-- **The mean of the new values at a point is the old value.** -/
theorem mean_pt {S : Spl} {x : ℝ × ℝ} {B : ℝ} (hS : S.Ok x B) {w : ℂ} (hw : w ∈ H) :
    Integrable (fun c => S.M c w) S.law ∧ ∫ c, S.M c w ∂S.law = two x.1 x.2 w := by
  have hpr := hS.prob
  obtain ⟨Φ, h0, h1, h2⟩ := exists_bump hw
  have hro : ∀ c, IsOpen (S.reg c) := fun c =>
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (hS.gd i c).V_open
  have hae : ∀ᵐ c ∂S.law, |S.M c w| ≤ B ∧
      Tendsto (fun n => ∫ z in S.reg c, S.M c z * Φ n z) atTop (𝓝 (S.M c w)) ∧
      ∀ n, |∫ z in S.reg c, S.M c z * Φ n z| ≤ B := by
    filter_upwards [hS.val, hS.hit w hw] with c hc hwc
    have hb : ∀ z ∈ S.reg c, |S.M c z| ≤ B := fun z hz => by
      simp only [Spl.reg, mem_iUnion] at hz
      obtain ⟨i, hi, v, hv, rfl⟩ := hz
      rw [hc i hi v hv, abs_le]
      exact two_mem hv (abs_le.1 (hS.bd i).1) (abs_le.1 (hS.bd i).2)
    refine ⟨hb w hwc, bump_lim h0 h1 h2 (hro c) hwc (hS.mM c) ?_, fun n => ?_⟩
    · have hwc' := hwc
      simp only [Spl.reg, mem_iUnion] at hwc'
      obtain ⟨i, hi, hwi⟩ := hwc'
      have hO := (hS.gd i c).V_open.mem_nhds hwi
      have e : S.M c =ᶠ[𝓝 w] fun z => two (S.lr i).1 (S.lr i).2 (iv (S.kid i c) z) := by
        filter_upwards [hO] with z hz
        have := hc i hi _ (iv_mem hz).1
        rwa [(iv_mem hz).2] at this
      refine ContinuousAt.congr ?_ e.symm
      exact ((continuousOn_two _ _).continuousAt (QuantumZipper.isOpen_H.mem_nhds (iv_mem hwi).1)).comp
        ((hS.gd i c).cont_iv.continuousAt hO)
    · have hΦi : Integrable (Φ n : ℂ → ℝ) :=
        (Φ n).continuous.integrable_of_hasCompactSupport (Φ n).hasCompactSupport
      have hB0 : 0 ≤ B := (abs_nonneg _).trans hS.bx.1
      rw [← Real.norm_eq_abs]
      calc _ ≤ ∫ z in S.reg c, B * Φ n z := by
            refine norm_integral_le_of_norm_le (hΦi.const_mul B).integrableOn ?_
            refine (ae_restrict_iff' (hro c).measurableSet).2 (ae_of_all _ fun z hz => ?_)
            rw [norm_mul, Real.norm_of_nonneg (h0 n z)]
            exact mul_le_mul_of_nonneg_right (hb z hz) (h0 n z)
        _ ≤ ∫ z, B * Φ n z := setIntegral_le_integral (hΦi.const_mul B)
            (ae_of_all _ fun z => mul_nonneg hB0 (h0 n z))
        _ = B := by rw [integral_const_mul, h1, mul_one]
  have hlim : ∀ᵐ c ∂S.law, Tendsto (fun n => ((∫ z in S.reg c, S.M c z * Φ n z : ℝ) : ℂ)) atTop
      (𝓝 ((S.M c w : ℝ) : ℂ)) := by
    filter_upwards [hae] with c hc using (Complex.continuous_ofReal.tendsto _).comp hc.2.1
  have hm := aestronglyMeasurable_of_tendsto_ae _ (fun n => (mean_test hS (Φ n)).1) hlim
  have hmr : AEStronglyMeasurable (fun c => S.M c w) S.law :=
    (Complex.continuous_re.comp_aestronglyMeasurable hm).congr (ae_of_all _ fun c => Complex.ofReal_re _)
  refine ⟨Integrable.of_bound hmr B (hae.mono fun c hc => by rw [Real.norm_eq_abs]; exact hc.1), ?_⟩
  have h3 := tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (mean_test hS (Φ n)).1) (integrable_const _) (fun n => by
      filter_upwards [hae] with c hc
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hc.2.2 n) hlim
  simp only [(mean_test hS (Φ _)).2] at h3
  have h4 := (Complex.continuous_ofReal.tendsto _).comp
    (bump_lim h0 h1 h2 QuantumZipper.isOpen_H hw (measurable_two x.1 x.2)
      ((continuousOn_two _ _).continuousAt (QuantumZipper.isOpen_H.mem_nhds hw)))
  have h5 := tendsto_nhds_unique h3 h4
  have h6 : ∫ c, ((S.M c w : ℝ) : ℂ) ∂S.law = ((∫ c, S.M c w ∂S.law : ℝ) : ℂ) := integral_ofReal
  exact Complex.ofReal_injective (h6.symm.trans h5)

namespace Tr
variable {T : Tr} {B : ℝ}

/-- The cell of the node contains the point. -/
def on (T : Tr) (z : ℂ) (ν : Nd) (ω : Om) : Prop := ω ∈ T.ex ν ∧ z ∈ V (T.ch ν ω)

/-- The value of the node at the point. -/
def va (T : Tr) (z : ℂ) (ν : Nd) (ω : Om) : ℝ :=
  if T.on z ν ω then two (T.vl ν).1 (T.vl ν).2 (iv (T.ch ν ω) z) else 0

theorem Ok.on_cons (h : T.Ok B) {z : ℂ} {i : Ix} {ν : Nd} {ω : Om} : T.on z (i :: ν) ω ↔
    T.on z ν ω ∧ ω ν ∈ (T.S ν).ok i ∧ iv (T.ch ν ω) z ∈ V ((T.S ν).kid i (ω ν)) := by
  unfold on
  rw [h.V_cons]
  constructor
  · rintro ⟨h1, w, hw, rfl⟩
    have hwH := ((h ν).gd i _).V_sub hw
    exact ⟨⟨h1.1, w, hwH, rfl⟩, h1.2, by rw [(h.gd ν ω).iv_coord hwH]; exact hw⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h3⟩, _, h4, (iv_mem h2).2⟩

theorem Ok.iv_cons (h : T.Ok B) {z : ℂ} {i : Ix} {ν : Nd} {ω : Om} (hz : T.on z (i :: ν) ω) :
    localCoord ((T.S ν).kid i (ω ν)) (iv (T.ch (i :: ν) ω) z) = iv (T.ch ν ω) z := by
  obtain ⟨-, w, hw, rfl⟩ := hz
  rw [(h.gd _ ω).iv_coord hw]
  show _ = iv (T.ch ν ω) (localCoord (T.ch ν ω ∘ (T.S ν).kid i (ω ν)) w)
  rw [comp_coord ((h ν).gd i _) hw, (h.gd ν ω).iv_coord (((h ν).gd i _).coe hw).1]

theorem Ok.mon (h : T.Ok B) (z : ℂ) (ν : Nd) : MeasurableSet {ω | T.on z ν ω} :=
  (h.mex ν).inter ((measurable_id.prodMk measurable_const)
    (meas_image (h.gd ν) (h.mch ν) QuantumZipper.isOpen_H.measurableSet subset_rfl))

theorem Ok.mva (h : T.Ok B) (z : ℂ) (ν : Nd) : Measurable (T.va z ν) := by
  have h1 := (meas_mean (h.gd ν) (h.mch ν) (measurable_two (T.vl ν).1 (T.vl ν).2)).comp
    (measurable_id.prodMk (measurable_const (a := z)))
  have e : T.va z ν = fun ω => if T.on z ν ω then ((V (T.ch ν ω)).indicator
      (fun y => two (T.vl ν).1 (T.vl ν).2 (iv (T.ch ν ω) y)) z) else 0 := by
    funext ω
    unfold va
    by_cases ho : T.on z ν ω
    · rw [ite_eq_left ho, ite_eq_left ho, indicator_of_mem ho.2]
    · rw [ite_eq_right ho, ite_eq_right ho]
  rw [e]
  exact Measurable.ite (h.mon z ν) h1 measurable_const

theorem Ok.va_le (h : T.Ok B) (z : ℂ) (ν : Nd) (ω : Om) : |T.va z ν ω| ≤ B := by
  unfold va
  split_ifs with ho
  · exact abs_le.2 (two_mem (iv_mem ho.2).1 (abs_le.1 (h ν).bx.1) (abs_le.1 (h ν).bx.2))
  · rw [abs_zero]; exact h.B_nonneg

/-- Almost sure statements can be checked by resampling one curve. -/
theorem Ok.ae_resample (h : T.Ok B) (μ : Nd) {A : Set Om} (hA : MeasurableSet A)
    (h0 : ∀ ω, ∀ᵐ c ∂(T.S μ).law, Function.update ω μ c ∈ A) : ∀ᵐ ω ∂T.P, ω ∈ A := by
  have hP := h.prob
  have hi : Integrable (Aᶜ.indicator fun _ => (1 : ℂ)) T.P :=
    (integrable_const _).indicator hA.compl
  have h1 := h.resample μ hi fun ω => integral_eq_zero_of_ae (by
    filter_upwards [h0 ω] with c hc
    exact indicator_of_notMem (notMem_compl_iff.2 hc) _)
  rw [integral_indicator hA.compl, setIntegral_const] at h1
  have h2 : T.P.real Aᶜ = 0 := by simpa using h1
  exact (measureReal_eq_zero_iff).1 h2

end Tr
end CriticalFK.P25
