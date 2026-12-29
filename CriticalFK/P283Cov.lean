import CriticalFK.P99Critical
import CriticalFK.P87Critical
import CriticalFK.P98Values

/-! P283: the two measures of one good field under ALL dilations at once, below and at the critical value. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
set_option autoImplicit false
namespace CriticalFK.P283
open CriticalFK.S04 CriticalFK.P99 CriticalFK.P87

theorem Q_two : Q 2 = 2 := by unfold Q QuantumZipper.Qc; norm_num

/-! ## Boundary -/

/-- The dilation as a collar. -/
def dilCollar (r : ℝ) (hr : 0 < r) : Collar hWin hWin {0}ᶜ {0}ᶜ where
  map := mulChart (r : ℂ)
  inv := fun w => (r : ℂ)⁻¹ * w
  edge := fun x => r * x
  extension := univ
  extension_open := isOpen_univ
  extension_contains := subset_univ _
  analytic := fun z _ => analyticAt_const.mul analyticAt_id
  injective := fun z _ w _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h
  inverse := fun z _ => by
    show (r : ℂ)⁻¹ * ((r : ℂ) * z) = z
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne'), one_mul]
  inverse_analytic := fun z _ => analyticAt_const.mul analyticAt_id
  edge_chart := S03A6B.chart_half hr
  edge_values := fun x _ => by show (r : ℂ) * (x : ℂ) = ((r * x : ℝ) : ℂ); push_cast; ring
  edge_derivative := fun x _ => by
    have h : deriv (mulChart (r : ℂ)) (x : ℂ) = r := by
      show deriv (fun z : ℂ => (r : ℂ) * z) (x : ℂ) = r
      simp
    rw [h]; exact ⟨by simpa using hr, by simp⟩

theorem conf_mul {r : ℝ} (hr : 0 < r) : Conf (mulChart (r : ℂ)) hWin hWin := (S03A6B.chart_half hr).1

theorem chg_two (r : ℝ) (h : HField) :
    chg 2 hWin (mulChart (r : ℂ)) h = chargedField (V := hWin) 2 (mulChart (r : ℂ)) (fun _ => 0) h := by
  unfold chg chargedField corr
  simp only [Q_two, add_zero]

/-- A field whose boundary measure is a true limit, at the parameter `γ ≤ 2`. -/
def EGood (γ : ℝ) (h : HField) : Prop :=
  (γ ∈ Ioo (0 : ℝ) 2 ∧ Sk03.EdgeGood γ {0}ᶜ h) ∨
    (γ = 2 ∧ (∀ n, Sk03.EdgeGood (par n) {0}ᶜ h) ∧ BoundarySequenceLimit {0}ᶜ par h (boundaryCritical hWin {0}ᶜ h))

theorem par_mem (n : ℕ) : par n ∈ Ioo (0 : ℝ) 2 := P47.nearParameter_mem _

theorem initial_two (h : HField) : boundaryInitial 2 {0}ᶜ h = boundaryCritical hWin {0}ᶜ h := by
  unfold boundaryInitial; rw [ite_eq_left rfl]

theorem initial_lt {γ : ℝ} (hγ : γ ≠ 2) (h : HField) : boundaryInitial γ {0}ᶜ h = boundaryBelow γ {0}ᶜ h := by
  unfold boundaryInitial; rw [ite_eq_right hγ]

theorem critical_dil {r : ℝ} (hr : 0 < r) {h : HField} (hg : ∀ n, Sk03.EdgeGood (par n) {0}ᶜ h)
    (H : BoundarySequenceLimit {0}ᶜ par h (boundaryCritical hWin {0}ᶜ h)) :
    boundaryCritical hWin {0}ᶜ (chg 2 hWin (mulChart (r : ℂ)) h) =
      boundaryPull (dilCollar r hr) (boundaryCritical hWin {0}ᶜ h) := by
  have hi := collar_edge_inj S03A6B.flat0 (dilCollar r hr)
  have hL : ContinuousOn (fun x : ℝ => Real.log ‖deriv (dilCollar r hr).map (x : ℂ)‖ / 2) ({0}ᶜ : Set ℝ) :=
    ((collar_log_cont (dilCollar r hr)).comp Complex.continuous_ofReal.continuousOn
      fun x hx => Or.inr (mem_image_of_mem _ hx)).div_const 2
  have hm : ∀ n K, IsCompact K → K ⊆ ({0}ᶜ : Set ℝ) → boundaryBelow (par n) {0}ᶜ h K < ⊤ :=
    fun n K hK hKI => below_fin (par_mem n).2 h hK hKI
  have h1 := vague_weight hi.openV (fun k => pull_off hi.openV (boundaryBelow (par k) {0}ᶜ h))
    (fun k K hK hKV => hi.pull_finite (hm k) hK hKV) (hi.vg ⟨H.1, H.2.1, H.2.2⟩) (residual_tendsto tendsto_par) hL
  refine critical_eq (μ := boundaryPull (dilCollar r hr) (boundaryCritical hWin {0}ᶜ h)) ?_
  have e := fun n => (congrArg (boundaryBelow (par n) {0}ᶜ) (chg_two r h)).trans
    (edge_step (par_mem n) S03A6B.flat0 (hg n) (dilCollar r hr))
  refine ⟨h1.1, h1.2.1, fun f hf hc hs => ?_⟩
  simp only [e]
  exact h1.2.2 f hf hc hs

theorem below_dil {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {r : ℝ} (hr : 0 < r) {h : HField} (H : Sk03.EdgeGood γ {0}ᶜ h) :
    boundaryBelow γ {0}ᶜ (chg γ hWin (mulChart (r : ℂ)) h) = boundaryPull (dilCollar r hr) (boundaryBelow γ {0}ᶜ h) := by
  have hi := collar_edge_inj S03A6B.flat0 (dilCollar r hr)
  obtain ⟨-, -, -, h4⟩ := S03A4.edge_chart hγ S03A6B.flat0 H (S03A6B.chart_half hr)
  refine hi.eq_pull ?_ fun B hB hBm => ?_
  · show (ENNReal.ofReal (gap γ))⁻¹ * edgeLen γ {0}ᶜ _ ({0}ᶜ)ᶜ = 0
    rw [(edgeLen_local γ _).1, mul_zero]
  · exact congrArg ((ENNReal.ofReal (gap γ))⁻¹ * ·) (h4 B hB hBm)

theorem initial_off {γ : ℝ} {h : HField} (H : EGood γ h) : boundaryInitial γ {0}ᶜ h {0} = 0 := by
  suffices key : boundaryInitial γ {0}ᶜ h ({0}ᶜ)ᶜ = 0 by rwa [compl_compl] at key
  rcases H with ⟨h1, -⟩ | ⟨rfl, -, h2⟩
  · rw [initial_lt h1.2.ne]
    show (ENNReal.ofReal (gap γ))⁻¹ * edgeLen γ {0}ᶜ _ ({0}ᶜ)ᶜ = 0
    rw [(edgeLen_local γ _).1, mul_zero]
  · rw [initial_two]; exact h2.1

/-- **The boundary measure under all dilations.** -/
theorem initial_dil {γ : ℝ} {h : HField} (H : EGood γ h) {r : ℝ} (hr : 0 < r) :
    boundaryInitial γ {0}ᶜ (chg γ hWin (mulChart (r : ℂ)) h) = (boundaryInitial γ {0}ᶜ h).map fun x => r⁻¹ * x := by
  have hi := collar_edge_inj S03A6B.flat0 (dilCollar r hr)
  have e : boundaryInitial γ {0}ᶜ (chg γ hWin (mulChart (r : ℂ)) h) =
      boundaryPull (dilCollar r hr) (boundaryInitial γ {0}ᶜ h) := by
    rcases H with ⟨h1, h2⟩ | ⟨rfl, h1, h2⟩
    · rw [initial_lt h1.2.ne, initial_lt h1.2.ne, below_dil h1 hr h2]
    · rw [initial_two, initial_two, critical_dil hr h1 h2]
  have h0 := initial_off H
  have hm : Measurable fun x : ℝ => r⁻¹ * x := measurable_const_mul _
  ext B hB
  have h1 : boundaryPull (dilCollar r hr) (boundaryInitial γ {0}ᶜ h) B =
      boundaryPull (dilCollar r hr) (boundaryInitial γ {0}ᶜ h) (B ∩ {0}ᶜ) := P98.inter_eq (pull_off hi.openV _) B
  rw [e, h1, Measure.map_apply hm hB]
  refine (hi.pull_apply _ (hB.inter hi.openV.measurableSet) inter_subset_right).trans ?_
  rw [P98.inter_eq (D := {0}ᶜ) (by rwa [compl_compl]) ((fun x : ℝ => r⁻¹ * x) ⁻¹' B)]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    refine ⟨?_, mul_ne_zero hr.ne' hx0⟩
    show r⁻¹ * (r * x) ∈ B
    rwa [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  · rintro ⟨hy, hy0⟩
    refine ⟨r⁻¹ * y, ⟨hy, mul_ne_zero (inv_ne_zero hr.ne') hy0⟩, ?_⟩
    show r * (r⁻¹ * y) = y
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-! ## Area -/

def slide (T : ℝ) (z : ℂ) : ℂ := z + T

theorem conf_slide (T : ℝ) : Conf (slide T) quantumStrip quantumStrip := by
  refine ⟨(differentiable_id.add_const _).differentiableOn, fun z _ w _ h => add_right_cancel h, fun z hz => ?_⟩
  have h := S06O2.mem_strip.1 hz
  exact S06O2.mem_strip.2 (by simpa [slide] using h)

theorem deriv_slide (T : ℝ) (z : ℂ) : deriv (slide T) z = 1 := by
  show deriv (fun z : ℂ => z + T) z = 1
  simp

/-- The charge plays no role for a translation. -/
theorem chg_slide (γ η T : ℝ) (g : StripField) : chg γ quantumStrip (slide T) g = chg η quantumStrip (slide T) g := by
  unfold chg corr
  simp only [deriv_slide, norm_one, Real.log_one, mul_zero]

theorem slide_inj (T : ℝ) : Inj (points quantumStrip) (points quantumStrip) (slide T) (fun z => z - T) :=
  conf_inj (conf_slide T) fun z _ => by simp [slide]

def AGood (γ : ℝ) (g : StripField) : Prop :=
  (γ ∈ Ioo (0 : ℝ) 2 ∧ Sk03.AreaGood γ g) ∨ (γ = 2 ∧ P47.CriticalGood g)

theorem normal_slide {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {g : StripField} (H : Sk03.AreaGood γ g) (T : ℝ) :
    S01.normalizedChaos γ (chg γ quantumStrip (slide T) g) =
      pull (points quantumStrip) (slide T) (fun z => z - T) (S01.normalizedChaos γ g) := by
  refine (slide_inj T).eq_pull (P47.normalizedChaos_local hγ.2 _).1 fun B hB hBm => ?_
  exact congrArg ((ENNReal.ofReal (2 * (2 - γ)))⁻¹ * ·) ((S03A4.area_chart hγ H (conf_slide T)).2 B hB hBm)

theorem critical_slide {g : StripField} (H : P47.CriticalGood g) (T : ℝ) :
    S01.criticalChaos (chg 2 quantumStrip (slide T) g) =
      pull (points quantumStrip) (slide T) (fun z => z - T) (S01.criticalChaos g) := by
  refine P47.criticalChaos_eq ((P47.chaosSequenceLimit_iff_vague _ _ _).2 ?_)
  have h1 := (slide_inj T).vg ((P47.chaosSequenceLimit_iff_vague _ _ _).1 H.1)
  have e := fun n => (congrArg (S01.normalizedChaos (S01.nearParameter (S01.chaosSubsequence n)))
    (chg_slide 2 (S01.nearParameter (S01.chaosSubsequence n)) T g)).trans (normal_slide (P47.nearParameter_mem _) (H.2.2 n) T)
  simp only [e]
  exact h1

/-- **The area under all translations of the strip.** -/
theorem area_slide {γ : ℝ} {g : StripField} (H : AGood γ g) (T : ℝ) :
    S04.stripArea γ (chg γ quantumStrip (slide T) g) = (S04.stripArea γ g).map fun z : ℂ => z - T := by
  have e : S04.stripArea γ (chg γ quantumStrip (slide T) g) =
      pull (points quantumStrip) (slide T) (fun z => z - T) (S04.stripArea γ g) := by
    rcases H with ⟨h1, h2⟩ | ⟨rfl, h2⟩
    · rw [S04.stripArea, S04.stripArea, ite_eq_right h1.2.ne, ite_eq_right h1.2.ne]; exact normal_slide h1 h2 T
    · rw [S04.stripArea, S04.stripArea, ite_eq_left rfl, ite_eq_left rfl]; exact critical_slide h2 T
  have hγ : γ ≤ 2 := by
    rcases H with ⟨h1, -⟩ | ⟨rfl, -⟩
    · exact h1.2.le
    · exact le_rfl
  have hm : Measurable fun z : ℂ => z - T := measurable_id.sub_const _
  ext B hB
  rw [e, P98.inter_eq (pull_off (slide_inj T).openV _) B, Measure.map_apply hm hB]
  refine ((slide_inj T).pull_apply _ (hB.inter (slide_inj T).openV.measurableSet) inter_subset_right).trans ?_
  rw [P98.inter_eq (P98.area_off γ g hγ) ((fun z : ℂ => z - T) ⁻¹' B)]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨by simpa [slide] using hx, (conf_slide T).maps hx0⟩
  · rintro ⟨hy, hy0⟩
    have h := S06O2.mem_strip.1 hy0
    exact ⟨y - T, ⟨hy, S06O2.mem_strip.2 (by simpa using h)⟩, by simp [slide]⟩

/-- The dilation read on the strip. -/
theorem strip_dil (γ : ℝ) {r : ℝ} (hr : 0 < r) (h : HField) :
    chg γ quantumStrip Complex.exp (chg γ hWin (mulChart (r : ℂ)) h) =
      chg γ quantumStrip (slide (Real.log r)) (chg γ quantumStrip Complex.exp h) := by
  rw [chg_comp γ (conf_mul hr) S06O2.conf_exp, chg_comp γ S06O2.conf_exp (conf_slide _)]
  congr 1
  funext z
  show (r : ℂ) * Complex.exp z = Complex.exp (z + (Real.log r : ℝ))
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, mul_comm]

end CriticalFK.P283
