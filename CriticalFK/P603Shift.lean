import CriticalFK.P603Mob
import CriticalFK.S04Defs
import MoT.S24N8A

/-! P603, the bead with an area mark: by the shift invariance the mark may be put into the half ring `1 ≤ |w| < e` (as 24.N8 for the length). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.Anc MoT.S03F1 MoT.S03F3 MoT.S03A5 CriticalFK.S49 MoT.S24N8A MoT.S04B2 MoT.Pf.S24_N7

variable {γ : ℝ}

/-- A mark in the half-plane, for all `w`. -/
def sw (w : ℂ) : ℂ := open Classical in if 0 < w.im then w else Complex.I
theorem sw_im (w : ℂ) : 0 < (sw w).im := by unfold sw; split_ifs with h; exacts [h, by simp]
theorem sw_eq {w : ℂ} (h : 0 < w.im) : sw w = w := by unfold sw; simp [h]
theorem measurable_sw : Measurable sw := by
  classical
  have h : Measurable fun w : ℂ => if 0 < w.im then w else Complex.I :=
    Measurable.ite (measurableSet_lt measurable_const Complex.measurable_im) measurable_id measurable_const
  have e : sw = fun w : ℂ => if 0 < w.im then w else Complex.I := by funext w; unfold sw; congr
  rw [e]; exact h

/-- The point which `rootH w` sends to ∞. -/
def yy (w : ℂ) : ℂ := star w / w
theorem measurable_yy : Measurable yy := by unfold yy; exact continuous_star.measurable.div measurable_id

/-- The field seen from the mark. -/
def Tm (γ : ℝ) (q : HField × ℂ) : PField := chg γ pWin (rootH (sw q.2)) q.1

theorem measurable_Tm (γ : ℝ) : Measurable (Tm γ) := by
  refine S05M6.measurable_chg_family γ (F := fun w : ℂ => rootH (sw w)) (fun w => conf_rootH (sw_im w)) fun z _ => ?_
  have m1 := measurable_sw
  have m2 : Measurable fun w => star (sw w) := continuous_star.measurable.comp m1
  exact ((m1.mul m2).mul_const (1 - z)).div (m2.sub (m1.mul_const z))

/-! ## The area as a kernel -/

/-- Pieces of the half-plane on which the area is finite. -/
def pn (w : ℂ) : ℕ := open Classical in if 0 < w.im then ⌊‖w‖⌋₊ + ⌊w.im⁻¹⌋₊ else 0

theorem measurable_pn : Measurable pn := by
  classical
  have h : Measurable fun w : ℂ => if 0 < w.im then ⌊‖w‖⌋₊ + ⌊w.im⁻¹⌋₊ else 0 :=
    Measurable.ite (measurableSet_lt measurable_const Complex.measurable_im)
      ((Nat.measurable_floor.comp measurable_norm).add (Nat.measurable_floor.comp Complex.measurable_im.inv)) measurable_const
  have e : pn = fun w : ℂ => if 0 < w.im then ⌊‖w‖⌋₊ + ⌊w.im⁻¹⌋₊ else 0 := by funext w; unfold pn; congr
  rw [e]; exact h

theorem area_props (γ : ℝ) (h : HField) : qArea γ h (points hWin)ᶜ = 0 ∧ ∀ K, IsCompact K → K ⊆ points hWin → qArea γ h K < ⊤ := by
  unfold qArea
  split_ifs with H
  · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
  · exact ⟨rfl, fun _ _ _ => by simp⟩

theorem exists_area (γ : ℝ) : ∃ κ : Kernel HField ℂ, IsSFiniteKernel κ ∧ ∀ h, κ h = qArea γ h := by
  obtain ⟨κ, h1, h2⟩ := S33P3A.exists_ker ((S03A2M.choice_borel γ).1 hWin).1 measurable_pn
  refine ⟨κ, h1, fun h => h2 h fun n => ?_⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hsub : pn ⁻¹' {n} ⊆ (points hWin)ᶜ ∪ (Metric.closedBall 0 ((n : ℝ) + 1) ∩ {w : ℂ | ((n : ℝ) + 1)⁻¹ ≤ w.im}) := fun w hw => by
    by_cases hp : 0 < w.im
    · right
      have h3 : ⌊‖w‖⌋₊ + ⌊w.im⁻¹⌋₊ = n := by have : pn w = n := hw; unfold pn at this; simpa [hp] using this
      have h4 : ‖w‖ < ⌊‖w‖⌋₊ + 1 := Nat.lt_floor_add_one _
      have h5 : w.im⁻¹ < ⌊w.im⁻¹⌋₊ + 1 := Nat.lt_floor_add_one _
      have h6 : ((⌊‖w‖⌋₊ : ℕ) : ℝ) + ((⌊w.im⁻¹⌋₊ : ℕ) : ℝ) = n := by exact_mod_cast h3
      have p1 : (0 : ℝ) ≤ (⌊‖w‖⌋₊ : ℝ) := Nat.cast_nonneg _
      have p2 : (0 : ℝ) ≤ (⌊w.im⁻¹⌋₊ : ℝ) := Nat.cast_nonneg _
      refine ⟨by rw [mem_closedBall_zero_iff]; linarith, ?_⟩
      show ((n : ℝ) + 1)⁻¹ ≤ w.im
      exact inv_le_of_inv_le₀ hp (by linarith)
    · exact Or.inl hp
  refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
  rw [(area_props γ h).1, zero_add]
  refine (area_props γ h).2 _ ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)) fun w hw => ?_
  exact lt_of_lt_of_le (inv_pos.2 hn) hw.2

/-! ## The half ring -/

def hring : Set ℂ := {w | 0 < w.im ∧ 1 ≤ ‖w‖ ∧ ‖w‖ < Real.exp 1}
theorem meas_hring : MeasurableSet hring :=
  (measurableSet_lt measurable_const Complex.measurable_im).inter
    ((measurableSet_le measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const))

variable {Φ : PField × ℂ → ℝ≥0∞}

/-- The functional of the field and the mark. -/
def mkA (γ : ℝ) (Φ : PField × ℂ → ℝ≥0∞) (q : HField × ℂ) : ℝ≥0∞ := Φ (Tm γ q, yy q.2)
theorem measurable_mkA (hΦ : Measurable Φ) (γ : ℝ) : Measurable (mkA γ Φ) :=
  hΦ.comp ((measurable_Tm γ).prodMk (measurable_yy.comp measurable_snd))
def mkR (γ : ℝ) (Φ : PField × ℂ → ℝ≥0∞) (q : HField × ℂ) : ℝ≥0∞ := hring.indicator (fun w => mkA γ Φ (q.1, w)) q.2
theorem measurable_mkR (hΦ : Measurable Φ) (γ : ℝ) : Measurable (mkR γ Φ) := by
  have h := (measurable_mkA hΦ γ).indicator (meas_hring.preimage (measurable_snd (α := HField)))
  exact h
def JA (γ : ℝ) (Φ : PField × ℂ → ℝ≥0∞) (h : HField) : ℝ≥0∞ := ∫⁻ w, mkR γ Φ (h, w) ∂qArea γ h
theorem measurable_JA (hΦ : Measurable Φ) (γ : ℝ) : Measurable (JA γ Φ) := by
  obtain ⟨κ, h1, h2⟩ := exists_area γ
  have h : Measurable fun h => ∫⁻ x, mkR γ Φ (h, x) ∂κ h := (measurable_mkR hΦ γ).lintegral_kernel_prod_right'
  simp only [h2] at h
  exact h

/-! ## Dilations -/

theorem e_ne (s : ℝ) : ((Real.exp s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
theorem e_mul (s : ℝ) (z : ℂ) : ((Real.exp s : ℝ) : ℂ) * (((Real.exp (-s) : ℝ) : ℂ) * z) = z := by
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
theorem e_mul' (s : ℝ) (z : ℂ) : ((Real.exp (-s) : ℝ) : ℂ) * (((Real.exp s : ℝ) : ℂ) * z) = z := by
  have := e_mul (-s) z; rwa [neg_neg] at this
theorem im_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by simp

theorem area_seen (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.AreaGood γ h) (s : ℝ) :
    qArea γ (Sec24N8.seen γ (Real.exp s) h) = (qArea γ h).map fun x => ((Real.exp (-s) : ℝ) : ℂ) * x := by
  have hm : Measurable fun x : ℂ => ((Real.exp (-s) : ℝ) : ℂ) * x := measurable_const_mul _
  obtain ⟨-, H2⟩ := S03A4.area_chart hγ H (conf_e s)
  have mP : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
  have n1 : ∀ B, qArea γ h (B ∩ points hWin) = qArea γ h B := fun B => measure_inter_conull (area_props γ h).1
  have n2 : ∀ B, qArea γ (Sec24N8.seen γ (Real.exp s) h) (B ∩ points hWin) = qArea γ (Sec24N8.seen γ (Real.exp s) h) B :=
    fun B => measure_inter_conull (area_props γ _).1
  ext B hB
  rw [Measure.map_apply hm hB, ← n1, ← n2]
  refine (H2 (B ∩ points hWin) inter_subset_right (hB.inter mP)).trans (congrArg _ ?_)
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    refine ⟨?_, (conf_e s).maps hx0⟩
    show _ * (((Real.exp s : ℝ) : ℂ) * x) ∈ B
    rwa [e_mul']
  · rintro ⟨hy, hy0⟩
    exact ⟨((Real.exp (-s) : ℝ) : ℂ) * y, ⟨hy, (conf_e (-s)).maps hy0⟩, e_mul s y⟩

theorem yy_dil (s : ℝ) (w : ℂ) : yy (((Real.exp s : ℝ) : ℂ) * w) = yy w := by
  unfold yy
  rw [star_mul', show star ((Real.exp s : ℝ) : ℂ) = ((Real.exp s : ℝ) : ℂ) from Complex.conj_ofReal _, mul_div_mul_left _ _ (e_ne s)]

theorem mkA_dil (Φ : PField × ℂ → ℝ≥0∞) (s : ℝ) (h : HField) {w : ℂ} (hw : 0 < w.im) :
    mkA γ Φ (Sec24N8.seen γ (Real.exp s) h, ((Real.exp (-s) : ℝ) : ℂ) * w) = mkA γ Φ (h, w) := by
  have hw' : 0 < (((Real.exp (-s) : ℝ) : ℂ) * w).im := by rw [im_mul]; exact mul_pos (Real.exp_pos _) hw
  unfold mkA
  simp only [yy_dil]
  congr 2
  unfold Tm
  simp only [sw_eq hw, sw_eq hw']
  refine (chg_comp γ (conf_e s) (conf_rootH hw') h).trans ?_
  congr 1
  funext z
  show ((Real.exp s : ℝ) : ℂ) * rootH _ z = _
  unfold rootH
  have h1 : star (((Real.exp (-s) : ℝ) : ℂ) * w) = ((Real.exp (-s) : ℝ) : ℂ) * star w := by
    rw [star_mul', show star ((Real.exp (-s) : ℝ) : ℂ) = ((Real.exp (-s) : ℝ) : ℂ) from Complex.conj_ofReal _]
  have h2 : ((Real.exp (-s) : ℝ) : ℂ) * star w - ((Real.exp (-s) : ℝ) : ℂ) * w * z = ((Real.exp (-s) : ℝ) : ℂ) * (star w - w * z) := by ring
  have h3 : ((Real.exp (-s) : ℝ) : ℂ) * w * (((Real.exp (-s) : ℝ) : ℂ) * star w) * (1 - z) =
      ((Real.exp (-s) : ℝ) : ℂ) * (((Real.exp (-s) : ℝ) : ℂ) * (w * star w * (1 - z))) := by ring
  rw [h1, h2, h3, mul_div_mul_left _ _ (e_ne _), mul_div_assoc, e_mul]

/-- All dilations of one good field. -/
theorem all_dil (hγ : γ ∈ Ioo 0 2) (hΦ : Measurable Φ) {h : HField} (H : Sk03.AreaGood γ h) :
    ∫⁻ s, JA γ Φ (Sec24N8.seen γ (Real.exp s) h) = ∫⁻ w, mkA γ Φ (h, w) ∂qArea γ h := by
  obtain ⟨κ, k1, k2⟩ := exists_area γ
  have hκ : SFinite (qArea γ h) := by rw [← k2]; infer_instance
  have mk1 := measurable_mkR hΦ γ
  have e1 : ∀ s, JA γ Φ (Sec24N8.seen γ (Real.exp s) h) =
      ∫⁻ w, mkR γ Φ (Sec24N8.seen γ (Real.exp s) h, ((Real.exp (-s) : ℝ) : ℂ) * w) ∂qArea γ h := fun s => by
    unfold JA
    rw [area_seen hγ H s]
    exact lintegral_map (mk1.comp measurable_prodMk_left) (measurable_const_mul _)
  have m2 : Measurable fun q : ℝ × ℂ => mkR γ Φ (Sec24N8.seen γ (Real.exp q.1) h, ((Real.exp (-q.1) : ℝ) : ℂ) * q.2) := by
    refine mk1.comp (((measurable_seen γ).comp (measurable_const.prodMk measurable_fst)).prodMk ?_)
    have h : Continuous fun q : ℝ × ℂ => ((Real.exp (-q.1) : ℝ) : ℂ) * q.2 := by fun_prop
    exact h.measurable
  simp only [e1]
  rw [lintegral_lintegral_swap m2.aemeasurable]
  have hp : ∀ᵐ w ∂qArea γ h, w ∈ points hWin := ae_iff.2 (area_props γ h).1
  refine lintegral_congr_ae ?_
  filter_upwards [hp] with w hw
  have hw0 : 0 < w.im := hw
  have hn : 0 < ‖w‖ := norm_pos_iff.2 (w_ne hw0)
  have e2 : ∀ s, mkR γ Φ (Sec24N8.seen γ (Real.exp s) h, ((Real.exp (-s) : ℝ) : ℂ) * w) =
      (Ioc (Real.log ‖w‖ - 1) (Real.log ‖w‖)).indicator (fun _ => mkA γ Φ (h, w)) s := fun s => by
    have hl : ‖((Real.exp (-s) : ℝ) : ℂ) * w‖ = Real.exp (-s + Real.log ‖w‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_add, Real.exp_log hn]
    have hi : ((Real.exp (-s) : ℝ) : ℂ) * w ∈ hring ↔ s ∈ Ioc (Real.log ‖w‖ - 1) (Real.log ‖w‖) := by
      show (0 < (((Real.exp (-s) : ℝ) : ℂ) * w).im ∧ 1 ≤ ‖((Real.exp (-s) : ℝ) : ℂ) * w‖ ∧ ‖((Real.exp (-s) : ℝ) : ℂ) * w‖ < Real.exp 1) ↔ _
      rw [hl, Real.exp_lt_exp, Real.one_le_exp_iff, im_mul, mem_Ioc]
      constructor
      · rintro ⟨-, h1, h2⟩; constructor <;> linarith
      · rintro ⟨h1, h2⟩; exact ⟨mul_pos (Real.exp_pos _) hw0, by linarith, by linarith⟩
    unfold mkR
    by_cases h1 : s ∈ Ioc (Real.log ‖w‖ - 1) (Real.log ‖w‖)
    · rw [indicator_of_mem h1, indicator_of_mem (hi.2 h1)]
      exact mkA_dil Φ s h hw0
    · rw [indicator_of_notMem h1, indicator_of_notMem fun h2 => h1 (hi.1 h2)]
  simp only [e2]
  rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc]
  simp

/-- **The bead with an area mark** by the pinned field with a free constant, the mark in the half ring. -/
theorem bead_mark (hγ : γ ∈ Ioo 0 2) {a : ℝ} (ha : 0 < a) (hΦ : Measurable Φ) :
    ∫⁻ h, ∫⁻ w, mkA γ Φ (h, w) ∂qArea γ h ∂beadMeasure γ a =
      ENNReal.ofReal a⁻¹ * ∫⁻ u, ex (-(a * u)) * ∫⁻ G, JA γ Φ (G + regular hWin (mu γ a u)) ∂fr := by
  have mJ := measurable_JA hΦ γ
  have m1 : Measurable fun p : C(ℝ, ℝ) × HField => JA γ Φ (fl γ p) := mJ.comp (measurable_fl γ)
  have m2 : Measurable fun X => ∫⁻ Y, JA γ Φ (fl γ (X, Y)) ∂Lt := m1.lintegral_prod_right'
  have m3 : Measurable fun p => ∫⁻ Y, JA γ Φ (fl γ (Pf.S24_N7.chi (Pf.S24_N7.tri a) p, Y)) ∂Lt := m2.comp (Pf.S24_N7.meas_chi _)
  have inner : ∀ u, ∫⁻ w, ∫⁻ Y, JA γ Φ (fl γ (Pf.S24_N7.chi (Pf.S24_N7.tri a) (u, w), Y)) ∂Lt ∂muW =
      ∫⁻ G, JA γ Φ (G + regular hWin (mu γ a u)) ∂fr := fun u => by
    have mΦ : Measurable fun G : HField => JA γ Φ (G + regular hWin (mu γ a u)) := mJ.comp (Lib.N25_2.measurable_add_fld _)
    have m4 : Measurable fun q : C(ℝ, ℝ) × HField => JA γ Φ (fl γ (Pf.S24_N7.chi (Pf.S24_N7.tri a) (u, q.1), q.2)) :=
      m1.comp (((Pf.S24_N7.meas_chi _).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    rw [law_frl mΦ, ← lintegral_prod _ m4.aemeasurable]
    exact lintegral_congr fun q => congrArg (JA γ Φ) (fl_frl γ a u q.1 q.2)
  have mI : Measurable fun u => ∫⁻ w, ∫⁻ Y, JA γ Φ (fl γ (Pf.S24_N7.chi (Pf.S24_N7.tri a) (u, w), Y)) ∂Lt ∂muW := m3.lintegral_prod_right'
  have l : ∫⁻ h, ∫⁻ w, mkA γ Φ (h, w) ∂qArea γ h ∂beadMeasure γ a = ∫⁻ X, ∫⁻ Y, JA γ Φ (fl γ (X, Y)) ∂Lt ∂Pf.S24_N7.liftLaw a := by
    rw [← bead_shift ha mJ]
    refine lintegral_congr_ae ?_
    filter_upwards [S08L.good_area hγ ((S03S2.fields hγ).2.2.2.2.2.2.1 a ha).1] with h H using (all_dil hγ hΦ H).symm
  rw [l, Pf.S24_N7.liftLaw_eq, lintegral_map m2 (Pf.S24_N7.meas_chi _), lintegral_prod _ m3.aemeasurable, lint_expLift ha mI]
  simp only [inner]
  rfl

end CriticalFK.P603
