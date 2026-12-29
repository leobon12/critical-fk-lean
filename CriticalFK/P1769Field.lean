import CriticalFK.P1769Area
import CriticalFK.P1627Read
import CriticalFK.P1627Sphere
import CriticalFK.P356Zoom
import CriticalFK.P701FieldsLaw

/-! P1769: two spheres whose fields agree on U under w ↦ z + a w, up to the constant log t: their areas on U agree up to t². The area is
read from the field in every window without marks (`P1627.ar`), and the chaos follows the change of the chart. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1769
open S01 MoT.S03S2 P1627

/-- The map w ↦ z + a w. -/
def aff (z a : ℂ) (w : ℂ) : ℂ := z + a * w

theorem aff_cont (z a : ℂ) : Continuous (aff z a) := by unfold aff; fun_prop

theorem aff_inj {z a : ℂ} (ha : a ≠ 0) : Function.Injective (aff z a) := fun u v h => by
  unfold aff at h; exact mul_left_cancel₀ ha (add_left_cancel h)

/-- The points of U which are no mark in either chart. -/
def src (z a : ℂ) (U : Window) : Window :=
  ⟨(U : Set ℂ) ∩ (({0, 1} : Set ℂ)ᶜ ∩ aff z a ⁻¹' ({0, 1} : Set ℂ)ᶜ), U.isOpen.inter
    ((toFinite _).isClosed.isOpen_compl.inter ((toFinite _).isClosed.isOpen_compl.preimage (aff_cont z a)))⟩

def inv' (z a : ℂ) (v : ℂ) : ℂ := (v - z) / a

theorem aff_inv {z a : ℂ} (ha : a ≠ 0) (v : ℂ) : aff z a (inv' z a v) = v := by unfold aff inv'; field_simp; ring

theorem inv_aff {z a : ℂ} (ha : a ≠ 0) (v : ℂ) : inv' z a (aff z a v) = v := by unfold aff inv'; field_simp; ring

/-- The image of this window. -/
def tgt (z a : ℂ) (U : Window) : Window :=
  ⟨inv' z a ⁻¹' (src z a U : Set ℂ), (src z a U).isOpen.preimage (by unfold inv'; fun_prop)⟩

theorem aff_onto {z a : ℂ} (ha : a ≠ 0) (U : Window) : MoT.ConfOnto (aff z a) (src z a U) (tgt z a U) := by
  refine ⟨by unfold aff; fun_prop, ⟨fun w hw => ?_, (aff_inj ha).injOn, fun v hv => ⟨inv' z a v, hv, aff_inv ha v⟩⟩⟩
  change inv' z a (aff z a w) ∈ (src z a U : Set ℂ)
  rw [inv_aff ha]; exact hw

theorem src_le (z a : ℂ) (U : Window) : src z a U ≤ sampledPlaneWindow := fun w hw => by
  change w ∈ points sampledPlaneWindow
  rw [P54.sampledWindow_points]; exact hw.2.1

theorem tgt_le {z a : ℂ} (ha : a ≠ 0) (U : Window) : tgt z a U ≤ sampledPlaneWindow := fun v hv => by
  change v ∈ points sampledPlaneWindow
  rw [P54.sampledWindow_points]
  have h : aff z a (inv' z a v) ∈ ({0, 1} : Set ℂ)ᶜ := hv.2.2
  rwa [aff_inv ha] at h

/-- What is used of one state. -/
structure Read (z a : ℂ) (U : Window) (s : ST2.State) : Prop where
  area : (ar s).map pt = (s.2 : Measure ST2.Sphere)
  near : criticalChaos (restrictField (src z a U) (ST2.localField 2 s.1)) = (ar s).restrict (points (src z a U))
  far : criticalChaos (restrictField (tgt z a U) (ST2.localField 2 s.1)) = (ar s).restrict (points (tgt z a U))
  chart : (criticalChaos (MoT.chg 2 (src z a U) (aff z a) (restrictField (tgt z a U) (ST2.localField 2 s.1)))).map (aff z a) =
    criticalChaos (restrictField (tgt z a U) (ST2.localField 2 s.1))

theorem read_ae {z a : ℂ} (ha : a ≠ 0) (U : Window) : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), Read z a U s := by
  filter_upwards [ar_eq, P54.sampled_restriction l22 hloc _ (src_le z a U), P54.sampled_restriction l22 hloc _ (tgt_le ha U),
    P54.sampled_fixed_chart (P53.E2_2_of l22) hloc _ _ (tgt_le ha U) _ (aff_onto ha U)] with s h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- The change of the field in the chart. -/
theorem chart_field {z a : ℂ} (ha : a ≠ 0) (U : Window) (k : PlaneField) (h e : ℝ) :
    restrictField (src z a U) (shift (MoT.S03F1.comp ⊤ (aff z a) (shift k h)) (2 * Real.log ‖a‖ + e)) =
      shift (shift (MoT.chg 2 (src z a U) (aff z a) (restrictField (tgt z a U) k)) h) e := by
  have hf : MoT.Conf (aff z a) ⊤ ⊤ := ⟨by unfold aff; fun_prop, (aff_inj ha).injOn, fun _ _ => trivial⟩
  have hc := (aff_onto (z := z) ha U).conf
  have hq : MoT.Q 2 = 2 := by norm_num [MoT.Q, QuantumZipper.Qc]
  have e1 : MoT.corr 2 (aff z a) = fun _ => 2 * Real.log ‖a‖ := by
    funext w
    have : deriv (aff z a) w = a := by
      unfold aff; rw [deriv_const_add, deriv_const_mul_field, deriv_id'', mul_one]
    rw [MoT.corr, hq, this]
  have e2 : shift (MoT.S03F1.comp ⊤ (aff z a) (shift k h)) (2 * Real.log ‖a‖ + e) = shift (MoT.chg 2 ⊤ (aff z a) (shift k h)) e := by
    rw [chg_eq 2 hf, e1]
    ext φ
    simp only [MoT.S03F1.shift_eval]
    change _ = (shift (MoT.S03F1.comp ⊤ (aff z a) (shift k h)) (2 * Real.log ‖a‖)) φ + _
    simp only [MoT.S03F1.shift_eval]
    ring
  rw [e2, P02.restrictField_shift_general le_top, rest_chg 2 hf le_top, ← chg_rest 2 hc le_top, P02.restrictField_shift_general le_top,
    P46.chg_shift hc]

/-- **Matching fields give matching areas**, off the marks. -/
theorem match_area {z a : ℂ} (ha : a ≠ 0) {U : Window} {s s' : ST2.State} {h h' t : ℝ} (ht : 0 < t) (R : Read z a U s) (R' : Read z a U s')
    (H : restrictField U (shift (ST2.localField 2 s'.1) h') = restrictField U
      (shift (MoT.S03F1.comp ⊤ (aff z a) (shift (ST2.localField 2 s.1) h)) (2 * Real.log ‖a‖ + -Real.log t)))
    {D : Set ℂ} (hD : MeasurableSet D) (hDV : D ⊆ points (tgt z a U)) :
    ENNReal.ofReal (Real.exp (2 * h')) * ar s' (aff z a ⁻¹' D) =
      (ENNReal.ofReal (t ^ 2))⁻¹ * (ENNReal.ofReal (Real.exp (2 * h)) * ar s D) := by
  have hle : src z a U ≤ U := fun w hw => hw.1
  have H1 := congrArg (restrictField (src z a U)) H
  rw [rest_rest hle le_top, rest_rest hle le_top, chart_field ha, P02.restrictField_shift_general le_top] at H1
  have H2 := congrArg criticalChaos H1
  rw [P52.criticalChaos_shift, P52.criticalChaos_shift, P52.criticalChaos_shift, R'.near] at H2
  have hm := (aff_cont z a).measurable
  have hB : aff z a ⁻¹' D ⊆ points (src z a U) := fun w hw => by
    have h1 : inv' z a (aff z a w) ∈ (src z a U : Set ℂ) := hDV hw
    rwa [inv_aff ha] at h1
  have H3 := congrArg (fun μ : Measure ℂ => μ (aff z a ⁻¹' D)) H2
  simp only [Measure.smul_apply, smul_eq_mul] at H3
  rw [Measure.restrict_apply (hm hD), inter_eq_left.2 hB,
    ← Measure.map_apply (μ := criticalChaos (MoT.chg 2 (src z a U) (aff z a) (restrictField (tgt z a U) (ST2.localField 2 s.1)))) hm hD, R.chart, R.far, Measure.restrict_apply hD,
    inter_eq_left.2 hDV] at H3
  rw [H3]
  congr 1
  rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  rw [show 2 * -Real.log t = -(Real.log (t ^ 2)) by rw [Real.log_pow]; push_cast; ring, Real.exp_neg, Real.exp_log (by positivity)]

/-- **The same for closed sets**, marks included, since points have area zero. -/
theorem match_places {z a : ℂ} (ha : a ≠ 0) {U : Window} {s s' : ST2.State} {h h' t : ℝ} (ht : 0 < t) (R : Read z a U s) (R' : Read z a U s')
    (n : ∀ p, (s.2 : Measure ST2.Sphere) {p} = 0) (n' : ∀ p, (s'.2 : Measure ST2.Sphere) {p} = 0)
    (H : restrictField U (shift (ST2.localField 2 s'.1) h') = restrictField U
      (shift (MoT.S03F1.comp ⊤ (aff z a) (shift (ST2.localField 2 s.1) h)) (2 * Real.log ‖a‖ + -Real.log t)))
    {S : Set ST1.Sphere} (hS : MeasurableSet S) (hSU : P701.affineSphere z a ⁻¹' S ⊆ pt '' (U : Set ℂ)) :
    ENNReal.ofReal (Real.exp (2 * h')) * (s'.2 : Measure ST2.Sphere) (P701.affineSphere z a ⁻¹' S) =
      (ENNReal.ofReal (t ^ 2))⁻¹ * (ENNReal.ofReal (Real.exp (2 * h)) * (s.2 : Measure ST2.Sphere) S) := by
  have hpt : Measurable (pt : ℂ → ST2.Sphere) := P49.measurable_pt
  have hA : Continuous (P701.affineSphere z a) := by
    let g : ℂ ≃ₜ ℂ := ⟨⟨aff z a, inv' z a, inv_aff ha, aff_inv ha⟩, aff_cont z a, by change Continuous (inv' z a); unfold inv'; fun_prop⟩
    exact OnePoint.continuous_map g.continuous (by rw [coclosedCompact_eq_cocompact]; exact g.isClosedEmbedding.tendsto_cocompact)
  have point : ∀ {s : ST2.State}, (ar s).map pt = (s.2 : Measure ST2.Sphere) → (∀ p, (s.2 : Measure ST2.Sphere) {p} = 0) →
      ∀ N : Set ℂ, N.Finite → ar s N = 0 := by
    intro s h1 h2 N hN
    refine (measure_null_iff_singleton hN.countable).2 fun v _ => ?_
    have h3 := h2 (pt v)
    rw [← h1, Measure.map_apply hpt (measurableSet_singleton _)] at h3
    exact measure_mono_null (fun w hw => by rw [mem_singleton_iff.1 hw]; rfl) h3
  set D₀ := (pt : ℂ → ST2.Sphere) ⁻¹' S with hD₀
  have mD₀ : MeasurableSet D₀ := hpt hS
  have e1 : (s.2 : Measure ST2.Sphere) S = ar s D₀ := by rw [← R.area, Measure.map_apply hpt hS]
  have e2 : (s'.2 : Measure ST2.Sphere) (P701.affineSphere z a ⁻¹' S) = ar s' (aff z a ⁻¹' D₀) := by
    rw [← R'.area, Measure.map_apply hpt (hA.measurable hS)]; rfl
  have mV : MeasurableSet (points (tgt z a U)) := (tgt z a U).isOpen.measurableSet
  have hsub : aff z a ⁻¹' D₀ ⊆ (U : Set ℂ) := fun w hw => by
    obtain ⟨u, hu, e⟩ := hSU (show pt w ∈ P701.affineSphere z a ⁻¹' S from hw)
    rwa [← OnePoint.coe_injective e]
  have fin : (({0, 1} : Set ℂ) ∪ aff z a ⁻¹' {0, 1}).Finite := (toFinite _).union ((toFinite _).preimage (aff_inj ha).injOn)
  have key : ∀ w ∈ aff z a ⁻¹' D₀, aff z a w ∉ points (tgt z a U) → w ∈ ({0, 1} : Set ℂ) ∪ aff z a ⁻¹' {0, 1} := by
    intro w hw hn
    by_contra h1
    refine hn ?_
    change inv' z a (aff z a w) ∈ (src z a U : Set ℂ)
    rw [inv_aff ha]
    exact ⟨hsub hw, fun h => h1 (.inl h), fun h => h1 (.inr h)⟩
  have e3 : ar s D₀ = ar s (D₀ ∩ points (tgt z a U)) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    refine (measure_mono (t := (D₀ ∩ points (tgt z a U)) ∪ aff z a '' (({0, 1} : Set ℂ) ∪ aff z a ⁻¹' {0, 1})) fun v hv => ?_).trans
      ((measure_union_le _ _).trans (by rw [point R.area n _ (fin.image _), add_zero]))
    by_cases h1 : v ∈ points (tgt z a U)
    · exact .inl ⟨hv, h1⟩
    · refine .inr ⟨inv' z a v, key _ ?_ ?_, aff_inv ha v⟩
      · change aff z a (inv' z a v) ∈ D₀; rwa [aff_inv ha]
      · rwa [aff_inv ha]
  have e4 : ar s' (aff z a ⁻¹' D₀) = ar s' (aff z a ⁻¹' (D₀ ∩ points (tgt z a U))) := by
    refine le_antisymm ?_ (measure_mono (preimage_mono inter_subset_left))
    refine (measure_mono (t := aff z a ⁻¹' (D₀ ∩ points (tgt z a U)) ∪ (({0, 1} : Set ℂ) ∪ aff z a ⁻¹' {0, 1})) fun w hw => ?_).trans
      ((measure_union_le _ _).trans (by rw [point R'.area n' _ fin, add_zero]))
    by_cases h1 : aff z a w ∈ points (tgt z a U)
    · exact .inl ⟨hw, h1⟩
    · exact .inr (key w hw h1)
  rw [e1, e2, e3, e4]
  exact match_area ha ht R R' H (mD₀.inter mV) inter_subset_right

end CriticalFK.P1769
#print axioms CriticalFK.P1769.match_places
