import CriticalFK.P433Near
import CriticalFK.P433Side
import CriticalFK.P283Main
import CriticalFK.P435Ray

/-! P433, part T: the state of a surface seen from a real point, as a function of the field; good fields; dilations; measurability. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A MoT.S24BRB
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {η : ℝ}

/-- A field with its length, its area, finite and diffuse. -/
structure Fi (η : ℝ) (k : HField) : Prop where
  edge : Sk03.EdgeGood η {0}ᶜ k
  area : Sk03.AreaGood η k
  ok : Ok η k

theorem Tg.fi {k : HField} (H : Tg η k) : Fi η k := ⟨H.edge, H.area, H.ok⟩

theorem cL_pos (hη : η ∈ Ioo (0 : ℝ) 2) : cL η ≠ 0 :=
  mul_ne_zero (ENNReal.ofReal_pos.2 (P91.scale_eq hη.2.ne ▸ P91.scale_pos η)).ne' (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)

theorem Fi.lt (hη : η ∈ Ioo (0 : ℝ) 2) {k : HField} (H : Fi η k) : ln η k univ < ⊤ := by
  rw [ln_lt hη, Measure.smul_apply, smul_eq_mul]
  refine ENNReal.mul_lt_top (cL_top hη).lt_top ?_
  have h0 : qLen η k {0} = 0 := by have := H.edge.lim.1; rwa [eL0, compl_compl] at this
  have h1 := (H.ok.1 .left).2
  have h2 := (H.ok.1 .right).2
  rw [bankTotal_eq] at h1 h2
  refine (measure_mono (t := (Side.left.ray ∪ Side.right.ray) ∪ {0}) fun x _ => ?_).trans_lt
    ((measure_union_le _ _).trans_lt (by rw [h0, add_zero]; exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨h1, h2⟩)))
  rcases lt_trichotomy x 0 with h | h | h
  · exact Or.inl (Or.inl (show 0 < Side.left.sign * x by show 0 < (-1 : ℝ) * x; linarith))
  · exact Or.inr h
  · exact Or.inl (Or.inr (show 0 < Side.right.sign * x by show 0 < (1 : ℝ) * x; linarith))

theorem Fi.dif (hη : η ∈ Ioo (0 : ℝ) 2) {k : HField} (H : Fi η k) : Dif (ln η k) := by
  have h0 : qLen η k {0} = 0 := by have := H.edge.lim.1; rwa [eL0, compl_compl] at this
  refine ⟨⟨H.lt hη⟩, fun x => ?_, fun O hO hn => ?_⟩
  · rw [ln_lt hη, Measure.smul_apply, smul_eq_mul]
    rcases eq_or_ne x 0 with rfl | hx
    · rw [h0, mul_zero]
    · rw [H.ok.2.2.2.1.1 x, mul_zero]
  · rw [ln_lt hη, Measure.smul_apply, smul_eq_mul]
    refine ENNReal.mul_pos (cL_pos hη) ?_
    have hO' : IsOpen (O ∩ {0}ᶜ) := hO.inter isOpen_compl_singleton
    have hn' : (O ∩ {0}ᶜ).Nonempty := by
      obtain ⟨x, hx⟩ := hn
      by_contra h
      have hs : O ⊆ {0} := fun y hy => by by_contra h1; exact h ⟨y, hy, h1⟩
      have h2 : volume O = 0 := measure_mono_null hs Real.volume_singleton
      exact absurd h2 (hO.measure_pos volume ⟨x, hx⟩).ne'
    exact ((H.ok.2.2.2.1.2 _ inter_subset_right hO' hn').trans_le (measure_mono inter_subset_left)).ne'

theorem Fi.arlt (hη : η ∈ Ioo (0 : ℝ) 2) {k : HField} (H : Fi η k) : ar η k univ < ⊤ := by
  rw [ar_lt hη H.area, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (cA_top hη).lt_top H.ok.2.2.1

theorem Fi.shift (hη : η ∈ Ioo (0 : ℝ) 2) {k : HField} (H : Fi η k) (u : ℝ) : Fi η (shift k u) :=
  ⟨edge_good_shift hη H.edge u, area_good_shift hη H.area u, ok_shift H.ok u⟩

/-- Fields of the bead measure. -/
theorem bead_Fi (hη : η ∈ Ioo (0 : ℝ) 2) {a : ℝ} (ha : 0 < a) : ∀ᵐ h ∂beadMeasure η a, Fi η h := by
  have hf := (S03S2.fields hη).2.2.2.2.2.2.1 a ha
  filter_upwards [MoT.JnH2.n8_bead η hη a ha, S08L.good_edge hη S05M4.flat0 hf.2, S08L.good_area hη hf.1] with h b1 b2 b3
  exact ⟨b2, b3, ok_of_good b1⟩

abbrev fv {E : Type*} [MeasurableSpace E] (μ : Measure E) : FiniteMeasure E := S04.finiteVersion μ

theorem fv_coe {E : Type*} [MeasurableSpace E] {μ : Measure E} (h : μ univ < ⊤) : (fv μ : Measure E) = μ := by
  have : IsFiniteMeasure μ := ⟨h⟩
  exact congrArg (fun m : FiniteMeasure E => (m : Measure E)) (show S04.finiteVersion μ = ⟨μ, this⟩ from dite_eq_left this)

theorem fv_map {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {f : E → F} (hf : Measurable f) (μ : Measure E) :
    (fv μ).map f = fv (μ.map f) := by
  by_cases h : μ univ < ⊤
  · have h' : (μ.map f) univ < ⊤ := by rwa [Measure.map_apply hf MeasurableSet.univ, preimage_univ]
    refine Subtype.ext ?_
    show ((fv μ).map f : Measure F) = (fv (μ.map f) : Measure F)
    rw [FiniteMeasure.toMeasure_map, fv_coe h, fv_coe h']
  · have h' : ¬ IsFiniteMeasure (μ.map f) := fun h1 => h (by
      have := h1.measure_univ_lt_top; rwa [Measure.map_apply hf MeasurableSet.univ, preimage_univ] at this)
    have h2 : ¬ IsFiniteMeasure μ := fun h1 => h h1.measure_univ_lt_top
    have e1 : fv μ = 0 := dite_eq_right h2
    have e2 : fv (μ.map f) = 0 := dite_eq_right h'
    rw [e1, e2]
    refine Subtype.ext ?_
    show ((0 : FiniteMeasure E).map f : Measure F) = 0
    rw [FiniteMeasure.toMeasure_map]; exact Measure.map_zero f

/-- **The state seen from the point `p`.** -/
def Sta (η p : ℝ) (k : HField) : S04.DiskState := GeoC η p k (fv (ln η k)) (fv (ar η k))

/-! ## Dilations -/

theorem ln_dil (hη : η ∈ Ioo (0 : ℝ) 2) {k : HField} (H : Sk03.EdgeGood η {0}ᶜ k) {s : ℝ} (hs : 0 < s) :
    ln η (chg η hWin (mulChart (s : ℂ)) k) = (ln η k).map fun x => s⁻¹ * x := by
  show ENNReal.ofReal _ • S04.boundaryInitial η {0}ᶜ _ = (ENNReal.ofReal _ • S04.boundaryInitial η {0}ᶜ k).map _
  have hm : Measurable fun x : ℝ => s⁻¹ * x := by fun_prop
  rw [P283.initial_dil (Or.inl ⟨hη, H⟩) hs, Measure.map_smul (hf := hm.aemeasurable)]

theorem ar_dil (hη : η ∈ Ioo (0 : ℝ) 2) {k : HField} (H : Sk03.AreaGood η k) {s : ℝ} (hs : 0 < s) :
    ar η (chg η hWin (mulChart (s : ℂ)) k) = (ar η k).map fun z => ((s⁻¹ : ℝ) : ℂ) * z := by
  have hc := conf_mul_half hs
  obtain ⟨e1, e2⟩ := S03A4.area_chart hη H hc
  have hm : Measurable fun z : ℂ => ((s⁻¹ : ℝ) : ℂ) * z := measurable_const.mul measurable_id
  rw [ar_lt hη e1, ar_lt hη H, Measure.map_smul (hf := hm.aemeasurable)]
  congr 1
  have hne : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one]
  ext B hB
  rw [Measure.map_apply hm hB, P98.inter_eq e1.lim.1 B, e2 _ inter_subset_right (hB.inter hWin.isOpen.measurableSet),
    P98.inter_eq H.lim.1 ((fun z : ℂ => ((s⁻¹ : ℝ) : ℂ) * z) ⁻¹' B)]
  congr 1
  ext z
  constructor
  · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
    refine ⟨?_, hc.maps hy0⟩
    show ((s⁻¹ : ℝ) : ℂ) * ((s : ℂ) * y) ∈ B
    rwa [← mul_assoc, mul_comm ((s⁻¹ : ℝ) : ℂ), hne, one_mul]
  · rintro ⟨hx, hx0⟩
    refine ⟨((s⁻¹ : ℝ) : ℂ) * z, ⟨hx, (conf_mul_half (inv_pos.2 hs)).maps hx0⟩, ?_⟩
    show (s : ℂ) * (((s⁻¹ : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, hne, one_mul]

/-- **The state does not see a dilation.** -/
theorem Sta_dil (hη : η ∈ Ioo (0 : ℝ) 2) {k : HField} (H : Fi η k) {s : ℝ} (hs : 0 < s) (p : ℝ) :
    Sta η p (chg η hWin (mulChart (s : ℂ)) k) = Sta η (s * p) k := by
  have H' : Fi η (chg η hWin (mulChart (s : ℂ)) k) :=
    ⟨(S03A4.edge_chart hη S05M4.flat0 H.edge (S05M4.chart_half hs)).2.2.1, (S03A4.area_chart hη H.area (conf_mul_half hs)).1, ok_dl hη H.ok H.edge H.area hs⟩
  have d := H.dif hη
  have d' := H'.dif hη
  rw [← fv_coe (H.lt hη)] at d
  rw [← fv_coe (H'.lt hη)] at d'
  have m1 : Measurable fun x : ℝ => s⁻¹ * x := by fun_prop
  have m2 : Measurable fun z : ℂ => ((s⁻¹ : ℝ) : ℂ) * z := by fun_prop
  unfold Sta
  rw [GeoC_aff one_pos _ d', GeoC_aff hs k d (p := s * p), fv_map (by fun_prop), fv_map (by fun_prop), fv_map (by fun_prop), fv_map (by fun_prop),
    ln_dil hη H.edge hs, ar_dil hη H.area hs, Measure.map_map (by fun_prop) m1, Measure.map_map (by fun_prop) m2]
  have h0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  congr 1
  · rw [chg_comp η (conf_mul_half hs) (S24N15A.conf_aff 1 p one_pos)]
    congr 1
    funext z
    show (s : ℂ) * (((1 : ℝ) : ℂ) * z + (p : ℝ)) = (s : ℂ) * z + ((s * p : ℝ) : ℂ)
    push_cast; ring
  · congr 2
    funext x
    show (s⁻¹ * x - p) / 1 = (x - s * p) / s
    field_simp
  · congr 2
    funext z
    show (((s⁻¹ : ℝ) : ℂ) * z - (p : ℂ)) / ((1 : ℝ) : ℂ) = (z - ((s * p : ℝ) : ℂ)) / (s : ℂ)
    push_cast; field_simp

end CriticalFK.P433
