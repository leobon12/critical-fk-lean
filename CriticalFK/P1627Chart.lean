import CriticalFK.P10MobiusChart
import CriticalFK.S01DefsLocal
import MoT.S05M6
import MoT.S08HA
import MoT.S03A10BH
import Mathlib.MeasureTheory.Function.Jacobian

/-! P1627: the chart `0, 1, ∞ ↦ p₀, u, p₂`, uniformly for `(p₀, u, p₂)` in a small box. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1627
open MoT

abbrev Tri := ℂ × ℂ × ℂ

/-- The chart. -/
def gch (q : Tri) (w : ℂ) : ℂ :=
  P10.mobiusLocal (q.2.2 * (q.2.1 - q.1)) (-(q.1 * (q.2.1 - q.2.2))) (q.2.1 - q.1) (-(q.2.1 - q.2.2)) w

def den (q : Tri) (w : ℂ) : ℂ := (q.2.1 - q.1) * w + -(q.2.1 - q.2.2)

theorem gch_eq (q : Tri) (w : ℂ) : gch q w = (q.2.2 * (q.2.1 - q.1) * w + -(q.1 * (q.2.1 - q.2.2))) / den q w := rfl

def Dis (q : Tri) : Prop := q.2.1 ≠ q.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2

theorem Dis.det {q : Tri} (h : Dis q) : q.2.2 * (q.2.1 - q.1) * -(q.2.1 - q.2.2) - -(q.1 * (q.2.1 - q.2.2)) * (q.2.1 - q.1) ≠ 0 := by
  have : q.2.2 * (q.2.1 - q.1) * -(q.2.1 - q.2.2) - -(q.1 * (q.2.1 - q.2.2)) * (q.2.1 - q.1)
      = (q.2.1 - q.1) * (q.2.1 - q.2.2) * (q.1 - q.2.2) := by ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h.1) (sub_ne_zero.2 h.2.1)) (sub_ne_zero.2 h.2.2)

/-- The inverse chart (cross ratio). -/
def cr (q : Tri) (y : ℂ) : ℂ := (y - q.1) * (q.2.1 - q.2.2) / ((y - q.2.2) * (q.2.1 - q.1))

/-- The inverse chart near infinity. -/
def crI (q : Tri) (t : ℂ) : ℂ := (1 - t * q.1) * (q.2.1 - q.2.2) / ((1 - t * q.2.2) * (q.2.1 - q.1))

theorem cr_gch {q : Tri} (h : Dis q) {w : ℂ} (hw : den q w ≠ 0) : cr q (gch q w) = w := by
  have h1 := sub_ne_zero.2 h.1
  have h2 := sub_ne_zero.2 h.2.1
  have h3 := sub_ne_zero.2 h.2.2
  have e1 : gch q w - q.1 = (q.2.1 - q.1) * w * (q.2.2 - q.1) / den q w := by
    rw [gch_eq, eq_div_iff hw, sub_mul, div_mul_cancel₀ _ hw, den]; ring
  have e2 : gch q w - q.2.2 = (q.2.1 - q.2.2) * (q.2.2 - q.1) / den q w := by
    rw [gch_eq, eq_div_iff hw, sub_mul, div_mul_cancel₀ _ hw, den]; ring
  have h3' : q.2.2 - q.1 ≠ 0 := sub_ne_zero.2 h.2.2.symm
  rw [cr, e1, e2]
  field_simp

theorem crI_inv {q : Tri} {y : ℂ} (hy : y ≠ 0) : crI q y⁻¹ = cr q y := by
  have e1 : 1 - y⁻¹ * q.1 = y⁻¹ * (y - q.1) := by rw [mul_sub, inv_mul_cancel₀ hy]
  have e2 : 1 - y⁻¹ * q.2.2 = y⁻¹ * (y - q.2.2) := by rw [mul_sub, inv_mul_cancel₀ hy]
  rw [crI, cr, e1, e2, mul_assoc, mul_assoc, mul_div_mul_left _ _ (inv_ne_zero hy)]

theorem near {X : Type*} [PseudoMetricSpace X] {x : X} {p : X → Prop} (h : ∀ᶠ z in 𝓝 x, p z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z, dist z x < ε → p z := by
  obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT he] with ε hε z hz
  exact h (hz.trans hε.2)

/-- **The box.** If the inverse chart puts the points of `Y` and `∞` in the open set `O`, the image of the complement of `O`
stays away from them, uniformly for triples close to `q`. -/
theorem box {O : Set ℂ} (hO : IsOpen O) {q : Tri} (hq : Dis q) {Y : Set ℂ} (hY : Y.Finite)
    (hYO : ∀ y ∈ Y, y ≠ q.2.2 ∧ cr q y ∈ O) (hi : crI q 0 ∈ O) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ q', dist q' q < ε → Dis q' ∧ ∀ w, w ∉ O → den q' w ≠ 0 ∧ ‖gch q' w‖ ≤ 1 / ε ∧ ∀ y ∈ Y, ε ≤ dist (gch q' w) y := by
  have h1 := sub_ne_zero.2 hq.1
  have hd : ∀ᶠ q' : Tri in 𝓝 q, Dis q' := by
    have o1 : IsOpen {q : Tri | q.2.1 ≠ q.1} := isOpen_ne_fun (by fun_prop) (by fun_prop)
    have o2 : IsOpen {q : Tri | q.2.1 ≠ q.2.2} := isOpen_ne_fun (by fun_prop) (by fun_prop)
    have o3 : IsOpen {q : Tri | q.1 ≠ q.2.2} := isOpen_ne_fun (by fun_prop) (by fun_prop)
    filter_upwards [o1.mem_nhds hq.1, o2.mem_nhds hq.2.1, o3.mem_nhds hq.2.2] with q' a b c using ⟨a, b, c⟩
  have hy : ∀ y ∈ Y, ∀ᶠ z : Tri × ℂ in 𝓝 (q, y), cr z.1 z.2 ∈ O := fun y h => by
    have : ContinuousAt (fun z : Tri × ℂ => cr z.1 z.2) (q, y) := by
      unfold cr
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (sub_ne_zero.2 (hYO y h).1) h1)
    exact this.eventually_mem (hO.mem_nhds (hYO y h).2)
  have hI : ∀ᶠ z : Tri × ℂ in 𝓝 (q, 0), crI z.1 z.2 ∈ O := by
    have : ContinuousAt (fun z : Tri × ℂ => crI z.1 z.2) (q, 0) := by
      unfold crI
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (by simp) h1)
    exact this.eventually_mem (hO.mem_nhds hi)
  have hy' : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ y ∈ Y, ∀ z : Tri × ℂ, dist z (q, y) < ε → cr z.1 z.2 ∈ O :=
    (Filter.eventually_all_finite hY).2 fun y h => near (hy y h)
  filter_upwards [near hd, hy', near hI, self_mem_nhdsWithin] with ε e1 e2 e3 hε q' hq'
  have hε : 0 < ε := hε
  have hD := e1 q' hq'
  refine ⟨hD, fun w hw => ?_⟩
  have hw0 : den q' w ≠ 0 := by
    intro h0
    have h2 := e3 (q', 0) (by rw [Prod.dist_eq]; exact max_lt hq' (by simpa using hε))
    refine hw ?_
    have h3 : crI q' 0 = w := by
      have h1' := sub_ne_zero.2 hD.1
      rw [crI, zero_mul, zero_mul, sub_zero, one_mul, one_mul, div_eq_iff h1']
      rw [den] at h0
      linear_combination -h0
    exact h3 ▸ h2
  refine ⟨hw0, ?_, fun y hyY => ?_⟩
  · by_contra h
    have h : 1 / ε < ‖gch q' w‖ := not_le.1 h
    have hne : gch q' w ≠ 0 := norm_pos_iff.1 ((one_div_pos.2 hε).trans h)
    have h2 := e3 (q', (gch q' w)⁻¹) (by
      rw [Prod.dist_eq]
      refine max_lt hq' ?_
      rw [dist_zero_right, norm_inv]
      exact inv_lt_of_inv_lt₀ hε (by rwa [← one_div]))
    rw [crI_inv hne, cr_gch hD hw0] at h2
    exact hw h2
  · by_contra h
    have h2 := e2 y hyY (q', gch q' w) (by rw [Prod.dist_eq]; exact max_lt hq' (not_le.1 h))
    rw [cr_gch hD hw0] at h2
    exact hw h2

theorem gch_conf {q : Tri} (hq : Dis q) {Ω V : Window} (h0 : ∀ w ∈ points Ω, den q w ≠ 0) (hm : MapsTo (gch q) (points Ω) (points V)) :
    Conf (gch q) Ω V := by
  have h := P10.mobiusLocal_conf _ _ _ _ hq.det
  exact ⟨h.diff.mono h0, h.inj.mono h0, hm⟩

/-- The field in the moving chart is jointly measurable. -/
theorem chart_meas {Ω V : Window} {B : Set Tri} (hB : MeasurableSet B) (hc : ∀ q ∈ B, Conf (gch q) Ω V) {F : Set (Fld Ω)}
    (hF : MeasurableSet F) : MeasurableSet {p : Fld V × Tri | p.2 ∈ B ∧ chg 2 Ω (gch p.2) p.1 ∈ F} := by
  have hp : Measurable fun k : Fld V => (⟨V, k⟩ : Patch) := by
    refine IGBlueprint.Lib.N2_3.measurable_patch_iff.2 ⟨measurable_const, fun φ => ?_⟩
    unfold Patch.read
    by_cases h : tsupport φ ⊆ points V
    · simpa [h] using S03A10B.meas_app _
    · simp [h]
  have h1 : Measurable fun p : Fld V × B => chg 2 Ω (gch p.2) p.1 := by
    refine S08H.meas_of_patch ?_
    refine S05M6.measurable_chg_patch 2 (Ω := Fld V × B) (p := fun p => ⟨V, p.1⟩) (V := fun _ => Ω) (F := fun p => gch p.2)
      (hp.comp measurable_fst) measurable_const (fun p => hc _ p.2.2) fun z => ?_
    by_cases hz : z ∈ points Ω
    · simp only [indicator_of_mem hz]
      have h2 : Measurable fun q : Tri => gch q z := by
        unfold gch P10.mobiusLocal
        fun_prop
      exact h2.comp (measurable_subtype_coe.comp measurable_snd)
    · simp only [indicator_of_notMem hz]; exact measurable_const
  have h2 := (MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe hB) :
    MeasurableEmbedding (Prod.map (id : Fld V → Fld V) ((↑) : B → Tri))).measurableSet_image' (h1 hF)
  convert h2 using 1
  ext ⟨k, q⟩
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨(k, ⟨q, h⟩), h', rfl⟩
  · rintro ⟨⟨k', q', hq'⟩, h', he⟩
    simp only [Prod.map, id, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hq', h'⟩

/-- Second coordinates: reading the scaled plane moves the second mark. -/
theorem gch_scale {p₀ x p₂ a : ℂ} (h : p₀ ≠ p₂) (h0 : den (p₀, x, p₂) a ≠ 0) (w : ℂ) :
    gch (p₀, gch (p₀, x, p₂) a, p₂) w = gch (p₀, x, p₂) (a * w) ∧
      (den (p₀, gch (p₀, x, p₂) a, p₂) w ≠ 0 → den (p₀, x, p₂) (a * w) ≠ 0) := by
  have h3 : p₂ - p₀ ≠ 0 := sub_ne_zero.2 h.symm
  set D := den (p₀, x, p₂) a with hD
  have hD' : D = (x - p₀) * a + -(x - p₂) := rfl
  have e1 : gch (p₀, x, p₂) a - p₀ = (x - p₀) * a * (p₂ - p₀) / D := by
    rw [gch_eq, ← hD, eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0, hD']; ring
  have e2 : gch (p₀, x, p₂) a - p₂ = (x - p₂) * (p₂ - p₀) / D := by
    rw [gch_eq, ← hD, eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0, hD']; ring
  have e3 : den (p₀, gch (p₀, x, p₂) a, p₂) w = (p₂ - p₀) / D * den (p₀, x, p₂) (a * w) := by
    simp only [den]
    rw [e1, e2]; ring
  constructor
  · rw [gch_eq (p₀, gch (p₀, x, p₂) a, p₂) w, gch_eq (p₀, x, p₂) (a * w), e3]
    simp only
    rw [e1, e2]
    rw [show p₂ * ((x - p₀) * a * (p₂ - p₀) / D) * w + -(p₀ * ((x - p₂) * (p₂ - p₀) / D)) =
      (p₂ - p₀) / D * (p₂ * (x - p₀) * (a * w) + -(p₀ * (x - p₂))) by ring]
    exact mul_div_mul_left _ _ (div_ne_zero h3 h0)
  · intro h1 h2
    rw [e3, h2, mul_zero] at h1
    exact h1 rfl

/-- Moving the second mark keeps null sets. -/
theorem move_null {p₀ p₂ a : ℂ} (h : p₀ ≠ p₂) (ha : a ≠ 0) {N : Set ℂ} (hN : volume N = 0) :
    volume {x | den (p₀, x, p₂) a ≠ 0 ∧ gch (p₀, x, p₂) a ∈ N} = 0 := by
  have h3 : p₂ - p₀ ≠ 0 := sub_ne_zero.2 h.symm
  let S : ℂ → ℂ := fun u => gch (p₀, u, p₂) a⁻¹
  let U : Set ℂ := {u | den (p₀, u, p₂) a⁻¹ ≠ 0}
  have hS : DifferentiableOn ℝ S (N ∩ U) := by
    intro u hu
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.restrictScalars ℝ (𝕜' := ℂ) ?_
    change DifferentiableAt ℂ (fun u => gch (p₀, u, p₂) a⁻¹) u
    simp only [gch_eq, den]
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) hu.2
  refine measure_mono_null (t := S '' (N ∩ U)) ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hS (measure_mono_null inter_subset_left hN))
  rintro x ⟨h0, hx⟩
  set D := den (p₀, x, p₂) a with hD
  have hD' : D = (x - p₀) * a + -(x - p₂) := rfl
  have e1 : gch (p₀, x, p₂) a - p₀ = (x - p₀) * a * (p₂ - p₀) / D := by
    rw [gch_eq, ← hD, eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0, hD']; ring
  have e2 : gch (p₀, x, p₂) a - p₂ = (x - p₂) * (p₂ - p₀) / D := by
    rw [gch_eq, ← hD, eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0, hD']; ring
  have e3 : den (p₀, gch (p₀, x, p₂) a, p₂) a⁻¹ = (p₂ - p₀) * (p₂ - p₀) / D := by
    simp only [den]
    rw [e1, e2]; field_simp; ring
  have h4 : den (p₀, gch (p₀, x, p₂) a, p₂) a⁻¹ ≠ 0 := by rw [e3]; exact div_ne_zero (mul_ne_zero h3 h3) h0
  refine ⟨gch (p₀, x, p₂) a, ⟨hx, h4⟩, ?_⟩
  change gch (p₀, gch (p₀, x, p₂) a, p₂) a⁻¹ = x
  rw [gch_eq, div_eq_iff h4, e3]
  simp only
  rw [e1, e2]
  field_simp
  ring

end CriticalFK.P1627
#print axioms CriticalFK.P1627.box
#print axioms CriticalFK.P1627.chart_meas
#print axioms CriticalFK.P1627.move_null
