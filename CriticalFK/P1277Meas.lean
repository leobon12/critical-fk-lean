import CriticalFK.P1205Code
import CriticalFK.P201Stage

/-! P1277: measurability of the pieces, for fields on a bounded window. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1277
open S10 P201 P1205

variable {χ : ℕ → Window → PlaneTest} {U : Window} {X : Type} [MeasurableSpace X]

theorem meas_cutoff (hχ : IsCut χ) {O : X → Window} (hO : Measurable O) {L : X → Fld U}
    (hL : Measurable L) (φ : Test U) (k : ℕ) : Measurable fun x => L x (cutT φ (χ k (O x))) := by
  intro E hE
  have he : (fun x => L x (cutT φ (χ k (O x)))) ⁻¹' E =
      ⋃ f ∈ range (χ k), (O ⁻¹' {D | χ k D = f}) ∩ {x | L x (cutT φ f) ∈ E} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop, mem_range]
    constructor
    · exact fun h => ⟨_, ⟨O x, rfl⟩, rfl, h⟩
    · rintro ⟨f, -, h1, h2⟩
      rwa [h1]
  rw [he]
  exact MeasurableSet.biUnion (hχ.countable k) fun f _ => (hO (hχ.measurable k f)).inter
    (((LQGMetric.measurable_distOn_apply _).comp hL) hE)

theorem meas_inn (hχ : IsCut χ) {O : X → Window} (hO : Measurable O) {L : X → Fld U}
    (hL : Measurable L) (φ : Test U) : Measurable fun x => inn χ (O x) φ (L x) :=
  measurable_limUnder fun k => meas_cutoff hχ hO hL φ k

theorem measSet_lim (hχ : IsCut χ) {O : X → Window} (hO : Measurable O) {L : X → Fld U}
    (hL : Measurable L) (φ : Test U) : MeasurableSet {x |
      Tendsto (fun k => L x (cutT φ (χ k (O x)))) atTop (𝓝 (inn χ (O x) φ (L x)))} := by
  have h : MeasurableSet {x | ∃ l, Tendsto (fun k => L x (cutT φ (χ k (O x)))) atTop (𝓝 l)} :=
    measurableSet_exists_tendsto fun k => meas_cutoff hχ hO hL φ k
  convert h using 1
  ext x
  exact ⟨fun hx => ⟨_, hx⟩, fun hx => tendsto_nhds_limUnder hx⟩

theorem meas_gvO (hU : Bornology.IsBounded (points U)) {O : X → Window} (hO : Measurable O)
    (hOU : ∀ x, O x ≤ U) (φ : Test U) : Measurable fun x => gv (O x : Set ℂ) φ := by
  refine meas_eq ((meas_gv hU φ).comp hO) fun x => ?_
  show _ = gv ((O x ⊓ U : Window) : Set ℂ) φ
  rw [inf_eq_left.2 (hOU x)]

theorem meas_area {O : X → Window} (hO : Measurable O) (φ : Test U) :
    Measurable fun x => ∫ z in points (O x), φ z := by
  have h : Measurable fun q : X × ℂ => if q.2 ∈ O q.1 then (1 : ℝ) else 0 :=
    Measurable.ite (meas_mem3 (hO.comp measurable_fst) measurable_snd) measurable_const
      measurable_const
  refine meas_eq (meas_int h φ) fun x => ?_
  refine (integral_indicator (μ := volume) (f := fun z => φ z) (O x).isOpen.measurableSet).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ O x
  · show (points (O x)).indicator (fun z => φ z) z = (if z ∈ O x then (1 : ℝ) else 0) * φ z
    rw [indicator_of_mem (show z ∈ points (O x) from hz), ite_eq_left hz, one_mul]
  · show (points (O x)).indicator (fun z => φ z) z = (if z ∈ O x then (1 : ℝ) else 0) * φ z
    rw [indicator_of_notMem (show z ∉ points (O x) from hz), ite_eq_right hz, zero_mul]

theorem meas_charA (hU : Bornology.IsBounded (points U)) {O : X → Window} (hO : Measurable O)
    (hOU : ∀ x, O x ≤ U) {ℓ : X → ℝ} (hℓ : Measurable ℓ) (φ : Test U) :
    Measurable fun x => charGaussian (ℓ x * ∫ z in points (O x), φ z) (gv (O x : Set ℂ) φ) :=
  charG_cont.measurable.comp ((hℓ.mul (meas_area hO φ)).prodMk (meas_gvO hU hO hOU φ))

theorem meas_charB (hU : Bornology.IsBounded (points U)) {O : X → Window} (hO : Measurable O)
    (hOU : ∀ x, O x ≤ U) {A : X → Layer} (hA : Measurable A) (φ : Test U) :
    Measurable fun x => charGaussian (∫ z, layerMean (O x) (A x) z * φ z)
      (gv (off (O x) (A x) : Set ℂ) φ) := by
  refine charG_cont.measurable.comp (Measurable.prodMk ?_ ?_)
  · exact meas_int (f := fun q : X × ℂ => layerMean (O q.1) (A q.1) q.2)
      (meas_lm (hO.comp measurable_fst) (hA.comp measurable_fst) measurable_snd) φ
  · exact meas_gvO hU (meas_off.comp (hO.prodMk hA)) (fun x => (off_le _ _).trans (hOU x)) φ

end CriticalFK.P1277
