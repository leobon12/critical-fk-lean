import CriticalFK.P935Glue
import CriticalFK.P935Field

/-! P935 (7): height, field and loops in the window: the law for the sphere is at most the law for the disk plus a small error, for every event
(`tv`), hence a first coupling (`couple`) on the sample spaces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P935
open S49 P616
open ST3 (LoopCollection)

local instance : PolishSpace LoopCollection := ST3.collection_polish
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

abbrev XS := (ℝ × S01.ShapeSample) × LoopCollection
abbrev XD := PolarSample × LoopCollection
abbrev ZZ (K : ℝ) := (ℝ × Fld (coreWin K)) × LoopCollection

instance : SFinite polarLaw := by rw [polar_eq]; infer_instance

def muS : Measure XS := heightLaw.prod whole
def muD : Measure XD := ((2 : ℝ≥0∞) • polarLaw).prod nest
def rS (K : ℝ) (x : XS) : ZZ K := (centredSphere K x.1, near K x.2)
def rD (K l : ℝ) (x : XD) : ZZ K := (centredDisk K l x.1, near K (bigL (lastT x.1) x.2))

instance : SFinite muS := by unfold muS; infer_instance
instance : SFinite muD := by unfold muD; infer_instance

theorem sphere_meas (K : ℝ) : Measurable (centredSphere K) :=
  measurable_fst.prodMk ((Lib.N2_3R.measurable_restrictField (core_le K)).comp P602.measurable_twoEndedAt)

theorem rS_meas (K : ℝ) : Measurable (rS K) :=
  ((sphere_meas K).comp measurable_fst).prodMk ((near_meas K).comp measurable_snd)

theorem polar_two {β : Type*} [MeasurableSpace β] {f : PolarSample → β} (hf : AEMeasurable f polarLaw) : AEMeasurable f ((2 : ℝ≥0∞) • polarLaw) :=
  hf.smul_measure 2

theorem fst_aem {β : Type*} [MeasurableSpace β] {f : PolarSample → β} (hf : AEMeasurable f polarLaw) : AEMeasurable (fun x : XD => f x.1) muD :=
  (polar_two hf).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst

theorem pair_aem {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] {μ : Measure A}
    {f : A → B} {t : A → ℝ} {u : ℝ × C → D} {q : A → C} (hf : AEMeasurable f μ) (ht : AEMeasurable t μ) (hq : AEMeasurable q μ) (hu : Measurable u) :
    AEMeasurable (fun x => (f x, u (t x, q x))) μ := hf.prodMk (hu.comp_aemeasurable (ht.prodMk hq))

theorem rD_meas {K l : ℝ} (hc : AEMeasurable (centredDisk K l) polarLaw) : AEMeasurable (rD K l) muD := by
  have hu : Measurable fun p : ℝ × LoopCollection => near K (bigL p.1 p.2) := (near_meas K).comp bigL_meas
  have h1 := fst_aem hc
  have h2 := fst_aem lastT_meas
  have h3 : AEMeasurable (fun x : XD => x.2) muD := measurable_snd.aemeasurable
  exact pair_aem h1 h2 h3 hu

/-- Indicator of the bounded heights. -/
def low (K m : ℝ) (x : ℝ × Fld (coreWin K)) : ℝ≥0∞ := if |x.1| ≤ m then 1 else 0
theorem low_meas (K m : ℝ) : Measurable (low K m) :=
  Measurable.ite (measurableSet_le measurable_fst.abs measurable_const) measurable_const measurable_const

/-- The box of bounded heights. -/
def box (K m : ℝ) : Set (ZZ K) := {z | |z.1.1| ≤ m}
theorem box_meas (K m : ℝ) : MeasurableSet (box K m) := measurableSet_le measurable_fst.fst.abs measurable_const

theorem disk_box {K l m e : ℝ}
    (hs : ∀ F : ℝ × Fld (coreWin K) → ℝ≥0∞, Measurable F → (∀ x, F x ≤ 1) → (∀ x, m < |x.1| → F x = 0) →
      S41.Within (2 * ∫⁻ p, F (centredDisk K l p) ∂polarLaw) (∫⁻ p, F (centredSphere K p) ∂heightLaw) e) :
    2 * ∫⁻ p, low K m (centredDisk K l p) ∂polarLaw ≤ ENNReal.ofReal (4 * m) + ENNReal.ofReal e := by
  refine (hs _ (low_meas K m) (fun x => by unfold low; split_ifs <;> simp) fun x hx => ite_eq_right (not_le.2 hx)).1.trans (add_le_add (le_of_eq ?_) le_rfl)
  rw [← height_box m, ← lintegral_indicator_one (measurable_box m)]
  refine lintegral_congr fun q => ?_
  show (if |q.1| ≤ m then (1 : ℝ≥0∞) else 0) = _
  rw [indicator_apply]; rfl

/-- **Total variation, one side.** -/
theorem tv {K l m R₀ e₁ e₂ e₃ : ℝ} (hc : AEMeasurable (centredDisk K l) polarLaw) (hN : S43.NestedDisk)
    (hs : ∀ F : ℝ × Fld (coreWin K) → ℝ≥0∞, Measurable F → (∀ x, F x ≤ 1) → (∀ x, m < |x.1| → F x = 0) →
      S41.Within (2 * ∫⁻ p, F (centredDisk K l p) ∂polarLaw) (∫⁻ p, F (centredSphere K p) ∂heightLaw) e₁)
    (hL : ∀ R ≥ R₀, ∀ ν : ProbabilityMeasure LoopCollection, S43.IsNestedCLE4In (S43.disk R) ν → ∀ F : LoopCollection → ℝ≥0∞, Measurable F →
      (∀ Γ, F Γ ≤ 1) → S41.Within (∫⁻ Γ, F (within (S43.disk (Real.exp K)) Γ) ∂(ν : Measure LoopCollection))
        (∫⁻ Γ, F (within (S43.disk (Real.exp K)) Γ) ∂whole) e₂)
    (ht : polarLaw {p | |(centredDisk K l p).1| ≤ m ∧ Real.exp (lastT p) < R₀} ≤ ENNReal.ofReal e₃)
    {A : Set (ZZ K)} (hA : MeasurableSet A) (hAm : A ⊆ box K m) :
    muS (rS K ⁻¹' A) ≤ muD (rD K l ⁻¹' A) +
      (ENNReal.ofReal e₁ + ENNReal.ofReal e₂ * (ENNReal.ofReal (4 * m) + ENNReal.ofReal e₁) + 2 * ENNReal.ofReal e₃) := by
  let g : ZZ K → ℝ≥0∞ := A.indicator 1
  have hg : Measurable g := measurable_one.indicator hA
  have hg1 : ∀ z, g z ≤ 1 := fun z => indicator_le_self' (fun _ _ => zero_le) z
  have hg0 : ∀ z : ZZ K, m < |z.1.1| → g z = 0 := fun z hz => indicator_of_notMem (fun h => not_le.2 hz (hAm h)) _
  let G : ℝ × Fld (coreWin K) → ℝ≥0∞ := fun z => ∫⁻ Γ, g (z, near K Γ) ∂whole
  have hgn : Measurable fun x : (ℝ × Fld (coreWin K)) × LoopCollection => g (x.1, near K x.2) :=
    hg.comp (measurable_fst.prodMk ((near_meas K).comp measurable_snd))
  have hG : Measurable G := hgn.lintegral_prod_right'
  have hG1 : ∀ z, G z ≤ 1 := fun z => (lintegral_mono fun Γ => hg1 _).trans (by simp)
  have hG0 : ∀ z : ℝ × Fld (coreWin K), m < |z.1| → G z = 0 := fun z hz => by
    show ∫⁻ Γ, g (z, near K Γ) ∂whole = 0
    simp only [hg0 (z, near K _) hz, lintegral_zero]
  let D : PolarSample → ℝ≥0∞ := fun p => ∫⁻ Γ, g (rD K l (p, Γ)) ∂nest
  let bx : ℝ × Fld (coreWin K) → ℝ≥0∞ := low K m
  have hbx : Measurable bx := low_meas K m
  let N : Set PolarSample := toMeasurable polarLaw {p | |(centredDisk K l p).1| ≤ m ∧ Real.exp (lastT p) < R₀}
  have hN' : MeasurableSet N := measurableSet_toMeasurable _ _
  have hNl : polarLaw N ≤ ENNReal.ofReal e₃ := (measure_toMeasurable _).trans_le ht
  have hpt : ∀ p, G (centredDisk K l p) ≤ D p + (ENNReal.ofReal e₂ * bx (centredDisk K l p) + N.indicator 1 p) := fun p => by
    by_cases h1 : |(centredDisk K l p).1| ≤ m
    · by_cases h2 : Real.exp (lastT p) < R₀
      · have : N.indicator (1 : PolarSample → ℝ≥0∞) p = 1 := 
          indicator_of_mem (subset_toMeasurable polarLaw {p | |(centredDisk K l p).1| ≤ m ∧ Real.exp (lastT p) < R₀} ⟨h1, h2⟩) _
        rw [this]; exact (hG1 _).trans (le_add_left (le_add_left le_rfl))
      · have h3 := big_near hN hL (not_lt.1 h2) (F := fun Γ => g (centredDisk K l p, Γ)) (hg.comp measurable_prodMk_left) fun Γ => hg1 _
        have h4 : bx (centredDisk K l p) = 1 := ite_eq_left h1
        rw [h4, mul_one]
        exact h3.trans (add_le_add le_rfl le_self_add)
    · rw [hG0 _ (not_le.1 h1)]; exact zero_le
  have hSl : muS (rS K ⁻¹' A) = ∫⁻ q, G (centredSphere K q) ∂heightLaw := by
    rw [← lintegral_indicator_one (rS_meas K hA), muS, lintegral_prod _ ((measurable_one.indicator (rS_meas K hA)).aemeasurable)]
    rfl
  have hr := rD_meas (K := K) (l := l) hc
  have hDl : muD (rD K l ⁻¹' A) = 2 * ∫⁻ p, D p ∂polarLaw := by
    have h1 : muD (rD K l ⁻¹' A) = ∫⁻ x, g (rD K l x) ∂muD := by
      rw [← Measure.map_apply_of_aemeasurable hr hA, ← lintegral_indicator_one hA, lintegral_map' hg.aemeasurable hr]
    have h2 : AEMeasurable (fun x => g (rD K l x)) (((2 : ℝ≥0∞) • polarLaw).prod nest) := hg.comp_aemeasurable hr
    rw [h1, muD, lintegral_prod _ h2, lintegral_smul_measure]; rfl
  have m1 : AEMeasurable (fun p => ENNReal.ofReal e₂ * bx (centredDisk K l p)) polarLaw := (hbx.comp_aemeasurable hc).const_mul _
  have m2 : AEMeasurable (fun p => N.indicator (1 : PolarSample → ℝ≥0∞) p) polarLaw := (measurable_one.indicator hN').aemeasurable
  rw [hSl, hDl]
  calc ∫⁻ q, G (centredSphere K q) ∂heightLaw ≤ 2 * ∫⁻ p, G (centredDisk K l p) ∂polarLaw + ENNReal.ofReal e₁ := (hs G hG hG1 hG0).2
    _ ≤ 2 * (∫⁻ p, D p ∂polarLaw + (ENNReal.ofReal e₂ * ∫⁻ p, bx (centredDisk K l p) ∂polarLaw + polarLaw N)) + ENNReal.ofReal e₁ := by
      gcongr
      refine (lintegral_mono hpt).trans (le_of_eq ?_)
      have s1 := lintegral_add_right' (μ := polarLaw) D (m1.add m2)
      have s2 := lintegral_add_right' (μ := polarLaw) (fun p => ENNReal.ofReal e₂ * bx (centredDisk K l p)) m2
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one hN'] at s2
      rw [← s2]; exact s1
    _ = 2 * ∫⁻ p, D p ∂polarLaw + (ENNReal.ofReal e₁ + ENNReal.ofReal e₂ * (2 * ∫⁻ p, bx (centredDisk K l p) ∂polarLaw) + 2 * polarLaw N) := by ring
    _ ≤ _ := by gcongr; exact disk_box hs

theorem shape_std : StandardBorelSpace S01.ShapeSample := P321.shape_standard
local instance : StandardBorelSpace S01.VectorPath := inferInstanceAs (StandardBorelSpace (Fin 3 → MoT.HalfPath))
local instance : StandardBorelSpace S01.ShapeSample := shape_std
local instance : StandardBorelSpace PolarSample := inferInstanceAs (StandardBorelSpace ((S01.VectorPath × S01.VectorPath) × PField × ℝ))
instance : Nonempty XS := ⟨((0, S01.zeroShapeSample), ST3.emptyCollection)⟩
instance : Nonempty XD := ⟨(((0, 0), 0, 0), ST3.emptyCollection)⟩

/-- **The first coupling.** -/
theorem couple {K l m : ℝ} {η : ℝ≥0∞} (hη : η ≠ ⊤) (hr : AEMeasurable (rD K l) muD) (hf : muD (rD K l ⁻¹' box K m) ≠ ⊤)
    (h : ∀ A : Set (ZZ K), MeasurableSet A → A ⊆ box K m → muS (rS K ⁻¹' A) ≤ muD (rD K l ⁻¹' A) + η) :
    ∃ P : Measure (XS × XD), IsFiniteMeasure P ∧ P.map Prod.fst ≤ muS.restrict (rS K ⁻¹' box K m) ∧ P.map Prod.snd ≤ muD ∧
      (∀ᵐ x ∂P, rS K x.1 = rD K l x.2) ∧ muS (rS K ⁻¹' box K m) ≤ P univ + η := by
  have hb := box_meas K m
  have e1 := Measure.restrict_map (μ := muS) (rS_meas K) hb
  have e2 := Measure.restrict_map_of_aemeasurable hr hb
  have hfS : muS (rS K ⁻¹' box K m) ≠ ⊤ := ((h _ hb subset_rfl).trans_lt (ENNReal.add_lt_top.2 ⟨hf.lt_top, hη.lt_top⟩)).ne
  have hr' : AEMeasurable (rD K l) (muD.restrict (rD K l ⁻¹' box K m)) := hr.restrict
  have i1 : IsFiniteMeasure (muS.restrict (rS K ⁻¹' box K m)) := ⟨by rw [Measure.restrict_apply_univ]; exact hfS.lt_top⟩
  have i2 : IsFiniteMeasure (muD.restrict (rD K l ⁻¹' box K m)) := ⟨by rw [Measure.restrict_apply_univ]; exact hf.lt_top⟩
  obtain ⟨ζ, z1, z2, z3⟩ := common ((muS.restrict (rS K ⁻¹' box K m)).map (rS K)) ((muD.restrict (rD K l ⁻¹' box K m)).map (rD K l)) (ε := η)
    fun A hA => by
      rw [← e1, ← e2, Measure.restrict_apply hA, Measure.restrict_apply hA, Measure.map_apply (rS_meas K) (hA.inter hb),
        Measure.map_apply_of_aemeasurable hr (hA.inter hb)]
      exact h _ (hA.inter hb) inter_subset_right
  have i3 : IsFiniteMeasure ζ := ⟨(z1 univ).trans_lt (measure_lt_top _ _)⟩
  obtain ⟨P, p1, p2, p3, p4⟩ := glue (rS_meas K).aemeasurable hr' z1 z2
  refine ⟨P, ⟨by rw [p4]; exact measure_lt_top _ _⟩, p1, p2.trans Measure.restrict_le_self, p3, ?_⟩
  rw [p4]
  rwa [Measure.map_apply (rS_meas K) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] at z3

end CriticalFK.P935
