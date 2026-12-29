import CriticalFK.P620Plan
import CriticalFK.P601Basic
import CriticalFK.P90InverseGamma

/-! P777: the cut moment on the sphere as an explicit triple integral (Gap6 of P620). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P777
open S49 P620

/-- Area window and normalised length, as a function of the total area `A` and the length `l`. -/
def window (p l A : ℝ) : ℝ≥0∞ :=
  (Icc (1 : ℝ) (Real.exp 1)).indicator (fun A => ENNReal.ofReal ((l / Real.sqrt A) ^ p)) A

theorem measurable_window (p : ℝ) : Measurable fun x : ℝ × ℝ => window p x.1 x.2 := by
  have h : Measurable fun x : ℝ × ℝ => ENNReal.ofReal ((x.1 / Real.sqrt x.2) ^ p) :=
    ((measurable_fst.div measurable_snd.sqrt).pow_const p).ennreal_ofReal
  have he : (fun x : ℝ × ℝ => window p x.1 x.2) =
      (Prod.snd ⁻¹' Icc (1 : ℝ) (Real.exp 1)).indicator
        fun x : ℝ × ℝ => ENNReal.ofReal ((x.1 / Real.sqrt x.2) ^ p) := by
    funext x; simp only [window, indicator, mem_preimage]
  rw [he]
  exact h.indicator (measurable_snd measurableSet_Icc)

theorem measurable_perim : Measurable (perim 2 : PField → ℝ≥0∞) :=
  (Measure.measurable_coe MeasurableSet.univ).comp P601.measurable_circleLen

/-- Total area of the two sides. -/
def total (y : Core × Core) : ℝ := (mass 2 y.1.1 + mass 2 y.2.1).toReal

theorem measurable_total : Measurable total :=
  ((P601.measurable_mass.comp measurable_fst.fst).add
    (P601.measurable_mass.comp measurable_snd.fst)).ennreal_toReal

/-- The test which is inserted in the pair law. -/
def test (p : ℝ) (y : Core × Core) : ℝ≥0∞ := window p (perim 2 y.2.1).toReal (total y)

theorem measurable_test (p : ℝ) : Measurable (test p) :=
  (measurable_window p).comp
    ((measurable_perim.comp measurable_snd.fst).ennreal_toReal.prodMk measurable_total)

theorem measurable_sides : Measurable fun r : Rec deletedPlane => (r.rim.core, r.core) := by
  have h1 : Measurable fun r : Rec deletedPlane => r.2.2.1 := measurable_snd.snd.fst
  have h2 : Measurable fun O : Rim => (O.2.1 0, O.2.2) :=
    ((measurable_pi_apply 0).comp measurable_snd.fst).prodMk measurable_snd.snd
  exact (h2.comp h1).prodMk measurable_snd.snd.snd

theorem cut_test (hA : E3_area) {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) (p : ℝ) :
    cutMoment J p = ∫⁻ r, test p (r.rim.core, r.core) ∂J := by
  have hm : MeasurableSet {r : Rec deletedPlane | total (r.rim.core, r.core) ∈ Icc 1 (Real.exp 1)} :=
    (measurable_total.comp measurable_sides) measurableSet_Icc
  have hs : {r : Rec deletedPlane | (mass 2 r.1.1.1).toReal ∈ Icc 1 (Real.exp 1)} =ᵐ[J]
      {r | total (r.rim.core, r.core) ∈ Icc 1 (Real.exp 1)} := by
    filter_upwards [hA J hJ] with r hr
    apply propext
    change (mass 2 r.1.1.1).toReal ∈ _ ↔ (mass 2 r.rim.core.1 + mass 2 r.core.1).toReal ∈ _
    rw [hr.1]
  rw [cutMoment, setLIntegral_congr hs, ← lintegral_indicator hm]
  apply lintegral_congr_ae
  filter_upwards [hA J hJ] with r hr
  have ht : (mass 2 r.1.1.1).toReal = total (r.rim.core, r.core) := congrArg ENNReal.toReal hr.1
  simp only [indicator, mem_ofPred_eq, test, window, ht]

/-- Integrals of functions of the area under the law of one side. -/
theorem side_integral (hM : E1_marks) {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (mass 2 x.1).toReal ∂coreLaw l =
      ∫⁻ v in Ioi (0 : ℝ), f v * (ENNReal.ofReal v * S04.areaDensity 1 l v) := by
  obtain ⟨hs, -, ha, hd, -⟩ := hM l hl
  have := hs
  have hg : Measurable fun h : PField => f (mass 2 h).toReal :=
    hf.comp P601.measurable_mass.ennreal_toReal
  have hden : Measurable fun v : ℝ => ENNReal.ofReal v * S04.areaDensity 1 l v :=
    measurable_id.ennreal_ofReal.mul (P90.measurable_areaDensity 1 l)
  calc
    _ = ∫⁻ h, f (mass 2 h).toReal ∂(coreLaw l).map Prod.fst := (lintegral_map hg measurable_fst).symm
    _ = ∫⁻ h, f (mass 2 h).toReal ∂discLaw 2 l := by
      rw [coreLaw, Measure.map_fst_prod, measure_univ, one_smul]
    _ = ∫⁻ v, f v ∂(discLaw 2 l).map fun h => (mass 2 h).toReal := (lintegral_map' hf.aemeasurable ha).symm
    _ = ∫⁻ v, f v * (ENNReal.ofReal v * S04.areaDensity 1 l v) := by
      rw [hd, lintegral_withDensity_eq_lintegral_mul _ hden hf]
      exact lintegral_congr fun v => mul_comm _ _
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro v
      by_cases hv : 0 < v
      · rw [indicator_of_mem (mem_Ioi.2 hv)]
      · rw [indicator_of_notMem (by simpa using hv), ENNReal.ofReal_of_nonpos (not_lt.1 hv),
          zero_mul, mul_zero]

theorem side_ae (hM : E1_marks) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ x ∂coreLaw l, (perim 2 x.1).toReal = l ∧ mass 2 x.1 < ⊤ := by
  obtain ⟨hs, hb, -⟩ := hM l hl
  have := hs
  have h1 : ∀ᵐ h ∂discLaw 2 l, (perim 2 h).toReal = l ∧ mass 2 h < ⊤ := by
    filter_upwards [hb] with h hh
    refine ⟨?_, hh.2.2⟩
    rw [perim, hh.1.2.1, ENNReal.toReal_ofReal hl.le]
  have h2 : ∀ᵐ x ∂(discLaw 2 l).prod nest, (perim 2 x.1).toReal = l ∧ mass 2 x.1 < ⊤ :=
    Measure.quasiMeasurePreserving_fst.ae h1
  exact h2

theorem pair_integral (hM : E1_marks) {l : ℝ} (hl : 0 < l) (p : ℝ) :
    ∫⁻ y, test p y ∂(coreLaw l).prod (coreLaw l) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), window p l (u + v) *
        (ENNReal.ofReal u * S04.areaDensity 1 l u) *
        (ENNReal.ofReal v * S04.areaDensity 1 l v) := by
  have := (hM l hl).1
  have : SFinite (coreLaw l) := by unfold coreLaw; infer_instance
  have hw : Measurable fun x : ℝ × ℝ => window p l (x.1 + x.2) :=
    (measurable_window p).comp (measurable_const.prodMk (measurable_fst.add measurable_snd))
  have hd : Measurable fun v : ℝ => ENNReal.ofReal v * S04.areaDensity 1 l v :=
    measurable_id.ennreal_ofReal.mul (P90.measurable_areaDensity 1 l)
  let g : ℝ → ℝ≥0∞ := fun u => ∫⁻ v in Ioi (0 : ℝ), window p l (u + v) *
    (ENNReal.ofReal v * S04.areaDensity 1 l v)
  have hg : Measurable g :=
    Measurable.lintegral_prod_right (f := fun u v => window p l (u + v) *
      (ENNReal.ofReal v * S04.areaDensity 1 l v)) (hw.mul (hd.comp measurable_snd))
  rw [lintegral_prod _ (measurable_test p).aemeasurable]
  calc
    _ = ∫⁻ x, g (mass 2 x.1).toReal ∂coreLaw l := by
      apply lintegral_congr_ae
      filter_upwards [side_ae hM hl] with x hx
      have hx' : Measurable fun v : ℝ => window p l ((mass 2 x.1).toReal + v) :=
        hw.comp (measurable_const.prodMk measurable_id)
      refine Eq.trans ?_ (side_integral hM hl hx')
      apply lintegral_congr_ae
      filter_upwards [side_ae hM hl] with y hy
      simp only [test, total, hy.1, ENNReal.toReal_add hx.2.ne hy.2.ne]
    _ = _ := by
      rw [side_integral hM hl hg]
      apply lintegral_congr
      intro u
      have hu : Measurable fun v : ℝ => window p l (u + v) *
          (ENNReal.ofReal v * S04.areaDensity 1 l v) :=
        (hw.comp (measurable_const.prodMk measurable_id)).mul hd
      refine (lintegral_mul_const _ hu).symm.trans ?_
      exact lintegral_congr fun v => by ring

/-- **Gap6 of P620**: the pair law and the two area laws give the triple integral. -/
theorem Gap6_of : CriticalFK.P620.Gap6 := by
  intro hA hM J C hJ _ hP p _
  rw [cut_test hA hJ p, hP _ (measurable_test p), densityMoment]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro l hl
  exact congrArg _ (pair_integral hM hl p)

#print axioms Gap6_of
end CriticalFK.P777
