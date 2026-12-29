import CriticalFK.P888Plan
import CriticalFK.P609Nst
import CriticalFK.P589Charts

/-! Recover independence of the entire field and the raw loop collection. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1001
open S49 ST3 P719

theorem sigma_D2 : SigmaFinite S41.D2 := by
  apply SigmaFinite.of_map S41.D2 P467.measurable_sl.aemeasurable
  rw [P467.map_sl (Or.inl rfl)]
  exact P467.sigma_rho (Or.inl rfl)

theorem root_simple {R : Reader} (hR : Reads R) :
    ∀ᵐ x ∂S44.duoLaw, (R.disk x).IsSimpleDisjoint := by
  filter_upwards [hR.split] with x hx
  simpa [Reader.node] using (hx .left [] ⟨0, x, id⟩ rfl).1

theorem fixed_pull {R : Reader} (hR : Reads R) {w : ℂ} (hw : w ∈ H) :
    (fun x => pull w (R.disk x)) =ᵐ[S44.duoLaw]
      fun x => mapCollection (P612.diskChart w hw) (R.disk x) := by
  filter_upwards [root_simple hR, hR.inside] with x hs hi
  exact P609.pull_eq hw hs hi

theorem fixed_joint {R : Reader} (hR : Reads R) {w : ℂ} (hw : w ∈ H) :
    S44.duoLaw.map (fun x => (x.1, mapCollection (P612.diskChart w hw) (R.disk x))) =
      S41.D2.prod nest := by
  let _ := sigma_D2
  have mm : Measurable (fun x : S44.Duo =>
      mapCollection (P612.diskChart w hw) (R.disk x)) :=
    (mapCollection_continuous (P612.diskChart w hw)).measurable.comp hR.meas.1
  refine (Measure.prod_eq fun A B mA mB => ?_).symm
  rw [← lintegral_indicator_one (mA.prod mB),
    lintegral_map (g := fun x : S44.Duo =>
      (x.1, mapCollection (P612.diskChart w hw) (R.disk x)))
      (measurable_one.indicator (mA.prod mB)) (measurable_fst.prodMk mm)]
  have he : ∀ x : S44.Duo,
      (A ×ˢ B).indicator (1 : Decor → ℝ≥0∞)
        (x.1, mapCollection (P612.diskChart w hw) (R.disk x)) =
      A.indicator 1 x.1 * B.indicator 1 (mapCollection (P612.diskChart w hw) (R.disk x)) := by
    intro x
    by_cases ha : x.1 ∈ A <;>
      by_cases hb : mapCollection (P612.diskChart w hw) (R.disk x) ∈ B <;> simp [ha, hb]
  simp only [he]
  calc
    _ = ∫⁻ x, A.indicator 1 x.1 * B.indicator 1 (pull w (R.disk x)) ∂S44.duoLaw :=
      lintegral_congr_ae ((fixed_pull hR hw).mono fun x hx => by
        dsimp only at hx ⊢
        rw [hx])
    _ = _ := by
      rw [hR.law w hw _ _ (measurable_one.indicator mA) (measurable_one.indicator mB),
        lintegral_indicator_one mB]
      congr 1
      have mi : Measurable (fun x : S44.Duo => A.indicator (1 : HField → ℝ≥0∞) x.1) :=
        (measurable_one.indicator mA).comp measurable_fst
      rw [S44.duoLaw, lintegral_prod (μ := S41.D2)
        (ν := gffLaw hWin (fun _ => 0)) _ mi.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      exact lintegral_indicator_one mA

def baseChart : Sph ≃ₜ Sph := P612.diskChart Complex.I (by change 0 < Complex.I.im; simp)
def rawLaw : Measure LoopCollection := nest.map (mapCollection baseChart.symm)

instance rawLaw_probability : IsProbabilityMeasure rawLaw :=
  (Measure.isProbabilityMeasure_map_iff
    (mapCollection_continuous baseChart.symm).measurable.aemeasurable).2 inferInstance

theorem undo (f : Sph ≃ₜ Sph) (Γ : LoopCollection) :
    mapCollection f.symm (mapCollection f Γ) = Γ := by
  rw [← P38.mapCollection_trans, Homeomorph.self_trans_symm, P38.mapCollection_refl]

theorem raw_joint {R : Reader} (hR : Reads R) :
    S44.duoLaw.map (fun x => (x.1, R.disk x)) = S41.D2.prod rawLaw := by
  have he := congrArg (Measure.map (Prod.map id (mapCollection baseChart.symm)))
    (fixed_joint hR (w := Complex.I) (by change 0 < Complex.I.im; simp))
  have mi := (mapCollection_continuous baseChart.symm).measurable
  change (S44.duoLaw.map (fun x => (x.1, mapCollection baseChart (R.disk x)))).map
    (Prod.map id (mapCollection baseChart.symm)) = _ at he
  have mf : Measurable (fun x : S44.Duo => (x.1, mapCollection baseChart (R.disk x))) :=
    measurable_fst.prodMk ((mapCollection_continuous baseChart).measurable.comp hR.meas.1)
  rw [Measure.map_map (measurable_id.prodMap mi) mf] at he
  simpa only [rawLaw, Function.comp_def, Prod.map_apply, id_eq, undo,
    ← Measure.map_prod_map _ _ measurable_id mi, Measure.map_id] using he

/-- Cancel on one positive finite field slice; the full field law can have infinite mass. -/
theorem cancel_D2 {μ ν : Measure LoopCollection} [SFinite μ] [SFinite ν]
    (h0 : S41.D2 ≠ 0) (he : S41.D2.prod μ = S41.D2.prod ν) : μ = ν := by
  let _ := sigma_D2
  obtain ⟨n, hn⟩ := (Measure.exists_measure_inter_spanningSets_pos (μ := S41.D2) univ).2
    (Measure.measure_univ_pos.2 h0)
  simp only [univ_inter] at hn
  ext B mB
  have h := congrArg (fun M : Measure Decor => M (spanningSets S41.D2 n ×ˢ B)) he
  simp only [Measure.prod_prod] at h
  exact (ENNReal.mul_left_inj hn.ne' (measure_spanningSets_lt_top S41.D2 n).ne).1
    (by simpa only [mul_comm] using h)

theorem chart_law {R : Reader} (hR : Reads R) (h0 : S41.D2 ≠ 0)
    {w : ℂ} (hw : w ∈ H) :
    rawLaw.map (mapCollection (P612.diskChart w hw)) = nest := by
  apply cancel_D2 h0
  have mm := (mapCollection_continuous (P612.diskChart w hw)).measurable
  have he := congrArg (Measure.map (Prod.map id (mapCollection (P612.diskChart w hw))))
    (raw_joint hR)
  rw [Measure.map_map (measurable_id.prodMap mm) (measurable_fst.prodMk hR.meas.1)] at he
  rw [← Measure.map_prod_map _ _ measurable_id mm, Measure.map_id] at he
  exact he.symm.trans (fixed_joint hR hw)

end CriticalFK.P1001
#print axioms CriticalFK.P1001.chart_law
