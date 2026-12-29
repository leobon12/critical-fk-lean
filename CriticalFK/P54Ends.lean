import CriticalFK.P54Support
import CriticalFK.P48MobiusMeasurable
import CriticalFK.P11FiniteMarks

/-! The old cylinder ends after normalization by three fresh area samples. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P54
open S01 ST2

/-- Given two finite samples, sending a fixed point to infinity fixes the third. -/
theorem third_of_normalizing_pole {x y z w : ℂ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : normalizingMap ![pt x, pt y, pt z] (pt w) = pole) :
    z = y - w * (y - x) := by
  rw [P48.normalizingMap_triple (pt x) (pt y) (pt z)
    (fun he => hxy (OnePoint.coe_injective he))
    (fun he => hxz (OnePoint.coe_injective he))
    (fun he => hyz (OnePoint.coe_injective he)) (pt w)] at h
  simp [P48.normalizationFormula, P48.finiteCoordinate, pt, pole] at h
  change (if (y - x) * w + (z - y) = 0 then pole else
    pt ((z * (y - x) * w + x * (z - y)) / ((y - x) * w + (z - y)))) = pole at h
  split_ifs at h with he
  · linear_combination he
  · exact (OnePoint.coe_ne_infty _ h).elim

/-- The analogous finite equation at the other old cylinder end. -/
theorem third_of_normalizing_zero {x y z w : ℂ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : normalizingMap ![pt x, pt y, pt z] (pt w) = pt 0) :
    z = x * y / (w * (y - x) + x) := by
  rw [P48.normalizingMap_triple (pt x) (pt y) (pt z)
    (fun he => hxy (OnePoint.coe_injective he))
    (fun he => hxz (OnePoint.coe_injective he))
    (fun he => hyz (OnePoint.coe_injective he)) (pt w)] at h
  simp [P48.normalizationFormula, P48.finiteCoordinate, pt, pole] at h
  change (if (y - x) * w + (z - y) = 0 then pole else
    pt ((z * (y - x) * w + x * (z - y)) / ((y - x) * w + (z - y)))) = pt 0 at h
  split_ifs at h with he
  · exact (OnePoint.infty_ne_coe _ h).elim
  · have hn : z * (y - x) * w + x * (z - y) = 0 :=
      (div_eq_zero_iff.mp (OnePoint.coe_injective h)).resolve_right he
    have hz : z * (w * (y - x) + x) = x * y := by linear_combination hn
    have hd : w * (y - x) + x ≠ 0 := by
      intro hd
      rw [hd, mul_zero] at hz
      exact mul_ne_zero hx hy hz.symm
    exact (eq_div_iff hd).mpr hz

/-- A conditionally independent third sample avoids every measurable graph
of the first two samples when the sampling measure has no atoms. -/
theorem threeMarks_avoid_graph (μ : Measure Sphere) [IsProbabilityMeasure μ]
    (hμ : ∀ x, μ {x} = 0) (F : Sphere × Sphere → Sphere) (hF : Measurable F) :
    ∀ᵐ p ∂threeAreaMarks μ, p 2 ≠ F (p 0, p 1) := by
  apply MoT.S15O3.ae_map_law P11.measurable_triple.aemeasurable
  change ∀ᵐ t ∂μ.prod (μ.prod μ), t.2.2 ≠ F (t.1, t.2.1)
  apply (Measure.ae_prod_iff_ae_ae
    ((measurableSet_eq_fun measurable_snd.snd
      (hF.comp (measurable_fst.prodMk measurable_snd.fst))).compl)).2
  apply Eventually.of_forall
  intro x
  apply (Measure.ae_prod_iff_ae_ae
    ((measurableSet_eq_fun measurable_snd
      (hF.comp (measurable_const.prodMk measurable_fst))).compl)).2
  apply Eventually.of_forall
  intro y
  change ∀ᵐ z ∂μ, z ≠ F (x, y)
  simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using hμ (F (x, y))

theorem threeMarks_avoid_point (μ : Measure Sphere) [IsProbabilityMeasure μ]
    (e : Sphere) (he : μ {e} = 0) :
    ∀ᵐ p ∂threeAreaMarks μ, ∀ i, p i ≠ e := by
  have ha : ∀ᵐ x ∂μ, x ≠ e := by
    simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using he
  have hb : ∀ᵐ t ∂μ.prod μ, t.1 ≠ e ∧ t.2 ≠ e :=
    (Measure.quasiMeasurePreserving_fst.ae ha).and
      (Measure.quasiMeasurePreserving_snd.ae ha)
  apply MoT.S15O3.ae_map_law P11.measurable_triple.aemeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae hb] with t ht hs
  intro i
  fin_cases i <;> simp_all

/-- Each fixed planar point avoids the two randomly positioned old ends. -/
theorem threeMarks_fixed_point_avoids_ends (μ : Measure Sphere) [IsProbabilityMeasure μ]
    (hμ : ∀ x, μ {x} = 0) (w : ℂ) :
    ∀ᵐ p ∂threeAreaMarks μ,
      normalizingMap p (pt w) ≠ pt 0 ∧ normalizingMap p (pt w) ≠ pole := by
  let F₀ : Sphere × Sphere → Sphere := fun p =>
    pt (P11.finiteCoordinate p.1 * P11.finiteCoordinate p.2 /
      (w * (P11.finiteCoordinate p.2 - P11.finiteCoordinate p.1) +
        P11.finiteCoordinate p.1))
  let Finf : Sphere × Sphere → Sphere := fun p =>
    pt (P11.finiteCoordinate p.2 -
      w * (P11.finiteCoordinate p.2 - P11.finiteCoordinate p.1))
  have h₀ : Measurable F₀ := P49.measurable_pt.comp
    (((P11.measurable_finiteCoordinate.comp measurable_fst).mul
      (P11.measurable_finiteCoordinate.comp measurable_snd)).div
      ((measurable_const.mul ((P11.measurable_finiteCoordinate.comp measurable_snd).sub
        (P11.measurable_finiteCoordinate.comp measurable_fst))).add
        (P11.measurable_finiteCoordinate.comp measurable_fst)))
  have hinf : Measurable Finf := P49.measurable_pt.comp
    ((P11.measurable_finiteCoordinate.comp measurable_snd).sub
      (measurable_const.mul ((P11.measurable_finiteCoordinate.comp measurable_snd).sub
        (P11.measurable_finiteCoordinate.comp measurable_fst))))
  filter_upwards [P11.threeMarks_distinct μ hμ, P11.threeMarks_finite (hμ pole),
    threeMarks_avoid_point μ (pt 0) (hμ (pt 0)),
    threeMarks_avoid_graph μ hμ F₀ h₀, threeMarks_avoid_graph μ hμ Finf hinf]
    with p hd hf hz hnot₀ hnotinf
  let v : Fin 3 → ℂ := fun i => P11.finiteCoordinate (p i)
  have hv (i) : pt (v i) = p i := P11.pt_finiteCoordinate (hf i)
  have hinj : Function.Injective v := fun i j he =>
    hd ((hv i).symm.trans ((congrArg pt he).trans (hv j)))
  have h01 : v 0 ≠ v 1 := fun he => (by decide : (0 : Fin 3) ≠ 1) (hinj he)
  have h02 : v 0 ≠ v 2 := fun he => (by decide : (0 : Fin 3) ≠ 2) (hinj he)
  have h12 : v 1 ≠ v 2 := fun he => (by decide : (1 : Fin 3) ≠ 2) (hinj he)
  have hp : p = ![pt (v 0), pt (v 1), pt (v 2)] := by
    ext i
    fin_cases i <;> exact (hv _).symm
  constructor
  · intro he
    rw [hp] at he
    have ht := third_of_normalizing_zero h01 h02 h12
      (fun he => hz 0 ((hv 0).symm.trans (congrArg pt he)))
      (fun he => hz 1 ((hv 1).symm.trans (congrArg pt he))) he
    exact hnot₀ ((hv 2).symm.trans (congrArg pt ht))
  · intro he
    rw [hp] at he
    have ht := third_of_normalizing_pole h01 h02 h12 he
    exact hnotinf ((hv 2).symm.trans (congrArg pt ht))

end CriticalFK.P54
