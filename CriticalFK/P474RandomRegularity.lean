import CriticalFK.P474Families
import CriticalFK.P474EndpointLaw

/-! Regularity on the original sample space for marks independent of the field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem measurable_signed_geometry : Measurable SignedRecord.geometry :=
  (comap_measurable (fun e : SignedRecord => (e.geometry, e.revealed))).fst

theorem measurable_geo (ht : S44.Q13_transport) :
    Measurable fun p : ℝ × ℂ × ℂ × Fld dWin => S44.geo p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  measurable_signed_geometry.comp ht.1

theorem measurableSet_fair : MeasurableSet {g : S05.Geometry | P100.Fair g} :=
  P103.measurableSet_tame.inter
    (((measurable_pi_apply 0).comp P112.measurable_full) (measurableSet_singleton (0 : ℂ)))

theorem geo_regular (ht : S44.Q13_transport) {c : ℝ} {x y : ℂ}
    (hxy : S44.GoodMarks x y) :
    ∀ᵐ J ∂S44.levelLaw c, P100.Fair (S44.geo c x y J) ∧
      EndpointRegular (S44.geo c x y J) := by
  have H := crit_fair.and crit_endpoints
  rw [← (ht.2.1 c x y hxy).2] at H
  filter_upwards [ae_of_ae_map (ht.2.1 c x y hxy).1.aemeasurable H] with J hJ
  simpa only [S44.geo, S44.geometry_eq c x y J hxy] using hJ

theorem random_geo_regular (ht : S44.Q13_transport)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℝ)
    {X Y : Ω → ℂ} (hx : Measurable X) (hy : Measurable Y)
    (hg : ∀ᵐ ω ∂μ, S44.GoodMarks (X ω) (Y ω)) :
    ∀ᵐ w ∂μ.prod (S44.levelLaw c), P100.Fair (S44.geo c (X w.1) (Y w.1) w.2) ∧
      EndpointRegular (S44.geo c (X w.1) (Y w.1) w.2) := by
  have := field_prob c
  have hm : Measurable fun w : Ω × Fld dWin => S44.geo c (X w.1) (Y w.1) w.2 :=
    (measurable_geo ht).comp (measurable_const.prodMk
      ((hx.comp measurable_fst).prodMk ((hy.comp measurable_fst).prodMk measurable_snd)))
  apply (Measure.ae_prod_iff_ae_ae
    ((measurableSet_fair.inter measurableSet_endpointRegular).preimage hm)).2
  exact hg.mono fun _ h => geo_regular ht h

theorem random_geo_list_regular (ht : S44.Q13_transport)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℝ)
    {X : Ω → ℂ} {Y : Ω → ℕ → ℂ} (hx : Measurable X) (hy : Measurable Y)
    (hg : ∀ᵐ ω ∂μ, ∀ n, S44.GoodMarks (X ω) (Y ω n)) :
    ∀ᵐ w ∂μ.prod (S44.levelLaw c), ∀ n,
      P100.Fair (S44.geo c (X w.1) (Y w.1 n) w.2) ∧
      EndpointRegular (S44.geo c (X w.1) (Y w.1 n) w.2) :=
  ae_all_iff.2 fun n => random_geo_regular ht μ c (X := X) (Y := fun ω => Y ω n) hx
    ((measurable_pi_apply n).comp hy) (hg.mono fun _ h => h n)

end CriticalFK.P474
