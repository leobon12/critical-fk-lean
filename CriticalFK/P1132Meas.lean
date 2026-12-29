import CriticalFK.P1132Cert

/-! Measurability of the codes and of the selected chart in the open set. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Metric
open MoT.S05M2 (rpt Disky rmap rinv)
open scoped Classical
namespace CriticalFK.P1132

theorem measurable_mob (θ : ℝ) : Measurable (mob θ) := by
  unfold mob QuantumZipper.CA.cayley
  fun_prop

theorem measurable_cht (c : ℚ × ℚ) (θ : ℚ) (z : ℂ) : Measurable fun V : Window => cht V c θ z :=
  MoT.S05M2.measurable_rmap.comp
    (measurable_id.prodMk (measurable_const.prodMk measurable_const))

theorem measurableSet_code (U : Window) (c : ℚ × ℚ) (θ : ℚ) :
    MeasurableSet {V : Window | Code U V c θ} := by
  have hx : Measurable fun V : Window => xinf (points U) (cht V c θ) :=
    measurable_xinf (measurable_cht c θ)
  have h1 : MeasurableSet {V : Window | Disky V (rpt c)} :=
    (measurable_id.prodMk measurable_const : Measurable fun V : Window => (V, rpt c))
      MoT.S05M2.measurableSet_disky
  have h2 : MeasurableSet {V : Window | xinf (points U) (cht V c θ) ≠ ⊥} :=
    hx (measurableSet_singleton _).compl
  have h3 : MeasurableSet {V : Window | xinf (points U) (cht V c θ) ≠ ⊤} :=
    hx (measurableSet_singleton _).compl
  exact h1.inter ((h2.inter h3).inter
    (measurableSet_setOfPred.2 (measurable_touch (measurable_cht c θ))))

theorem measurable_sel (U : Window) (c : ℚ × ℚ) (θ : ℚ) :
    Measurable fun V : Window => sel U V c θ := by
  refine measurable_pi_iff.2 fun z => ?_
  have hs : Measurable fun V : Window => left U V c θ :=
    (measurable_xinf (measurable_cht c θ)).ereal_toReal
  exact MoT.S05M2.measurable_rmap.comp (measurable_id.prodMk (measurable_const.prodMk
    ((measurable_mob θ).comp (measurable_const.add (Complex.measurable_ofReal.comp hs)))))

theorem measurable_comp (c : ℚ × ℚ) : Measurable fun V : Window => MoT.S05M2.cpt V (rpt c) :=
  MoT.S05M2.measurable_cpt.comp (measurable_id.prodMk measurable_const)

end CriticalFK.P1132
