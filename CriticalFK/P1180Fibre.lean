import CriticalFK.P1180Glue
import CriticalFK.P1180Pair

/-! P1180: at almost every wall which a window misses, drawing the noise of the window again
leaves the conditional law unchanged; hence the intensity reads the kept part of the field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall joint
open LQGMetric LQGMetric.Blueprint
open scoped ENNReal

namespace CriticalFK.P1180
open S10 P1013 P1075 P206

section
variable {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)
  {L : PalmSample → PlaneField} (hm : Measurable L)
  (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2)
  (hs : ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → SmallCarpet ⊤ (pt ⁻¹' W.loop.trace))
  {V : Window} (hV : ZBAdmissible V) (P : AuxiliaryProjection V)
  {E : Set S10.Wall} (hE : MeasurableSet E) (hfin : wallCampbell Q (Prod.snd ⁻¹' E) < ∞)
  (hVE : ∀ W ∈ E, ∀ z ∈ points V, pt z ∉ W.loop.trace)
  [IsFiniteMeasure (joint Q L E)]

include hQ hm he hs hV hE hfin hVE in
/-- **Drawing the noise again does not change the conditional law at the wall.** -/
theorem ae_resample : ∀ᵐ W ∂(joint Q L E).fst,
    ((fieldKernel Q L E W).prod (noiseLaw P)).map (fun q => q.1 - P.map q.1 + q.2) = fieldKernel Q L E W := by
  choose f h1 h2 h3 using fun i : Tst => exists_tests hV P (tst i)
  have h4 : ∀ᵐ W ∂(joint Q L E).fst, W ∈ E :=
    ae_wall hm (R := fun W => W ∈ E) (ae_restrict_mem (measurable_snd hE))
  have h5 : ∀ᵐ W ∂(joint Q L E).fst, ∀ i, ∀ᵐ T ∂fieldKernel Q L E W,
      Tendsto (fun n => T (lap (f i n))) atTop (𝓝 (P.map T (tst i))) :=
    ae_all_iff.2 fun i => ae_fibre hQ hm he (h3 i)
  -- a measurable form of regularity
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 P202.ae_lift_regular)
  have h6 := ae_moved P hNm hN0
  filter_upwards [h4, h5, ae_fits hQ hm he hs hE hfin, ae_fibre hQ hm he h6] with W a b c d
  refine resample_law (hVE W a) c P.measurable (noise_char P) f h1 h2 b ?_
  have hms : MeasurableSet {q : PlaneField × PlaneField | reduceField commonPeriod (q.1 - P.map q.1 + q.2) ∉ N} :=
    ((Lib.N21_2Fin.measurable_reduce commonPeriod).comp (measurable_move P)) hNm.compl
  have h7 := (Measure.ae_prod_iff_ae_ae hms).2 d
  filter_upwards [h7] with q hq
  exact not_not.1 (fun hn => hq (hN hn)) _ rfl
end

end CriticalFK.P1180
