import CriticalFK.P1797Row
import CriticalFK.P1684Final
import CriticalFK.P1629Compiler

/-! P1797: the target `P1629.Gap14` (`LinksCounted`): all transport and threshold rows count all their slots. The assembly is that of `P1684.Gap3_from`; the set of
formulas `box1` depends on the code only. That a created and a consumed interface have many common slots (`P1684.Spread`) is `P1684.spread_of`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P1797
open I01 P965 P1514 P1684
open P1683 (reqs clean_ev)

/-- **`P1629.Gap14`**: every transport and threshold row counts ALL its slots, also the inner slots of the slices. -/
theorem Gap14_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1629.Gap14 := by
  intro Ω _ p hp B b hb c bound
  have pp := hp.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hk := extraction_of hp
  have mt : Measurable fun ω => (p.limit ω).tree := by
    rcases hk with hp | ⟨n, hp⟩
    · exact hp.2.2.1.2.1
    · exact hp.2.2.2.1.2.1
  have h1 := typical_ae hT hF hk hp.limits
  have h2 : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1374.Base p z.1 ∧ ∀ A, P1160.Good (P1160.val (p.limit z.1) A) :=
    Measure.quasiMeasurePreserving_fst.ae h1
  refine ⟨box1 _ _ (rowd c), ?_⟩
  filter_upwards [h2, P1160.quiet_ae mt (h1.mono fun ω h => h.2), P1338.good_ae hT hF hk hp.limits c.key.requests] with z a1 a2 a3 hz
  have hR : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := (hz.2.1 : ∀ᶠ j in atTop, _).mono fun j hj => hj.2
  have H : Typ p z.1 z.2 c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  have S := spread_of (a3 (hR.mono fun j hj => hj.1))
  have W : ∀ᶠ j in atTop, ∀ i < (reqs c).length, ∀ k < 2, ∀ i' < (reqs c).length, ∀ k' < 2,
      Wide (p.finite j z.1) (p.scale j) c.key.requests z.2 (lots c) i k i' k' :=
    (finite_Iio _).eventually_all.2 fun i _ => (finite_Iio _).eventually_all.2 fun k _ => (finite_Iio _).eventually_all.2 fun i' _ =>
      (finite_Iio _).eventually_all.2 fun k' _ => S (lots c) i k i' k'
  filter_upwards [hR, sit_ev H, clean_ev H, W] with j k1 k2 k3 k4
  exact P1797.rows_of k1 (nice_of k1 k2 k3) fun i k i' k' h1 h2 h3 h4 => k4 i h1 k h2 i' h3 k' h4

end CriticalFK.P1797
#print axioms CriticalFK.P1797.Gap14_of
