import CriticalFK.P492CellMass
import CriticalFK.P492SmallCells
import CriticalFK.P492Probability

/-! A measurable sufficient test, on the limit sample alone, for resolving the disk. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

def ResolveGood (T : TreeSpace Ω) (η : ℝ) (N : ℕ) (ω : Ω) : Prop :=
  ∃ d, d ≤ N ∧ SmallCells T d η ω ∧ ∃ J : Finset (Addr d),
    (T.disk ω).totalArea - η < ∑ a ∈ J, mass T a ω ∧
    ∀ a ∈ J, Guard T (radius N) a ω ∧ UniformMass T a N (η / (J.card + 1)) ω

theorem measurable_const_prop (p : Prop) : MeasurableSet {ω : Ω | p} := by
  by_cases hp : p <;> simp [hp]

theorem resolveGood_measurable (hT : IsDiskTree T) (η : ℝ) (N : ℕ) :
    MeasurableSet {ω | ResolveGood T η N ω} := by
  unfold ResolveGood
  simp only [setOf_exists]
  apply MeasurableSet.iUnion fun d => ?_
  apply (measurable_const_prop (d ≤ N)).inter
  apply (smallCells_measurable hT d η).inter
  change MeasurableSet {ω | ∃ J : Finset (Addr d), _}
  simp only [setOf_exists]
  apply MeasurableSet.iUnion fun J => ?_
  apply (measurableSet_lt ((measurable_totalArea.comp hT.2.1).sub_const η)
    (Finset.measurable_sum _ (fun a _ => measurable_mass hT a))).inter
  change MeasurableSet {ω | ∀ a ∈ J, _}
  simp only [setOf_forall]
  apply MeasurableSet.iInter fun a => ?_
  apply MeasurableSet.iInter fun _ => ?_
  exact (guard_measurable hT _ a).inter (uniformMass_measurable hT a N _)

theorem resolveGood_eventually {ω : Ω} (hG : ∀ d, Her T d ω)
    (hm : ∀ ε > 0, ∃ d, ∀ K ∈ cells T d ω, Metric.diam K < ε)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ N in atTop, ResolveGood T η N ω := by
  obtain ⟨d, hd⟩ := mesh_smallCells hG hm hη
  obtain ⟨J, hJ, hmass⟩ := finite_mass (hG d) hη
  have hη' : 0 < η / ((J.card : ℝ) + 1) := by positivity
  have hall : ∀ᶠ N in atTop, ∀ a ∈ J, Guard T (radius N) a ω ∧
      UniformMass T a N (η / (J.card + 1)) ω := by
    rw [Filter.eventually_all_finset]
    exact fun a ha => (guard_eventually (hJ a ha)).and (uniformMass_eventually (hJ a ha) hη')
  filter_upwards [eventually_ge_atTop d, hall] with N hN hN'
  exact ⟨d, hN, hd, J, hmass, hN'⟩

theorem resolveGood_bad_tendsto (hmesh : TreeMesh) (hT : IsDiskTree T)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N => T.law {ω | ¬ ResolveGood T η N ω}) atTop (𝓝 0) := by
  haveI := hT.1
  apply measure_bad_tendsto (fun N => (resolveGood_measurable hT η N).nullMeasurableSet)
  filter_upwards [ae_all_iff.2 (fun d => ae_her hT d), hmesh Ω T hT] with ω hG hm
  exact resolveGood_eventually hG hm hη

#print axioms resolveGood_bad_tendsto
end CriticalFK.P492
