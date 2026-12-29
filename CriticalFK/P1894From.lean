import CriticalFK.P1894List

/-! P1894: finitely many pools which show coins, for one fixed field: they are independent and uniform. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1894
open CriticalFK.I01 P1759

section law
variable {X V I : Type} [MeasurableSpace X] [MeasurableSpace V] [Fintype I]

instance coins_prob : IsProbabilityMeasure coins := by unfold coins; infer_instance

theorem seeds_curry : (Measure.infinitePi fun _ : I × SeedKey => seedLaw).map (MeasurableEquiv.curry I SeedKey ℝ) = Measure.pi fun _ : I => seedsLaw := by
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.infinitePi_map_curry (fun (_ : I) (_ : SeedKey) => seedLaw)

/-- The seeds from coins b. -/
def fromCoins (H : V → I × SeedKey → ℕ → Prop) (ref : V → ℕ → Bool) (v : V) (r : (ℕ → Bool) × (I → Seeds)) : I → Seeds := fun i k =>
  tilt (∃ n, H v (i,k) n ∧ r.1 n = ref v n) (∃ n, H v (i,k) n ∧ r.1 n ≠ ref v n) (r.2 i k)

variable {H : V → I × SeedKey → ℕ → Prop} {ref : V → ℕ → Bool}

omit [Fintype I] in
theorem fromCoins_measurable (hH : ∀ q n, MeasurableSet {v | H v q n}) (hr : ∀ n, Measurable fun v => ref v n) :
    Measurable fun r : V × ((ℕ → Bool) × (I → Seeds)) => fromCoins H ref r.1 r.2 := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
  have hb : ∀ n, Measurable fun r : V × ((ℕ → Bool) × (I → Seeds)) => r.2.1 n := fun n => (measurable_pi_apply n).comp measurable_snd.fst
  have he : ∀ n, MeasurableSet {r : V × ((ℕ → Bool) × (I → Seeds)) | r.2.1 n = ref r.1 n} := fun n =>
    measurableSet_eq_fun (hb n) ((hr n).comp measurable_fst)
  refine tilt_measurable ?_ ?_ ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd.snd))
  · simp only [ofPred_exists, ofPred_and]
    exact .iUnion fun n => (measurable_fst (hH (i,k) n)).inter (he n)
  · simp only [ofPred_exists, ofPred_and]
    exact .iUnion fun n => (measurable_fst (hH (i,k) n)).inter (he n).compl

theorem fromCoins_law (hH : ∀ q n, MeasurableSet {v | H v q n}) (hr : ∀ n, Measurable fun v => ref v n) (v : V)
    (h1 : ∀ q n m, H v q n → H v q m → n = m) (h2 : ∀ q q' n, H v q n → H v q' n → q = q') :
    (coins.prod (Measure.pi fun _ : I => seedsLaw)).map (fromCoins H ref v) = Measure.pi fun _ : I => seedsLaw := by
  have hm : Measurable (fromCoins H ref v) := (fromCoins_measurable hH hr).comp measurable_prodMk_left
  have e := list_law (H v) (ref v) h1 h2
  have hc := (MeasurableEquiv.curry I SeedKey ℝ).measurable
  rw [← seeds_curry]
  conv_lhs => rw [← Measure.map_id (μ := coins)]
  rw [Measure.map_prod_map _ _ measurable_id hc, Measure.map_map hm (measurable_id.prodMap hc)]
  conv_rhs => rw [← e]
  rw [Measure.map_map hc (shown_measurable _ _)]
  rfl

end law

end CriticalFK.P1894
