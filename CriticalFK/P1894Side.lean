import CriticalFK.P1894From

/-! P1894: fields, coins and seeds: what the seeds show is independent of the field. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1894
open CriticalFK.I01 P1759

variable {V I : Type} [MeasurableSpace V] [Fintype I] {H : V → I × SeedKey → ℕ → Prop} {ref : V → ℕ → Bool}

/-- Field and pools. -/
def showAll (H : V → I × SeedKey → ℕ → Prop) (ref : V → ℕ → Bool) (r : (V × (ℕ → Bool)) × (I → Seeds)) : V × (I → Seeds) :=
  (r.1.1,fromCoins H ref r.1.1 (r.1.2,r.2))

omit [Fintype I] in
theorem showAll_measurable (hH : ∀ q n, MeasurableSet {v | H v q n}) (hr : ∀ n, Measurable fun v => ref v n) : Measurable (showAll H ref) :=
  measurable_fst.fst.prodMk ((fromCoins_measurable hH hr).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))

theorem side_law (τ : Measure V) [IsProbabilityMeasure τ] (hH : ∀ q n, MeasurableSet {v | H v q n}) (hr : ∀ n, Measurable fun v => ref v n)
    (h1 : ∀ v q n m, H v q n → H v q m → n = m) (h2 : ∀ v q q' n, H v q n → H v q' n → q = q') :
    ((τ.prod coins).prod (Measure.pi fun _ : I => seedsLaw)).map (showAll H ref) = τ.prod (Measure.pi fun _ => seedsLaw) := by
  have mΦ := showAll_measurable hH hr
  have mF := fromCoins_measurable hH hr
  have mΨ : Measurable fun r : V × ((ℕ → Bool) × (I → Seeds)) => (r.1,fromCoins H ref r.1 r.2) := measurable_fst.prodMk mF
  have e : ((τ.prod coins).prod (Measure.pi fun _ : I => seedsLaw)).map (showAll H ref) =
      (τ.prod (coins.prod (Measure.pi fun _ : I => seedsLaw))).map fun r => (r.1,fromCoins H ref r.1 r.2) := by
    rw [← (measurePreserving_prodAssoc τ coins (Measure.pi fun _ : I => seedsLaw)).map_eq, Measure.map_map mΨ (MeasurableEquiv.measurable _)]
    rfl
  rw [e]
  ext A hA
  rw [Measure.map_apply mΨ hA, Measure.prod_apply (mΨ hA), Measure.prod_apply hA]
  refine lintegral_congr fun v => ?_
  have h4 := congrArg (fun m => m (Prod.mk v ⁻¹' A)) (fromCoins_law hH hr v (h1 v) (h2 v))
  rw [← h4]
  exact (Measure.map_apply (mF.comp measurable_prodMk_left) (measurable_prodMk_left hA)).symm

end CriticalFK.P1894
