import CriticalFK.P1118
import CriticalFK.P1302Tape
import CriticalFK.P505
/-! P1404: seeds which an event does not see are independent of it, exactly. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1404
open I01 P562 P564

/-- The law of the reindexed seeds, read by blocks. -/
theorem index_law (c : FiniteChartCode) {f : TapeIndex c → SeedKey} (hf : Function.Injective f)
    {S : Set (Fin c.blocks → BlockSeeds)} (hS : MeasurableSet S) :
    (Measure.infinitePi fun _ : TapeIndex c => seedLaw) {v | (fun b i q => v (b,i,q)) ∈ S} =
      (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) S := by
  have hm : Measurable fun v : TapeIndex c → ℝ => (fun b i q => v (b,i,q) : Fin c.blocks → BlockSeeds) := by fun_prop
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : SeedKey => seedLaw) hf
  rw [← reindexedTape_law c f hf, Measure.map_apply (reindexedTape_measurable c f) hS, ← h,
    Measure.map_apply (by fun_prop) (show MeasurableSet {v : TapeIndex c → ℝ | (fun b i q => v (b,i,q)) ∈ S} from hm hS)]
  rfl

theorem upper (c : FiniteChartCode) {f : TapeIndex c → SeedKey} (hf : Function.Injective f) (P : ℝ)
    (E : Set PalmSample) (hE : ∀ x ∈ E, ∀ u : Seeds, (∀ s ∉ range f, u s = palmTape x s) → P1302.setTape x u ∈ E)
    {S : Set (Fin c.blocks → BlockSeeds)} (hS : MeasurableSet S) :
    pairLaw P (E ∩ {x | reindexedTape c f (palmTape x) ∈ S}) ≤
      pairLaw P E * (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) S := by
  have hm : Measurable fun v : TapeIndex c → ℝ => (fun b i q => v (b,i,q) : Fin c.blocks → BlockSeeds) := by fun_prop
  have h := P1302.fresh f hf P E {v | (fun b i q => v (b,i,q)) ∈ S} (hm hS)
  rw [index_law c hf hS] at h
  refine le_trans h (mul_le_mul_left (measure_mono ?_) _)
  rintro x ⟨u, hu, hs⟩
  exact hE _ hu (palmTape x) fun s h => (hs s h).symm

/-- One event which does not see the seeds of the range of f: the seeds are independent of it, exactly. -/
theorem exact_one (c : FiniteChartCode) {f : TapeIndex c → SeedKey} (hf : Function.Injective f) {P : ℝ} (hP : 0 < P)
    (E : Set PalmSample) (hE : ∀ x ∈ E, ∀ u : Seeds, (∀ s ∉ range f, u s = palmTape x s) → P1302.setTape x u ∈ E)
    {S : Set (Fin c.blocks → BlockSeeds)} (hS : MeasurableSet S) :
    pairLaw P (E ∩ {x | reindexedTape c f (palmTape x) ∈ S}) =
      pairLaw P E * (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) S := by
  have : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P505.ring_law hP
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : IsProbabilityMeasure blockSeedsLaw := by unfold blockSeedsLaw; infer_instance
  have h1 := upper c hf P E hE hS
  have h2 := upper c hf P E hE hS.compl
  have hT : MeasurableSet {x | reindexedTape c f (palmTape x) ∈ S} :=
    ((reindexedTape_measurable c f).comp palmTape_measurable) hS
  have hsplit := measure_inter_add_sdiff (μ := pairLaw P) E hT
  have he : {x | reindexedTape c f (palmTape x) ∈ Sᶜ} = {x | reindexedTape c f (palmTape x) ∈ S}ᶜ := rfl
  rw [he, ← sdiff_eq] at h2
  have hone := measure_add_measure_compl (μ := Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) hS
  rw [measure_univ] at hone
  generalize pairLaw P (E ∩ {x | reindexedTape c f (palmTape x) ∈ S}) = a at *
  generalize pairLaw P (E \ {x | reindexedTape c f (palmTape x) ∈ S}) = b at *
  have he : pairLaw P E ≠ ∞ := measure_ne_top _ _
  generalize pairLaw P E = e at *
  have hs' : (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) Sᶜ ≠ ∞ := measure_ne_top _ _
  generalize (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) S = s at *
  generalize (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) Sᶜ = t at *
  refine le_antisymm h1 ((ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top he hs')).1 ?_)
  calc e * s + e * t = e := by rw [← mul_add, hone, mul_one]
    _ = a + b := hsplit.symm
    _ ≤ a + e * t := by gcongr

end CriticalFK.P1404
#print axioms CriticalFK.P1404.exact_one
