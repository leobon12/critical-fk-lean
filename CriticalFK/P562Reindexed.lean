import CriticalFK.P562Records
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P562
open I01

abbrev TapeIndex (c : FiniteChartCode) := Fin c.blocks × (ℕ × SeedKey)

def reindexedTape (c : FiniteChartCode) (f : TapeIndex c → SeedKey)
    (u : Seeds) : Fin c.blocks → BlockSeeds := fun b i k => u (f (b,i,k))

theorem reindexedTape_measurable (c : FiniteChartCode) (f : TapeIndex c → SeedKey) :
    Measurable (reindexedTape c f) := by unfold reindexedTape; fun_prop

theorem reindexedTape_law (c : FiniteChartCode) (f : TapeIndex c → SeedKey)
    (hf : Function.Injective f) :
    seedsLaw.map (reindexedTape c f) = Measure.pi (fun _ : Fin c.blocks => blockSeedsLaw) := by
  haveI : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have hflat := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : SeedKey => seedLaw) hf
  have houter := Measure.infinitePi_map_curry
    (fun (_ : Fin c.blocks) (_ : ℕ × SeedKey) => seedLaw)
  have hinner := Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : SeedKey) => seedLaw)
  have hpi := Measure.infinitePi_map_pi
    (fun _ : Fin c.blocks => Measure.infinitePi (fun _ : ℕ × SeedKey => seedLaw))
    (fun _ : Fin c.blocks => (MeasurableEquiv.curry ℕ SeedKey ℝ).measurable)
  rw [hinner] at hpi
  have htriple : (Measure.infinitePi fun _ : TapeIndex c => seedLaw).map
      (fun v b i k => v (b,i,k)) =
      Measure.pi (fun _ : Fin c.blocks => blockSeedsLaw) := by
    calc
      _ = ((Measure.infinitePi fun _ : TapeIndex c => seedLaw).map
            (MeasurableEquiv.curry (Fin c.blocks) (ℕ × SeedKey) ℝ)).map
          (fun v b => MeasurableEquiv.curry ℕ SeedKey ℝ (v b)) :=
        (Measure.map_map (by fun_prop) (by fun_prop)).symm
      _ = _ := by
        rw [houter, hpi, Measure.infinitePi_eq_pi]
        rfl
  have h := congrArg (Measure.map (fun v : (TapeIndex c → ℝ) =>
    fun b i k => v (b,i,k))) hflat
  rw [Measure.map_map (by fun_prop) (by fun_prop), htriple] at h
  exact h

end CriticalFK.P562
