import CriticalFK.P474TameComponents
import CriticalFK.P474GeneralFields

/-! Cut lengths for tame traces, with zero values off the cut event. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474.TameSamples
open S05
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

def size (γ : ℝ) (n : ℕ) (x : X) : ℝ :=
  if P.valid n x then ((pulledDisk γ (P.disk x).1.1
    (componentChart (points (P.region (rationalPoint n) x)))).2.2 univ).toReal else 0

theorem size_meas (γ : ℝ) (n : ℕ) : Measurable (P.size γ n) := by
  have hd := (P.cutRegions n).pulledDisk_meas γ
    (P.disk_meas.fst.fst.comp measurable_subtype_coe)
  have hm := (P91.measurable_mass.comp hd.snd.snd).ennreal_toReal
  exact hm.dite measurable_const (P.valid_meas n)

theorem size_eq (γ : ℝ) {n : ℕ} {x : X} (hx : P.valid n x) :
    P.size γ n x = ((pulledDisk γ (P.disk x).1.1
      (componentChart (bornRegion (P.disk x) (P.geo x) (rationalPoint n)))).2.2 univ).toReal := by
  rw [size, if_pos hx, P.region_eq]

end CriticalFK.P474.TameSamples
