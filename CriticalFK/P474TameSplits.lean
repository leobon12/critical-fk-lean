import CriticalFK.P474DriverInverse
import CriticalFK.P474GeneralInverse
import CriticalFK.P474GeneralFields
import CriticalFK.P474PostSplits

/-! Remaining-disk split lengths on every tame sample. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474.TameSamples
open S05
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem ma_meas {Z : X → ℂ} (hZ : Measurable Z) :
    Measurable fun x => P114.Ma (P.disk x) (Z x) :=
  P110.measurable_mo P.disk_meas.fst.snd P.mid_meas hZ

theorem postDisk_meas (γ : ℝ) {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => (stateAt γ (P.disk x) (P.geo x) (T x)).disk.1 := by
  have h := (P.targetRegion hT).pulledDisk_meas γ P.disk_meas.fst.fst
  simpa only [P.targetRegion_eq hT, stateAt] using h

theorem targetPrime_meas {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => primePreimage
      (componentChart (targetComponent (P.disk x) (P.geo x) (T x))) (P.disk x).2 := by
  have h := (P.targetRegion hT).prime_meas P.disk_meas.snd
  simpa only [P.targetRegion_eq hT] using h

theorem tipPrime_meas (hc : ∀ x, Continuous (P.geo x).driver) {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => tipPrime (P.disk x) (P.geo x) (T x)
      (componentChart (targetComponent (P.disk x) (P.geo x) (T x))) := by
  have hz (n : ℕ) : Complex.I / ((n : ℂ) + 1) ∈ QuantumZipper.H := by
    show 0 < (Complex.I / ((n : ℂ) + 1)).im
    have he : Complex.I / ((n : ℂ) + 1) =
        ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [he]
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, mul_one, mul_zero, add_zero] using
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  unfold tipPrime
  refine measurable_limUnder fun n => ?_
  have hi := driverInverse_meas
    (fun t => (P106.measurable_driver t).comp P.geo_meas) hc hT
    measurable_const (fun _ => hz n)
  have hm := P.ma_meas hi
  have hm' := (P.targetRegion hT).inverse_meas hm
  convert hm' using 1
  funext x
  rw [P.targetRegion_eq hT]
  congr 1
  exact P114.ma_chart (P.marks x) (le_of_lt (driverInverse_mem (hc x) (T x) (hz n)))

theorem splitAt_meas (hc : ∀ x, Continuous (P.geo x).driver) (γ : ℝ) {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => splitAt γ (P.disk x) (P.geo x) (T x) := by
  have hb : Measurable fun x => (stateAt γ (P.disk x) (P.geo x) (T x)).disk.1.2.2 :=
    (P.postDisk_meas γ hT).snd.snd
  have hs : Measurable fun x => (stateAt γ (P.disk x) (P.geo x) (T x)).source :=
    P.tipPrime_meas hc hT
  have ht : Measurable fun x => (stateAt γ (P.disk x) (P.geo x) (T x)).target :=
    P.targetPrime_meas hT
  have ha := (measurable_arcMass.comp (hb.prodMk (hs.prodMk ht))).ennreal_toReal
  exact ha.prodMk (((P91.measurable_mass.comp hb).ennreal_toReal).sub ha)

end CriticalFK.P474.TameSamples
