import CriticalFK.P474RegionFields
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Joint source, target and side lengths of remaining components. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S05

theorem measurable_arcMass : Measurable fun p : FiniteMeasure ℂ × ℂ × ℂ =>
    S04.arcMeasure (p.1 : Measure ℂ) p.2.1 p.2.2 univ := by
  have he : (fun p : FiniteMeasure ℂ × ℂ × ℂ =>
      S04.arcMeasure (p.1 : Measure ℂ) p.2.1 p.2.2 univ) =
      fun p => (p.1 : Measure ℂ) univ *
        P91.lenKer p.1 (S04.initialArc p.2.1 (S04.turn p.2.1 p.2.2)) := by
    funext p
    rw [S04.arcMeasure, Measure.restrict_apply_univ, P91.len_smul]
  rw [he]
  refine (P91.measurable_mass.comp measurable_fst).mul ?_
  have hS : MeasurableSet {q : (FiniteMeasure ℂ × ℂ × ℂ) × ℂ |
      q.2 ∈ S04.initialArc q.1.2.1 (S04.turn q.1.2.1 q.1.2.2)} :=
    (P91.measurableSet_circle.preimage measurable_snd).inter
      (measurableSet_lt
        (P91.measurable_turn.comp (measurable_fst.snd.fst.prodMk measurable_snd))
        (P91.measurable_turn.comp (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd)))
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
    (κ := P91.lenKer.comap (Prod.fst : FiniteMeasure ℂ × ℂ × ℂ → FiniteMeasure ℂ)
      measurable_fst) hS

namespace RawSamples
variable {X : Type} [MeasurableSpace X] (P : RawSamples X)

def targetRegion {T : X → ℝ≥0} (hT : Measurable T) : RegionSamples X where
  region x := win (targetComponent (P.disk x) (P.geo x) (T x))
  meas := P.target_meas hT
  sub x := by
    change interior (targetComponent _ _ _) ⊆ _
    exact interior_subset.trans (P114.comp_sub_ball (P.marks x) (P.gen x).tame _)
  conn x := by
    have hc := P114.tch_cht (P.marks x) (P.gen x).tame (P.gen x).full0 (T x)
    change IsConnected (interior (targetComponent _ _ _))
    rw [hc.uo.interior_eq]
    have he := hc.bij.image_eq
    rw [← he]
    exact (Metric.isConnected_ball (by norm_num : (0 : ℝ) < 1)).image _ hc.diff.continuousOn
  simply x := by
    have hc := P114.tch_cht (P.marks x) (P.gen x).tame (P.gen x).full0 (T x)
    change IsSimplyConnected (interior (targetComponent _ _ _))
    rw [hc.uo.interior_eq]
    refine P112.simply (P103.pathTo (P.disk x) (P.gen x).tame (T x)) ?_ ?_
    · show ‖parentTrace (P.disk x) (P.geo x) (0 * T x)‖ = 1
      rw [zero_mul]; exact P112.trace_zero (P.marks x) (P.gen x).tame (P.gen x).full0
    · rw [P103.range_pathTo]
      exact (P112.target_spec (P.marks x) (P.gen x).tame (T x)).1
  chart x := by
    have hc := P114.tch_cht (P.marks x) (P.gen x).tame (P.gen x).full0 (T x)
    change P112.Cht (interior (targetComponent _ _ _)) (componentChart (interior _))
    rw [hc.uo.interior_eq]
    exact hc

theorem targetRegion_eq {T : X → ℝ≥0} (hT : Measurable T) (x : X) :
    points ((P.targetRegion hT).region x) = targetComponent (P.disk x) (P.geo x) (T x) :=
  (P114.tch_cht (P.marks x) (P.gen x).tame (P.gen x).full0 (T x)).uo.interior_eq

theorem postDisk_meas (γ : ℝ) {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => (stateAt γ (P.disk x) (P.geo x) (T x)).disk.1 := by
  have h := (P.targetRegion hT).pulledDisk_meas γ P.disk_meas.fst.fst
  simpa only [P.targetRegion_eq hT, stateAt] using h

theorem targetPrime_meas {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => primePreimage
      (componentChart (targetComponent (P.disk x) (P.geo x) (T x))) (P.disk x).2 := by
  have h := (P.targetRegion hT).prime_meas P.disk_meas.snd
  simpa only [P.targetRegion_eq hT] using h

theorem tipPrime_meas {T : X → ℝ≥0} (hT : Measurable T) :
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
  have hm := P.ma_meas (P106.minv_meas P.geo_meas hT measurable_const (fun _ => hz n))
  have hm' := (P.targetRegion hT).inverse_meas hm (fun x => ?_)
  · convert hm' using 1
    funext x
    rw [P.targetRegion_eq hT, P106.Wr_eq (P.gen x).ok]
    congr 1
    exact P114.ma_chart (P.marks x)
      (le_of_lt (P106.inv_mem (P.gen x) (T x) (hz n)).1)
  · rw [P.targetRegion_eq hT, P114.target_ma (P.marks x) (P.gen x),
      P106.Wr_eq (P.gen x).ok]
    exact mem_image_of_mem _ (P106.inv_mem (P.gen x) (T x) (hz n))

theorem splitAt_meas (γ : ℝ) {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => splitAt γ (P.disk x) (P.geo x) (T x) := by
  have hb : Measurable fun x => (stateAt γ (P.disk x) (P.geo x) (T x)).disk.1.2.2 :=
    (P.postDisk_meas γ hT).snd.snd
  have hs : Measurable fun x => (stateAt γ (P.disk x) (P.geo x) (T x)).source :=
    P.tipPrime_meas hT
  have ht : Measurable fun x => (stateAt γ (P.disk x) (P.geo x) (T x)).target :=
    P.targetPrime_meas hT
  have ha := (measurable_arcMass.comp (hb.prodMk (hs.prodMk ht))).ennreal_toReal
  exact ha.prodMk (((P91.measurable_mass.comp hb).ennreal_toReal).sub ha)

end RawSamples
end CriticalFK.P474
