import CriticalFK.P1920Side

/-! P2243, Way B: ring word, two disks, coin of the marked loop and tapes of the two sides are independent. (Same statement and proof as `P2119.coin_law`; repeated here because
`P2119Law` imports files which use the law of the private tapes, and this file must stand in front of them.) -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2243
open I01 S03 S08 S48 P656 P659
open P1920 (tapes tapes_measurable)

theorem side_coin_measurable : Measurable fun x : PalmSample => physicalDirection x.2.1 x.2.2 := by
  have h := readSeed_measurable (fun k M t => ((0 : Fin 6), ([] : List ℕ), physicalLoopKey (ST1.representative M) t))
  refine measurable_to_bool ?_
  convert measurableSet_lt h (measurable_const (a := (1 / 2 : ℝ))) using 1
  ext x; simp [physicalDirection, loopSign]

theorem side_codes_measurable : Measurable fun x : PalmSample => (readCode x, (physicalDirection x.2.1 x.2.2, tapes P505.ring_law x)) :=
  readCode_measurable.prodMk (side_coin_measurable.prodMk (tapes_measurable P505.ring_law))

theorem side_coin_law {P : ℝ} (hP : 0 < P) :
    (pairLaw P).map (fun x => (readCode x, (physicalDirection x.2.1 x.2.2, tapes P505.ring_law x))) =
      (mixedCode P).prod (fairBit.prod (Measure.pi fun _ : Bool => seedsLaw)) := by
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure fairBit := fairBit_probability
  refine pairLaw_independent P505.ring_law hP _ (side_coin_measurable.prodMk (tapes_measurable P505.ring_law)) _ fun k y t => ?_
  have hk := P1920.keys_good P505.ring_law k y.1 t
  rw [← sign_groups_law hk.1]
  congr 1
  funext u
  refine Prod.ext ?_ rfl
  change loopSign u _ = coin (u _)
  rw [hk.2.1]; rfl

end CriticalFK.P2243
