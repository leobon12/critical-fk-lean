import CriticalFK.P931Plan

/-! The quantum payload and the pinch access do not change a raw field chart. -/
noncomputable section
open Set Filter MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P979
open S07

theorem raw_projection (γ : ℝ) (d : S05.MarkedD) (g : S05.Geometry) (n : ℕ) :
    (S05.rawCut γ d g n).map (fun ch => (ch.chart, ch.positive)) =
      (S05.rawCut γ (geometricMarks d.1.2 d.2) g n).map
        (fun ch => (ch.chart, ch.positive)) := by
  have hb : S05.birthTime d g = S05.birthTime (geometricMarks d.1.2 d.2) g := rfl
  have hr : S05.bornRegion d g = S05.bornRegion (geometricMarks d.1.2 d.2) g := rfl
  have ht : S05.targetComponent d g = S05.targetComponent (geometricMarks d.1.2 d.2) g := rfl
  unfold S05.rawCut
  dsimp only
  simp only [hb, hr, ht]
  split_ifs <;> rfl

theorem offspring_raw {d : S05.MarkedD} {g : S05.Geometry} {n : ℕ}
    {ch : S05.PinchDisk S05.D}
    (hc : (cutReadout 2 (d, g)).exploration.offspring n = some ch) :
    ∃ raw, S05.rawCut 2 (geometricMarks d.1.2 d.2) g n = some raw ∧
      raw.chart = ch.chart ∧ raw.positive = ch.positive := by
  change (S05.rawCut 2 d g n).map (S05.pinchChild 2 d g) = some ch at hc
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hc
  have he := raw_projection 2 d g n
  rw [hr] at he
  obtain ⟨raw, hraw, heq⟩ := Option.map_eq_some_iff.1 he.symm
  exact ⟨raw, hraw, congrArg Prod.fst heq, congrArg Prod.snd heq⟩

theorem component_raw {c : ℝ} {w : P474.FieldInput} {j : ℝ≥0 × S07.Side}
    {ch : S05.PinchDisk S05.D}
    (hc : jumpComponent (S44.branchInField w.1 c w.2) j.1 j.2 = some ch) :
    ∃ n raw, S05.rawCut 2 (geometricMarks w.1.1.2 w.1.2)
        (S44.geo c w.1.1.2 w.1.2 w.2) n = some raw ∧
      raw.positive = ch.positive ∧
      P931.rawField c w.1.1.2 w.1.2 n w.2 = S44.cutField w.2 ch := by
  obtain ⟨n, hn, _⟩ := P229.component_mem hc
  obtain ⟨raw, hr, hchart, hpos⟩ := offspring_raw hn
  change S05.rawCut 2 (geometricMarks w.1.1.2 w.1.2)
    (S44.geo c w.1.1.2 w.1.2 w.2) n = some raw at hr
  refine ⟨n, raw, hr, hpos, ?_⟩
  simp only [P931.rawField, hr, Option.elim_some, S44.cutField, hchart]

theorem selected_raw_tuple {ι : Type} (c : ℝ) (w : P474.FieldInput)
    (pick : ι → ℝ≥0 × S07.Side) (hi : Function.Injective pick)
    (hc : ∀ i, ∃ ch,
      jumpComponent (S44.branchInField w.1 c w.2) (pick i).1 (pick i).2 = some ch ∧
        ch.positive = false) :
    ∃ k : ι → ℕ, Function.Injective k ∧ ∀ i,
      (∃ raw, S05.rawCut 2 (geometricMarks w.1.1.2 w.1.2)
        (S44.geo c w.1.1.2 w.1.2 w.2) (k i) = some raw ∧ raw.positive = false) ∧
      P931.chosenField c w (pick i) = P931.rawField c w.1.1.2 w.1.2 (k i) w.2 := by
  choose ch hch hneg using hc
  choose k hk ht hs using fun i => P229.component_mem (hch i)
  have hinj : Function.Injective k := by
    intro i j hij
    have he : ch i = ch j := Option.some.inj ((hk i).symm.trans (by rw [hij]; exact hk j))
    apply hi
    apply Prod.ext
    · exact (ht i).symm.trans ((congrArg S05.PinchDisk.time he).trans (ht j))
    · apply P230.toBool_inj
      exact (hs i).symm.trans ((congrArg S05.PinchDisk.side he).trans (hs j))
  refine ⟨k, hinj, fun i => ?_⟩
  obtain ⟨raw, hr, hchart, hp⟩ := offspring_raw (hk i)
  change S05.rawCut 2 (geometricMarks w.1.1.2 w.1.2)
    (S44.geo c w.1.1.2 w.1.2 w.2) (k i) = some raw at hr
  refine ⟨⟨raw, hr, hp.trans (hneg i)⟩, ?_⟩
  simp only [P931.chosenField, hch i, P931.rawField, hr, Option.elim_some,
    S44.cutField, hchart]

end CriticalFK.P979
