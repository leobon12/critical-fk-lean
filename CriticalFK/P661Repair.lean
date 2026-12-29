import CriticalFK.S48StatementsFan

/-! P661: `CallerNear` with what the node limits of `I01.PrimaryLabels` need: the path up to its end, the lifetime, and
the places of the list entries on the rim of the disk. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S48

/-- `PathNear` with one more clause for the SAME change of time (behind it the side sum of the finite path stays small), and near lifetimes. -/
def PathNearLate (ε : ℝ) (k : ℕ) (b : S08.SideLengths) (w : List F14.Step) (v : S07.CornerPath) : Prop :=
  (∃ h : ℝ≥0, (h : ℝ≥0∞) < v.1 ∧ v.1.toReal - h < ε ∧ S07.perimeter v h < ε ∧
    ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t ≤ h, |(l t : ℝ) - t| < ε ∧
      dist (S08.vectorEval (S08.sequencePath k b (asSequence w)) (l t)) (v.2.val t) < ε) ∧
      ∀ (i : ℕ) c, (l h : ℝ) * F05.peelingTime k ≤ i → S08.runLengths b (w.take i) = some c → (c.perimeter : ℝ) < ε * k) ∧
  |(w.length : ℝ) / F05.peelingTime k - v.1.toReal| < ε

theorem PathNearLate.near {ε : ℝ} {k : ℕ} {b w v} (h : PathNearLate ε k b w v) : PathNear ε k b w v := by
  obtain ⟨⟨t, h1, h2, h3, l, h4, -⟩, -⟩ := h
  exact ⟨t, h1, h2, h3, l, h4⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Position (on the rim of its birth) of the entry `j` of the list which is read at `a`. -/
def entryAt (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (j : ℕ) : ℝ := Φ.marks z (Φ.rim z a).birth (j + 1)

/-- The same entry as a fraction of the rim of the disk at `a`, counted from the root of the finite disk. -/
def placeAt (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (j : ℕ) : ℝ :=
  if Φ.Fresh z a then Int.fract (entryAt Φ z a j + Φ.marks z a 0) else (Φ.rim z a).own (entryAt Φ z a j)

/-- The entry `j` sits on the rim of the finite disk exactly if its position is still eligible, and then at nearly the same place.
Entries outside of the start window (only if the fan starts with a window) are not compared. -/
def EntryNear (Φ : FanSpace T Z) (ε : ℝ) {k : ℕ} (x : I01.FiniteSample k)
    (c : I01.FanCaller (ST1.representative x.1.1)) (z : Z) (a : List ℕ) (j : ℕ) : Prop :=
  ((Φ.rim z a).birth = [] → entryAt Φ z a j ∈ Ioo (startRim Φ.start).lo (startRim Φ.start).hi) →
  ∃ t, c.targetAt x j = some t ∧
    if entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi then
      t ∈ c.disk.boundary ∧ |(c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1 - placeAt Φ z a j| < ε
    else t ∉ c.disk.boundary

/-- `S48.CallerNear` with the new `PathNearLate` and the clause `EntryNear`. -/
def CallerNear (Φ : FanSpace T Z) (ε P unit r : ℝ) {k : ℕ} (x : I01.FiniteSample k)
    (place : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere) (emb : ℂ → ST3.Sphere)
    (c : I01.FanCaller (ST1.representative x.1.1)) (z : Z) (a : List ℕ) (withPath : Prop) : Prop :=
  |(c.disk.filling.1 : ℝ) / P - r * Φ.size z a| < ε ∧
  |unit * S03.diskVolume c.disk.filling.2 - (r * Φ.size z a) ^ 2 * (T.disk (Φ.node z a)).totalArea| < ε ∧
  (∀ p ∈ c.disk.cell, ∃ w ∈ Metric.closedBall (0 : ℂ) 1, dist (place p) (emb (Φ.view z a w)) < ε) ∧
  c.fresh = decide (Φ.Fresh z a) ∧ c.positive = Φ.positive z a ∧
  (a ≠ [] → I01.callerDirection x c = Φ.rightward z a) ∧
  |I01.sourceSeed x.2 c.disk.key - Φ.marks z a 0| < ε ∧
  (∀ j : ℕ, (j : ℝ) < 1 / ε → |I01.targetSeed x.2 c.poolKey j - Φ.marks z (Φ.rim z a).birth (j + 1)| < ε) ∧
  (∀ j : ℕ, (j : ℝ) < 1 / ε → EntryNear Φ ε x c z a j) ∧
  (withPath → PathNearLate ε c.disk.filling.1 (callerSplit x c) (callerSteps x c) (Φ.path z a))

/-- `S48.PairPlacement`, same words, with the new `CallerNear`. -/
def PairPlacement : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none → ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (law : Measure Y)
      (x : ℕ → Y → I01.PalmSample) (q : Y → ℝ × (Bool → Z)) (β : Y → Bool) (e : Y → Bool → S08.SphereClosureMap)
      (H : ∀ (y : Y) (j : ℕ), ST1.FlagSphere (ST1.representative (x j y).2.1.1.1).1.val ≃ₜ ST1.Sphere),
      IsProbabilityMeasure law ∧ (∀ j, Measurable (x j) ∧ law.map (x j) = I01.pairLaw (P (s j))) ∧
      Measurable q ∧ Measurable β ∧ law.map (fun y => (β y, q y)) = fairBit.prod (pairFanLaw Φ) ∧
      ∀ᵐ y ∂law, 0 < (q y).1 ∧ Welded Φ (q y) (e y) ∧
        (∀ᶠ j in atTop, I01.physicalDirection (x j y).2.1 (x j y).2.2 = β y) ∧ ∀ ε > 0,
        (∀ᶠ j in atTop, ∀ t p p', dist (H y j (ST1.flagInclusion _ t p)) (H y j (ST1.flagInclusion _ t p')) < ε) ∧
        ∀ (side : Bool) (a : List ℕ), ∀ᶠ j in atTop, ∃ c, I01.finiteCaller (x j y) (sideAddress side a) = some c ∧
          CallerNear Φ ε (P (s j)) (I01.pairAreaUnit (P (s j))) (q y).1 (x j y).2.1 (H y j)
            (S08.closureExtension (e y side)) c ((q y).2 side) a True

end CriticalFK.P661
