import CriticalFK.P766JMirror
import CriticalFK.P766JRem

/-! Copy of `P470Outline` for the path `jumpReadout` (P766).
P470: the notions of the outline (letters, words, continuation of the exploration behind a passage). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S05 S07 S11 S44
open P112 (Marks)
open P100 (state)
open P104 (cn ctest GoodD jInt)
open F04 (positiveQuadrant)
open LQGMetric (CoordJ)

/-- A time which is seen by the path up to it. -/
def StableC (σ : LengthPath → ℝ≥0∞) : Prop := ∀ (v v' : LengthPath) (s : ℝ≥0), σ v = s → Agree s v v' → σ v' = s
/-- A time which is seen by the path up to any later time. -/
def StableO (T : LengthPath → ℝ≥0∞) : Prop := ∀ (v v' : LengthPath) (t r : ℝ≥0), T v = t → t < r → Agree r v v' → T v' = t

theorem StableC.open {σ : LengthPath → ℝ≥0∞} (h : StableC σ) : StableO σ := fun v v' t _ h1 h2 h3 => h v v' t h1 (h3.mono h2.le)

/-- The quantum time of the first passage of the side `a` below the fraction `r`, as a real number. -/
def eT (a : Bool) (r : ℝ) (w : MarkedD × Fld dWin) : ℝ≥0 := (hit a r (Ln w)).toNNReal
/-- The lengths at the passage. -/
def vE (a : Bool) (r : ℝ) (w : MarkedD × Fld dWin) : Split := (Ln w).val (eT a r w)
/-- The path up to the passage, then constant. -/
def fr (a : Bool) (r : ℝ) (v : LengthPath) : LengthPath := glueL v (hit a r v).toNNReal (constantLengths (v.val (hit a r v).toNNReal))
/-- The raw time of the passage. -/
def sT (a : Bool) (r : ℝ) (w : MarkedD × Fld dWin) : ℝ≥0 := completeAt 2 w.1 (gE w) (eT a r w)
/-- The remaining disk at the passage, and the field in it. -/
def cS (a : Bool) (r : ℝ) (w : MarkedD × Fld dWin) : MarkedD := state 2 w.1 (gE w) (sT a r w)
def cK (a : Bool) (r : ℝ) (w : MarkedD × Fld dWin) : Fld dWin :=
  pullAdd dWin (componentChart (targetComponent w.1 (gE w) (sT a r w))) (fun _ => 0) w.2

/-- Almost surely the passage happens before the end. -/
def Finite1 (z : Split) (a : Bool) (r : ℝ) : Prop := ∀ᵐ w ∂sL z, ∃ e : ℝ≥0, hit a r (Ln w) = e ∧ (e : ℝ≥0∞) < (ex w).lifetime ∧ (Ln w).val e ∈ positiveQuadrant

/-- What the readouts of an exploration are after the time `e`: lengths, disks of the jumps, canonical fields of the remaining disks,
and (new) the raw splits of the remaining disks. -/
abbrev Rd := LengthPath × ((ℝ≥0 × Bool) → {G : S05.D → ℝ≥0∞ // RootInvariant 2 G} → ℝ≥0∞) × (ℝ≥0 → ((CoordJ → ℝ) →ᵇ ℝ≥0) → ℝ≥0∞) × (ℝ≥0 → Split)
def rd (E : S05.E) (e : ℝ≥0) : Rd :=
  (shiftL E.lengths e, fun q G => if 0 < q.1 then jumpPayload E (e + q.1, q.2) G.1 else 0, fun t Φ => postValue E (e + t) (ctest 2 Φ), fun t => remSplit E (e + t))
/-- The same for an exploration from its start, with the lengths computed from the jumps (`P470Lens`) for a prescribed start `z₀`. -/
def rd0 (z₀ : Split) (d : MarkedD) (g : Geometry) : Rd :=
  (rawLen z₀ d g, fun q G => if 0 < q.1 then jumpPayload (pinchRun 2 d g) q G.1 else 0, fun t Φ => postValue (pinchRun 2 d g) t (ctest 2 Φ), fun t => remSplit (pinchRun 2 d g) t)

/-- The marks of `d` cut its boundary into arcs with the lengths `z`. -/
def HasSplit (d : MarkedD) (z : Split) : Prop :=
  (S04.arcMeasure (d.1.1.2.2 : Measure ℂ) d.1.2 d.2 univ).toReal = z.1 ∧ ((d.1.1.2.2 : Measure ℂ) univ).toReal = total z

/-- **Behind the passage the exploration is the exploration of the remaining disk.** -/
def Contin (z : Split) (a : Bool) (r : ℝ) : Prop := ∀ᵐ w ∂sL z,
  DOK (cS a r w) ∧ HasSplit (cS a r w) (vE a r w) ∧ RawOK (cF (cS a r w, cK a r w)) (cS a r w) (gE (cS a r w, cK a r w)) ∧
    rd (ex w) (eT a r w) = rd0 (vE a r w) (cS a r w) (gE (cS a r w, cK a r w))

/-- **The field in the remaining disk is fresh**, under every weight which sees the path and the disks up to the passage. -/
def Fresh (z : Split) (a : Bool) (r : ℝ) : Prop :=
  AEMeasurable (fun w => ((fr a r (Ln w), cS a r w), cK a r w)) (sL z) ∧
  ∀ (n : ℕ) (τ : Tst n), τ.Closed (hit a r) → τ.Ok (hit a r) →
    ((sL z).withDensity fun w => τ.W (ex w)).map (fun w => ((fr a r (Ln w), cS a r w), cK a r w)) =
      (((sL z).withDensity fun w => τ.W (ex w)).map fun w => (fr a r (Ln w), cS a r w)).prod (levelLaw 0)

/-- **The readouts do not change under automorphisms**: `d` and the model disk with the same canonical field and the same split. -/
def Mobius : Prop := ∀ (d : MarkedD) (z : Split), z ∈ positiveQuadrant → DOK d → HasSplit d z →
  ∃ A : S04.DiskAut, ∀ᵐ k ∂levelLaw 0, RawOK (cF (d, k)) d (gE (d, k)) → ∀ z₀ : Split,
    rd0 z₀ d (gE (d, k)) = rd0 z₀ (P104.model 2 (cn 2 d, z)) (gE (P104.model 2 (cn 2 d, z), pullAdd dWin (S04.autMap A) (fun _ => 0) k))

/-- **The Markov property at the passage.** -/
def Markov (z : Split) (a : Bool) (r : ℝ) : Prop :=
  ∀ (n : ℕ) (τ : Tst n), τ.Closed (hit a r) → τ.Ok (hit a r) → ∀ Υ : LengthPath → Rd → ℝ≥0∞,
    AEMeasurable (fun w => Υ (fr a r (Ln w)) (rd (ex w) (eT a r w))) (sL z) →
    (∀ᵐ w ∂sL z, AEMeasurable (fun w' => Υ (fr a r (Ln w)) (rd (ex w') 0)) (sL (vE a r w))) →
    ∫⁻ w, τ.W (ex w) * Υ (fr a r (Ln w)) (rd (ex w) (eT a r w)) ∂sL z =
      ∫⁻ w, τ.W (ex w) * ∫⁻ w', Υ (fr a r (Ln w)) (rd (ex w') 0) ∂sL (vE a r w) ∂sL z

end CriticalFK.P766.J
