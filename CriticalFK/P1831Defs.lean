import CriticalFK.P704Plan

/-! P1831. Repair of the history of P704. The slots of the two root disks are counted from the
marked link `x.2.2` of the central loop (`embeddedCut`), and this link is uniform on the loop given map, signs and all seeds
(`P704.Gap4`). `P704.history` has only the loop without its start, so it does not decide the node at the empty address.
Here the place of the marked link is one more coordinate. A test may also read the limit label, which is readable. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1831
open I01 P704

abbrev History := P704.History × ST1.Sphere

/-- The place of the marked link in the uniformized sphere. -/
def startPoint (z : PalmSample) : ST1.Sphere :=
  let M := ST1.representative z.2.1.1.1
  ST4.uniformization M.1 z.2.1.1.2 (ST1.flagInclusion M.1.val z.2.2 (ST1.triangleCorner 0))

def history (P : ℝ) (z : PalmSample) (e : Pool) : History := (P704.history P z e,startPoint z)

section Settled
variable {Ω : Type} [MeasurableSpace Ω]

def historyAt (x : RawSurfaceData Ω) (j : ℕ) (p : Ω × Pool) : History :=
  history (x.primary.scale j) (x.primary.finite j p.1) p.2

def IsTest (G : History → ℝ) : Prop := Continuous G ∧ ∀ v, 0 ≤ G v ∧ G v ≤ 1

/-- The event A is decided by the histories of large maps and by finitely many events `c = i` of the limit label. -/
def SettledSet (x : RawSurfaceData Ω) (A : Set Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (c : Label → ℕ) (G : ℕ → History → ℝ), Measurable c ∧ (range c).Finite ∧ (∀ i, IsTest (G i)) ∧
    ∀ᶠ j in atTop, pooledLaw x {p | ε < |A.indicator (fun _ => (1 : ℝ)) p.1 -
      G (c (label .marks x p.1)) (historyAt x j p)|} ≤ ENNReal.ofReal ε

/-- Without the label: `P704.SettledSet` for the history of P1832. -/
def BareSettledSet (x : RawSurfaceData Ω) (A : Set Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ G : History → ℝ, IsTest G ∧ ∀ᶠ j in atTop,
    pooledLaw x {p | ε < |A.indicator (fun _ => (1 : ℝ)) p.1 - G (historyAt x j p)|} ≤ ENNReal.ofReal ε

theorem BareSettledSet.settled {x : RawSurfaceData Ω} {A : Set Ω} (h : BareSettledSet x A) : SettledSet x A := fun ε hε =>
  let ⟨G, hG, hj⟩ := h ε hε
  ⟨fun _ => 0, fun _ => G, measurable_const, by simp, fun _ => hG, hj⟩

def Settled (x : RawSurfaceData Ω) {E : Type} [MeasurableSpace E] (f : Ω → E) : Prop :=
  ∀ B : Set E, MeasurableSet B → NullMeasurableSet (f ⁻¹' B) x.primary.law ∧ SettledSet x (f ⁻¹' B)

/-- `P704.SamplerAt` for the new history: same words. -/
def SamplerAt (x : RawSurfaceData Ω) (l : Ω → Label) : Prop :=
  ∀ G : History → ℝ, IsTest G →
    (∀ j, AEMeasurable (fun p => G (historyAt x j p)) (pooledLaw x)) ∧
    ∃ ψ : Label → ℝ, Measurable ψ ∧ (∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ B : Set Bare, MeasurableSet B →
        |∫ p in {p : Ω × Pool | bare x j p.1 ∈ B}, (G (historyAt x j p) - ψ (l p.1)) ∂pooledLaw x| ≤ ε

end Settled

/-- `P704.Gap5` for the new history. Given the bare map the marked link is uniform on its loop; in the limit it is uniform for the
length of the loop, which the label knows (its state holds the field). -/
def Gap5' : Prop :=
  P704.Gap4 → S03.E3_1a → S03.E3_1b → S09.P5_16 → S09.P5_17 →
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksNear x →
    SamplerAt x (label .marks x)

/-- `P704.Gap6` for the new history. -/
def Gap6' : Prop :=
  S08.P5_11 → S09.P5_16 → ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksNear x →
    Settled x (cellRead x []) ∧ Settled x (cellRead x [0]) ∧ ∀ a, Settled x (past x a) → Settled x (step x a true)

/-- `P704.Gap7` for the new history. -/
def Gap7' : Prop :=
  S08.P5_11 → S09.P5_16 → ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → MarksNear x →
    ∀ a, Settled x (past x a) → Settled x (step x a false)

end CriticalFK.P1831
