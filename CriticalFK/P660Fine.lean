import CriticalFK.P660
import CriticalFK.P661Path
import CriticalFK.P661Node

/-! P660: the spatial estimates of ONE caller in one placement (`RingFine`, `SweepFine`, `EndFine`), the coupling of one disk with them
(`FineCoupled`), and what the placement of the glued sphere does with the steps of a caller (`Transfer`, `CentralTransfer`). Definitions for the
plan of the last clause of `S48.PairPlacement`. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P660
open S48 I01

/-- The state of a caller before the step `j` (`I01.requestState` for an arbitrary caller). -/
def stateOf {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (j : ℕ) : Option (PeelState (ST1.representative x.1.1)) :=
  if j = 0 then some ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf ((c.target x).getD c.active))⟩
  else ((callerTrace x c)[j - 1]?).map (·.after)

/-- The set which the steps `l ≤ i < r` take off (`I01.exploredCell` for an arbitrary caller). -/
def takenCell {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (l r : ℕ) :
    Set (ST1.FlagSphere (ST1.representative x.1.1).1.val) :=
  {q | ∃ i e, l ≤ i ∧ i < r ∧ (callerTrace x c)[i]? = some e ∧
    (q ∈ e.child.cell ∨ ∃ z, stateOf x c i = some z ∧ q ∈ exposedOperation x z e)}

theorem trace_eq {x : PalmSample} {a : S12.Address} {c} (h : finiteCaller x a = some c) : requestTrace x a = callerTrace x.2.1 c := by
  unfold requestTrace; rw [h]; rfl

theorem state_eq {x : PalmSample} {a : S12.Address} {c} (h : finiteCaller x a = some c) (j : ℕ) : requestState x a j = stateOf x.2.1 c j := by
  unfold requestState; rw [h]; rfl

theorem explored_eq {x : PalmSample} {a : S12.Address} {c} (h : finiteCaller x a = some c) (l r : ℕ) :
    exploredCell x a l r = takenCell x.2.1 c l r := by
  unfold exploredCell takenCell
  simp only [trace_eq h, state_eq h]

/-- An estimate for one caller: sample, caller, placement, perimeter of the caller (its unit of length), lifetime of the limit in this unit, modulus `s`, size `ε`. -/
abbrev FineClause := (k : ℕ) → (x : FiniteSample k) → FanCaller (ST1.representative x.1.1) →
  (ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere) → ℕ → ℝ → ℝ → ℝ → Prop

/-- Slices with at most `s K` outer bases of all exposed rings are smaller than `ε`. -/
def RingFine : FineClause := fun _ x c place K _ s ε => ∀ (l : ℕ) z e, stateOf x c l = some z → (callerTrace x c)[l]? = some e →
  ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * K → Small ε (place '' (facePanel x z e).slice lo hi)

/-- Runs of at most `s` units of time, without a step larger than `s K`, take off sets smaller than `ε`. -/
def SweepFine : FineClause := fun _ x c place K _ s ε => ∀ l r : ℕ, (r : ℝ) - l ≤ s * F05.peelingTime K →
  (∀ i e, l ≤ i → i < r → (callerTrace x c)[i]? = some e → (stepSize e.step : ℝ) ≤ s * K) → Small ε (place '' takenCell x c l r)

/-- The survivors later than `s` before the lifetime `τ` are smaller than `ε`. -/
def EndFine : FineClause := fun _ x c place K τ s ε => ∀ (l : ℕ) z, (τ - s) * F05.peelingTime K ≤ l → stateOf x c l = some z →
  Small ε (place '' z.disk.cell)

def Both (C C' : FineClause) : FineClause := fun k x c place K τ s ε => C k x c place K τ s ε ∧ C' k x c place K τ s ε

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The estimate holds at all callers at depth `< d` with small labels, for the sizes `1/(n+1)`, `n < 1/ε`, with the moduli `s z a n`. These are
functions of the sample `z` of the LIMIT fan: the limit exploration is a function of `z`, and its moduli are those of the finite one. -/
def FineAt (C : FineClause) (Φ : FanSpace T Z) (s : Z → List ℕ → ℕ → ℝ) : Extra Z := fun d ε x F z =>
  ∀ a : List ℕ, a.length < d → (∀ i ∈ a, (i : ℝ) < 1 / ε) → ∀ n : ℕ, (n : ℝ) < 1 / ε → ∃ c, capFan F.cap x.2 a = some c ∧
    C _ (seeded F.cap x.2) c F.place c.disk.filling.1 (Φ.path z a).1.toReal (s z a n) (1 / ((n : ℝ) + 1))

/-- **One disk is coupled with its fan, near as in `S48.FanFull`, and the estimate `C` holds in the SAME frame.** -/
def FineCoupled (C : FineClause) : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∃ s : Z → List ℕ → ℕ → ℝ, (∀ᵐ z ∂Φ.law, ∀ a n, 0 < s z a n) ∧ DiskCoupled Φ (FineAt C Φ s)

/-- Every point of `A` under `f` is within `κ` of a point of `B` under `g`. -/
def Within {X X' : Type} (κ : ℝ) (f : X → ST3.Sphere) (g : X' → ST3.Sphere) (A : Set X) (B : Set X') : Prop :=
  ∀ p ∈ A, ∃ p' ∈ B, dist (f p) (g p') < κ

theorem Within.small {X X' : Type} {κ δ ε : ℝ} {f : X → ST3.Sphere} {g : X' → ST3.Sphere} {A : Set X} {B : Set X'} {E : ST3.Sphere → ST3.Sphere}
    (h : Within κ f (fun p => E (g p)) A B) (hE : ∀ u v, dist u v < δ → dist (E u) (E v) < ε) (hs : Small δ (g '' B)) :
    Small (ε + 2 * κ) (f '' A) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  obtain ⟨p', h1, h2⟩ := h p hp
  obtain ⟨q', h3, h4⟩ := h q hq
  have h5 := hE _ _ (hs _ (mem_image_of_mem _ h1) _ (mem_image_of_mem _ h3))
  have := dist_triangle4 (f p) (E (g p')) (E (g q')) (f q)
  rw [dist_comm (E (g q'))] at this
  linarith

/-- The steps of two partners lie beside each other: sets taken off, survivors, slices of the exposed rings. -/
def StepsBeside (κ : ℝ) {k k' : ℕ} (x : FiniteSample k) (x' : FiniteSample k') (c : FanCaller (ST1.representative x.1.1))
    (c' : FanCaller (ST1.representative x'.1.1)) (f : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST3.Sphere)
    (g : ST1.FlagSphere (ST1.representative x'.1.1).1.val → ST3.Sphere) : Prop :=
  (∀ l r, Within κ f g (takenCell x c l r) (takenCell x' c' l r)) ∧
  ∀ l z, stateOf x c l = some z → ∃ z', stateOf x' c' l = some z' ∧ Within κ f g z.disk.cell z'.disk.cell ∧
    ∀ e, (callerTrace x c)[l]? = some e → ∃ e', (callerTrace x' c')[l]? = some e' ∧
      ∀ lo hi, Within κ f g ((facePanel x z e).slice lo hi) ((facePanel x' z' e').slice lo hi)

/-- The outer bases of the central ring lie beside the slots of the blue disk, in the cyclic order and up to two slots: near the base `n` there is a
flag of the frame at the ring link `i ≡ σ n + i₀ + d`, `|d| ≤ 2`. -/
def CentralBeside (κ : ℝ) (x : PalmSample) {D : S08.Filling} (F : Frame D) (f : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val → ST3.Sphere)
    (E : ST3.Sphere → ST3.Sphere) : Prop :=
  ∃ σ i₀ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ lo hi : ℕ, ∀ p ∈ (centralPanel x).slice lo hi, ∃ (n : ℕ) (d w : ℤ), lo ≤ n ∧ n < hi ∧ |d| ≤ 2 ∧
    ∃ (i : ℕ) (b : Bool) (t : _) (q : ST1.Triangle), (i : ℤ) = σ * n + i₀ + d + w * D.1 ∧ ringFlag F.cap i b = some t ∧
      F.place (spot F.cap t q) ∈ closedDisc ∧ dist (f p) (E (F.place (spot F.cap t q))) < κ

/-- The situation of one glued sphere: a cut pair whose sides have frames `F`, a placement `H` beside them, small flags in the frames. -/
def Glued (η : ℝ) (x : PalmSample) (w : P191.CutCode × (Bool → Seeds)) (E : Bool → ST3.Sphere ≃ₜ ST3.Sphere) (F : ∀ side, Frame (codeDisk w.1 side))
    (H : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST3.Sphere) : Prop :=
  ∃ (b : Bool) (m : S09.SourceLoop ⟨ST4.size x.1, x.2.1.1⟩) (e : S03.TutteSide (ST1.representative x.2.1.1.1) ≃ S03.RingDart w.1.2.2.1 w.1.2.2.2),
    CutDarts ⟨⟨ST4.size x.1, x.2.1.1⟩, m, b⟩ x.2.2 w.1 e ∧ Links (x, w) e ∧
    (∀ side, 0 < (codeDisk w.1 side).1 ∧ joinedDisk (codeDisk w.1 side).2 = some (F side).cap) ∧
    (∀ side t p q, (F side).place (spot (F side).cap t p) ∈ closedDisc → (F side).place (spot (F side).cap t q) ∈ closedDisc →
      dist (E side ((F side).place (spot (F side).cap t p))) (E side ((F side).place (spot (F side).cap t q))) < η) ∧
    Beside (x := ⟨⟨ST4.size x.1, x.2.1.1⟩, m, b⟩) (c := w.1) η e E F H

/-- The steps of the callers of a glued sphere lie beside those of the capped disks, with the factor `κ`. -/
def Transfer (κ : ℝ) : Prop :=
  ∀ η x w E F H, Glued η x w E F H → ∀ side a c c', capFan (F side).cap (w.2 side) a = some c' → 0 < c'.disk.filling.1 →
    finiteCaller x (sideAddress side a) = some c →
    StepsBeside (κ * η) x.2.1 (seeded (F side).cap (w.2 side)) c c' H (fun p => E side ((F side).place p))

/-- The same for the central ring. -/
def CentralTransfer (κ : ℝ) : Prop :=
  ∀ η x w E F H, Glued η x w E F H → CentralBeside (κ * η) x (F false) H (E false)

end CriticalFK.P660
