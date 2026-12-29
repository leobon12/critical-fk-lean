import CriticalFK.P474Launch
import CriticalFK.P474ListChildren
import CriticalFK.P474ListRecovery

/-! Interfaces used by the seven independent remaining proof obligations. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P474
open S07

abbrev BranchSeed := S05.MarkedD × ℝ × Fld dWin

def seedReadout (p : BranchSeed) : CriticalBranch :=
  S44.branchInField p.1 p.2.1 p.2.2

def stateSeed (s : LaunchState) : BranchSeed :=
  ((s.branch.parent.disk, s.branch.parent.target), s.constant, s.auxiliary)

def UniversalBranchReader : Prop :=
  ∀ μ : Measure BranchSeed, IsFiniteMeasure μ → AEMeasurable seedReadout μ

theorem shaped_seed {s : LaunchState} (hs : Shaped s) :
    s.branch = seedReadout (stateSeed s) := by
  obtain ⟨d, hd⟩ := hs
  simpa only [stateSeed, seedReadout, hd, S44.branchInField, S44.signedSample,
    cutReadout, parentComponent] using hd

theorem state_aemeasurable {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {s : X → LaunchState} (hr : UniversalBranchReader)
    (hs : ∀ x, Shaped (s x))
    (hp : AEMeasurable (fun x => (stateSeed (s x), (s x).intoAncestor)) μ) :
    AEMeasurable s μ := by
  have hb := (hr (μ.map (fun x => stateSeed (s x))) inferInstance).comp_aemeasurable hp.fst
  have hm : Measurable (fun p : CriticalBranch × Fld dWin × ℝ × (ℂ → ℂ) =>
      (⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ : LaunchState)) :=
    measurable_comap_iff.2 measurable_id
  have H := hm.comp_aemeasurable
    (hb.prodMk (hp.fst.snd.snd.prodMk (hp.fst.snd.fst.prodMk hp.snd)))
  convert H using 1
  funext x
  cases hx : s x with
  | mk b J c F =>
    simp only [Function.comp_def, hx, stateSeed]
    apply congrArg (fun b => (⟨b, J, c, F⟩ : LaunchState))
    simpa only [hx, stateSeed] using shaped_seed (hs x)

def listBranch (c : ℝ) (w : (ℕ → ℝ) × (S05.MarkedD × Fld dWin)) (i : ℕ) :
    CriticalBranch := S44.branchInField (freshMarked w.2.1.1 (w.1 i)) c w.2.2

theorem jumpComponent_of_offspring {b : CriticalBranch} (hm : MatchedJumps b)
    {n : ℕ} {ch : S05.PinchDisk S05.D} (hn : b.exploration.offspring n = some ch)
    {a : S07.Side} (ha : ch.side = toBool a) : jumpComponent b ch.time a = some ch := by
  obtain ⟨a', ha', hj, -⟩ := hm.1 n ch hn
  have he : a' = a := P230.toBool_inj (ha'.trans ha)
  subst a'
  obtain ⟨k, _, hk⟩ := hm.2 _ hj
  have hex : ∃ n ch', b.exploration.offspring n = some ch' ∧
      ch'.time = ch.time ∧ ch'.side = toBool a := ⟨n, ch, hn, rfl, ha⟩
  rw [jumpComponent, dite_eq_left hex, hk _ (Nat.find_spec hex),
    ← hk n ⟨ch, hn, rfl, ha⟩, hn]

abbrev FieldInput := S05.MarkedD × Fld dWin

def inputPath (c : ℝ) (w : FieldInput) : CornerPath :=
  branchPath (S44.branchInField w.1 c w.2)

def forkInput (z : ℝ × ℝ) (c : ℝ) (A : Set CornerPath) : Measure FieldInput :=
  (signedInputLaw z c).restrict (inputPath c ⁻¹' A)

def forkReadout {ι : Type} {m : ℕ} (c : ℝ)
    (pick : CornerPath → ι → ℝ≥0 × S07.Side) (lab : CornerPath → ι → Fin m → ℝ)
    (w : FieldInput) : CornerPath × (ι → Fin m → CornerPath) :=
  (inputPath c w, fun i => S44.childPaths c w (pick (inputPath c w) i)
    (lab (inputPath c w) i))

/-- Only the auxiliary field is resampled; the actual cut disk is retained. -/
def freshFieldFamily {m : ℕ} (c : ℝ) (w : FieldInput) (j : ℝ≥0 × S07.Side)
    (u : Fin m → ℝ) : Measure (Fin m → CornerPath) :=
  match jumpComponent (S44.branchInField w.1 c w.2) j.1 j.2 with
  | none => Measure.dirac (fun _ => (0, S05.constantLengths 0))
  | some ch => (S44.levelLaw c).map (fun J => S44.familyPaths ch.disk c J u)

/-- Intermediate law: actual disks, conditionally independent fresh fields. -/
def freshFieldForkLaw {ι : Type} [Fintype ι] {m : ℕ}
    (z : ℝ × ℝ) (c : ℝ) (pick : CornerPath → ι → ℝ≥0 × S07.Side)
    (lab : CornerPath → ι → Fin m → ℝ) (A : Set CornerPath) :
    Measure (CornerPath × (ι → Fin m → CornerPath)) :=
  (forkInput z c A).bind fun w =>
    (Measure.pi fun i => freshFieldFamily c w (pick (inputPath c w) i)
      (lab (inputPath c w) i)).map (Prod.mk (inputPath c w))

def freshDiskForkLaw {ι : Type} [Fintype ι] {m : ℕ}
    (z : ℝ × ℝ) (c : ℝ) (pick : CornerPath → ι → ℝ≥0 × S07.Side)
    (lab : CornerPath → ι → Fin m → ℝ) (A : Set CornerPath) :
    Measure (CornerPath × (ι → Fin m → CornerPath)) :=
  ((cornerLaw z).restrict A).bind fun v =>
    (Measure.pi fun i => S44.familyLaw |sideJump v (pick v i).2 (pick v i).1|
      c (lab v i)).map (Prod.mk v)

end CriticalFK.P474
