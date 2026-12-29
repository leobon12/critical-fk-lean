import CriticalFK.I01DefsActual11Code

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal Classical
namespace CriticalFK.I01

section Shift
variable {n e k w f H : ℕ} (P : S22.IntegrationPlan n e k w f H) (ρ : ℝ)

/-- The heights `h` and `b` of the ends, for the raw word read from 0: the lower end
starts at `-ρ`, `ρ = p-1`. -/
def endHeight (x : Fin H → S08.RawMove) (t : ℤ) (a : Fin 2) : ℝ :=
  S22.wordEndpoint x t a - if a = 1 then ρ else 0

/-- `S22.IntegrationPlan.event` with this offset. Tests and moves see increments only. -/
def shiftedEvent (A a : ℝ) : Set (Fin H → S08.RawMove) :=
  {x | (∀ i, |endHeight ρ x (P.equalities.leaves.time (P.equalities.row i).source)
        (P.equalities.row i).sourceCoord -
      endHeight ρ x (P.equalities.leaves.time (P.equalities.row i).target)
        (P.equalities.row i).targetCoord| ≤ (P.equalities.row i).width) ∧
    (∀ i, P.passes A a x i) ∧
    ∀ i, P.scales.P (P.coarsest i) < |((x (P.forcedTime i)).2 : ℝ)|}

def shiftedMass (A a : ℝ) : ℝ≥0∞ :=
  S08.rawWordLaw S03.cStar S03.f S03.gTilde H (shiftedEvent P ρ A a)

theorem shiftedMass_zero (A a : ℝ) : shiftedMass P 0 A a = P.mass A a := by
  simp [shiftedMass, shiftedEvent, endHeight, S22.IntegrationPlan.mass,
    S22.IntegrationPlan.event]

end Shift

section Family
variable (F : S22.AddressFamily) (ρ : ℝ)

/-- `AddressFamily.mainMass`, `mass`, `countMass` with the offset. -/
def mainMassAt (A a : ℝ) (n : ℕ) (c : F.Code n) : ℝ≥0∞ :=
  ∑ i, shiftedMass (F.plan n c i) ρ A a
def massAt (lambda A a Cpath Cshell : ℝ) (n : ℕ) (c : F.Code n) : ℝ≥0∞ :=
  ∑ i, shiftedMass (F.plan n c i) ρ A a * S21.auxiliaryBound lambda (Real.log F.R)
    Cpath Cshell (F.auxiliary n c i).entries (F.auxiliary n c i).K
def countMassAt (lambda A a Cpath Cshell : ℝ) (n v : ℕ) : ℝ≥0∞ :=
  ∑ c ∈ (F.keep n).filter (fun c => c.total (F.depth n) = v),
    massAt F ρ lambda A a Cpath Cshell n c

theorem mainMassAt_zero (A a : ℝ) (n : ℕ) (c : F.Code n) :
    mainMassAt F 0 A a n c = F.mainMass A a n c := by
  simp [mainMassAt, shiftedMass_zero, S22.AddressFamily.mainMass]
theorem massAt_zero (lambda A a Cp Cs : ℝ) (n : ℕ) (c : F.Code n) :
    massAt F 0 lambda A a Cp Cs n c = F.mass lambda A a Cp Cs n c := by
  simp [massAt, shiftedMass_zero, S22.AddressFamily.mass]

end Family

namespace AddressFrame
variable {d : ℕ} (f : AddressFrame d)

def offset : ℝ := (f.perimeter : ℝ) - 1

/-- Total mass of all codes: over the tags, the numbers and the total counts. -/
def totalMass (lambda A a Cpath Cshell : ℝ) : ℝ≥0∞ :=
  ∑ w ∈ Finset.univ.filter f.Proper, ∑' (δ : ℕ × ℕ × ℕ) (v : ℕ),
    countMassAt (f.family w δ) f.offset lambda A a Cpath Cshell 0 v

/-- The true leaves of a witness: exact base times and exact link times. -/
def trueLeaves (w : TagTable d f.scales.J) (t : Fin d → ℤ)
    (q : Fin (f.scales.J+1) → Fin d → ℤ) : S21.Leaves (d + w.links) :=
  ⟨Fin.addCases t fun e => q (w.link e).1 (w.link e).2, w.depth⟩

/-- The retained event of p.210: at all probes but few there is one witness for all
bases, and the representatives of its links satisfy (11.7). -/
def Retained (o : S21.WitnessObservation d) (C c α : ℝ) : Prop :=
  (∀ a, o.base a ∈ f.candidates) ∧
  ∃ (w : TagTable d f.scales.J) (q : Fin (f.scales.J+1) → Fin d → ℤ), f.Proper w ∧
    (∀ i : Fin (f.scales.J+1), i.val ∈ f.probes → i.val ∉ f.failed w →
      (∀ a, S21.WitnessHolds o f.scales f.L C c α a i
        (S21.assignedNat f.stride f.omission i) (w i a) (q i a)) ∧
      S21.JointAuxiliarySeparation o f.scales f.L c i (w i)) ∧
    let F := S21.representativeLeaves (f.trueLeaves w o.base q)
      (Fin.addCases (fun _ => false) fun _ => true) o.main f.scales f.shift
    S21.gridExcess F f.scales f.shift ≤ f.gridBase * ((d + w.links : ℕ) : ℝ) +
      f.gridSlope / f.scales.R * F.V f.scales f.shift

end AddressFrame

/-- The frame of the actual experiment at one size. `T` is the integer budget of the
segment, bad times are candidates of one interval. -/
def addressFrame (c : S20.ScaleParameters) (s : S20.LargeParameters) (interval : ℕ)
    (K h φ : ℕ) (U tolerance base slope η : ℝ) : AddressFrame c.moment where
  scales := S20.shellScales c s
  perimeter := s.p
  horizon := F14.segmentBudget s.p
  candidates := mainCandidates c s interval
  spacing := S19.gridSpacing s.T c.exponents.b s.N
  aPlus := c.aPlus
  bMinus := c.bMinus
  stride := K
  phase := φ
  omission := h
  shift := U
  tolerance := tolerance
  gridBase := base
  gridSlope := slope
  failures := η * s.N / (Real.log c.shellRatio * K)

/-- The retained event on the actual enlarged sample with its bad times. -/
def retainedEvent (c : S20.ScaleParameters) (s : S20.LargeParameters)
    (f : AddressFrame c.moment) (C c' α : ℝ) : Set (HelperSample × (Fin c.moment → ℤ)) :=
  {x | f.Retained (actualWitness c s x) C c' α}

theorem addressFrame_scales (c : S20.ScaleParameters) (s : S20.LargeParameters)
    (interval K h φ : ℕ) (U ε base slope η : ℝ) :
    (addressFrame c s interval K h φ U ε base slope η).scales = S20.shellScales c s := rfl

/-- Without links there is no row, and the family still has its base times. -/
example (d J : ℕ) (w : TagTable d J) (h : w.linkSet = ∅) : w.links = 0 := by
  simp [TagTable.links, h]
/-- A frame without candidates retains nothing if there is a base. -/
example {d : ℕ} (f : AddressFrame (d+1)) (h : f.candidates = ∅)
    (o : S21.WitnessObservation (d+1)) (C c α : ℝ) : ¬ f.Retained o C c α := by
  intro hr; have := hr.1 0; simp [h] at this

end CriticalFK.I01
