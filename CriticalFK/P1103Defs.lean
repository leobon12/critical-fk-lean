import CriticalFK.P1023Plan
import CriticalFK.P203FieldGluing
import CriticalFK.P38PlaneExhaustion

/-! Interfaces for the unsigned-law identification and signed-list gluing.
All geometric predicates are on the original sample space. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1103
open S10 P1023

def diskPart (n : ℕ) : ST3.LoopCollection → ST3.LoopCollection :=
  P38.localCollection (S43.disk ((n : ℝ) + 1))

theorem measurable_diskPart (n : ℕ) : Measurable (diskPart n) :=
  P38.measurable_localCollection (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)

theorem diskPart_part {n m : ℕ} (h : n ≤ m) (Γ : ST3.LoopCollection) :
    diskPart n (diskPart m Γ) = diskPart n Γ :=
  P38.localCollection_mono (P38.disk_mono (by exact_mod_cast Nat.add_le_add_right h 1)) Γ

def localLoops (x : LocalSamples) (n : ℕ) : ST3.LoopCollection :=
  unmarked (x n).2

theorem measurable_localLoops : Measurable localLoops :=
  measurable_pi_iff.mpr fun n =>
    P203.measurable_unmarked.comp (measurable_pi_apply n).snd

def CompatibleLoops (L : ℕ → ST3.LoopCollection) : Prop :=
  ∀ n m : ℕ, n ≤ m → diskPart n (L m) = L n

def LocalLoopLaws (ν : ProbabilityMeasure ST3.LoopCollection)
    (P : Measure LocalSamples) : Prop :=
  ∀ n, P.map (fun x => localLoops x n) = (ν : Measure _).map (diskPart n)

def ValidLocalWalls (p : Bool) (x : LocalSamples) : Prop :=
  ∀ n, ValidSystem p (x n).2 ∧
    ∀ W, Occurs (x n).2 W → W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)

def CompatibleWalls (x : LocalSamples) : Prop :=
  ∀ n m : ℕ, n ≤ m →
    P203.localWallCounting (S43.disk ((n : ℝ) + 1)) (x m).2 =
      P203.wallCounting (x n).2

theorem realized_fields (hF : S43.U6_1a) {p : Bool} {ρ : LocalLaws}
    (hρ : LocalLimits p ρ) {P : Measure LocalSamples}
    (hP : LocalRealization p ρ P) :
    ∃ f : LocalSamples → AuxiliaryField, Measurable f ∧ P.map f = auxiliaryLaw ∧
      ∀ᵐ x ∂P, ∀ n, localField (P203.fieldBall n) (f x) = (x n).1 := by
  let := hP.probability
  apply P203.glue_local_fields P (fun x n => (x n).1)
    (measurable_pi_iff.mpr fun n => (measurable_pi_apply n).fst)
    (hP.compatible.mono fun x hx n m hnm => (hx n m hnm).1)
  intro n
  have he := congrArg (fun μ : Measure (JointLocalSpace n) => μ.map Prod.fst) (hP.law n)
  rw [Measure.map_map measurable_fst (measurable_observation n),
    localLimits_field hF hρ n] at he
  exact he

#print axioms realized_fields

end CriticalFK.P1103
