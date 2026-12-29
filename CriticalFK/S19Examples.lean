import CriticalFK.S19StatementsAssembly

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S19
namespace Examples

example : meanVolume 0 = 0 := by
  have hv : ∀ d : S03.Disk 0, S03.diskVolume d = 0 := by
    intro d
    cases d with
    | inl d => rfl
    | inr d => exact False.elim (Nat.not_lt_zero _ d.2.property.1)
  simp [meanVolume, hv]

example (p : ℕ) : K p 0 = 0 := by simp [K]
example : F14.segmentBudget 1 = 1 := by simp [F14.segmentBudget, F14.timeUnit]
example : stoppedAtom 2 1 2 [.bridge .left 0] = stepAtom 2 (.bridge .left 0) := by
  simp [stoppedAtom, F14.InBand]
example (t : ℕ) : stoppedAtom 2 t 0 [] = 1 := by
  cases t <;> simp [stoppedAtom]
example : nodeAt [0] (.node 0 [] []) = none := rfl
example : codeAt [0] .point = none := by
  simp [codeAt, recursiveChildren, balancedSegment, F14.runSegment,
    F14.segmentBudget, F14.timeUnit, F14.DiskCode.perimeter, F14.InBand]
example (p : ℕ) (z : ℝ) (j : ℕ) : F14.ratioMoment p 0 z j = 0 := by
  simp [F14.ratioMoment]
example (z : ℝ) : generatorIntegrand z 0 = 0 := by simp [generatorIntegrand]
example (Q : ℕ → ℕ → ℝ≥0∞) (P : ℝ) : upperTransition Q P 0 0 = 1 := by
  simp [upperTransition, killedTransition]

def exponents : Exponents :=
  ⟨13 / 50, 7 / 25, 3 / 10, 7 / 20, 1 / 1000, 200001 / 200000, 100001 / 100000⟩
example : exponents.Admissible (2 / 5) := by
  norm_num [exponents, Exponents.Admissible]
example : (Buffers.mk 1 1 1 false).Admissible := by norm_num [Buffers.Admissible]
example (T : ℝ) : timeWidth T 0 = T := by simp [timeWidth]
example (T : ℝ) (N : ℕ) : 1 ≤ gridSpacing T 1 N := le_max_left _ _

def zeroTrunk : Trunk := ⟨ContinuousMap.const ℝ ST1.sphereZero, 0, 0⟩
example : zeroTrunk.Padded := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
example : zeroTrunk.Nonconstant := by
  intro a b ha hab hb
  change b ≤ 0 at hb
  linarith
example : ¬ ({ zeroTrunk with lifetime := 1 }).Nonconstant := by
  intro h
  obtain ⟨u, _, v, _, huv⟩ := h 0 1 (by norm_num) (by norm_num) (by norm_num)
  exact huv rfl

/-- Empty data have a compiled witness, but are not declared actual exploration. -/
def emptyRealization (p : ℕ) : DiskRealization p where
  law := 0
  code := fun _ => .point
  recursion := fun _ => .node 0 [] []
  fillings := fun _ => ⟨[], fun i => Fin.elim0 i⟩
example (p : ℕ) : (emptyRealization p).law = 0 := rfl

example : freshFillings [] univ = 1 := by
  change (Measure.pi (fun i : Fin 0 => S03.criticalDisk ([] : List ℕ)[i])) univ = 1
  simp

example (T : ℝ) (N : ℕ) (q : ℝ) : (1 - q) ^ ((0 - 1 : ℕ) / max 1 ⌈T * (N+1)⌉₊) = 1 := by
  simp

end Examples
end CriticalFK.S19
