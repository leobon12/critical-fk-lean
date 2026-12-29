import CriticalFK.S07DefsCauchy
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.ContinuousMap.Compact

/-! The occurrence construction of Definition 5.2. This is an abstract
ordered contour; no physical contact or closedness is built into its type.
S09's subsequent contour comparison objects should use this relation. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

/-- Durations are attached to the common enumeration, not chosen afresh per side. -/
def jumpDuration (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

def durationBefore (v : CornerPath) (a : Side) (t : ℝ≥0) (n : ℕ) : ℝ :=
  if ∃ j, jumpEnumeration v n = some j ∧ j.2 = a ∧ j.1 < t
  then jumpDuration n else 0

def durationAt (v : CornerPath) (a : Side) (t : ℝ≥0) (n : ℕ) : ℝ :=
  if jumpEnumeration v n = some (t, a) then jumpDuration n else 0

def contourBefore (v : CornerPath) (a : Side) (t : ℝ≥0) : ℝ :=
  1 + t + ∑' n, durationBefore v a t n

def contourAfter (v : CornerPath) (a : Side) (t : ℝ≥0) : ℝ :=
  contourBefore v a t + ∑' n, durationAt v a t n

def contourEnd (v : CornerPath) (a : Side) : ℝ :=
  1 + v.1.toReal + ∑' n,
    if ∃ j, jumpEnumeration v n = some j ∧ j.2 = a then jumpDuration n else 0

/-- Generalized inverse, with infinity and hence value zero on an empty set. -/
def contourTime (v : CornerPath) (a : Side) (u : ℝ) : ℝ≥0 :=
  (⨅ t : {t : ℝ≥0 // u ≤ contourAfter v a t}, (t.val : ℝ≥0∞)).toNNReal

/-- Linear interpolation across the complete vertical interval, in either direction. -/
def jumpInterpolation (v : CornerPath) (a : Side) (t : ℝ≥0) (u : ℝ) : ℝ :=
  sideLeft v a t + (u - contourBefore v a t) /
    (contourAfter v a t - contourBefore v a t) * sideJump v a t

/-- Total completed height. Continuity/positivity are claims in D5.2. -/
def contourHeight (v : CornerPath) (a : Side) (u : ℝ) : ℝ :=
  if u ≤ 1 then u * sidePath v a 0
  else if contourEnd v a ≤ u then 0
  else let t := contourTime v a u
    if contourBefore v a t ≤ u ∧ u ≤ contourAfter v a t ∧
        contourBefore v a t < contourAfter v a t
    then jumpInterpolation v a t u else sidePath v a t

abbrev Occurrence (v : CornerPath) :=
  {u : Side × ℝ // 0 ≤ u.2 ∧ u.2 ≤ contourEnd v u.1}

def occurrenceHeight {v : CornerPath} (u : Occurrence v) : ℝ :=
  contourHeight v u.val.1 u.val.2

/-- Equivalent to equality to the interval minimum, without a junk real infimum. -/
def DirectLink (v : CornerPath) (u w : Occurrence v) : Prop :=
  u.val.1 = w.val.1 ∧ occurrenceHeight u = occurrenceHeight w ∧
  ∀ r ∈ Icc (min u.val.2 w.val.2) (max u.val.2 w.val.2),
    occurrenceHeight u ≤ contourHeight v u.val.1 r

def IsTipCopy (v : CornerPath) (t : ℝ≥0) (u : Occurrence v) : Prop :=
  (t : ℝ≥0∞) < v.1 ∧
    (u.val.2 = contourBefore v u.val.1 t ∨ u.val.2 = contourAfter v u.val.1 t)

def IsTargetCopy (v : CornerPath) (u : Occurrence v) : Prop :=
  u.val.2 = 0 ∨ u.val.2 = contourEnd v u.val.1

def ContactGenerator (v : CornerPath) (u w : Occurrence v) : Prop :=
  DirectLink v u w ∨ (∃ t, IsTipCopy v t u ∧ IsTipCopy v t w) ∨
    (IsTargetCopy v u ∧ IsTargetCopy v w)

/-- Finite equivalence chains, not the topological closure of those chains. -/
def Contact (v : CornerPath) : Occurrence v → Occurrence v → Prop :=
  Relation.EqvGen (ContactGenerator v)

def contactSetoid (v : CornerPath) : Setoid (Occurrence v) :=
  Relation.EqvGen.setoid (ContactGenerator v)

/-- Only the contour skeleton is quotiented here. L5.5b separately fills the
prime-side convex hulls and proves that the auxiliary sphere quotient is S². -/
def ContourQuotient (v : CornerPath) := Quotient (contactSetoid v)

def contourProjection (v : CornerPath) : Occurrence v → ContourQuotient v :=
  Quotient.mk _

/-- An actual real-time linkage ignores different copies at one jump time. -/
def RecordLink (v : CornerPath) (a : Side) (s t : ℝ≥0) : Prop :=
  ∃ u w : Occurrence v, u.val.1 = a ∧ w.val.1 = a ∧
    IsTipCopy v s u ∧ IsTipCopy v t w ∧ DirectLink v u w

/-- At a real time, a nontrivial side class can also meet an aperture/original
label. This does not require a linkage to another real time. -/
def NontrivialIncident (v : CornerPath) (a : Side) (t : ℝ≥0) : Prop :=
  ∃ u w : Occurrence v, u.val.1 = a ∧ IsTipCopy v t u ∧
    DirectLink v u w ∧ ¬ IsTipCopy v t w ∧ ¬ IsTargetCopy v w

def Polarity (v : CornerPath) : Prop :=
  (∀ a s t, RecordLink v a s t → s = t) ∧
  (∀ t, ¬ (NontrivialIncident v .left t ∧ NontrivialIncident v .right t)) ∧
  (∀ t (u w u' w' : Occurrence v),
    IsTipCopy v t u → IsTipCopy v t u' → DirectLink v u w → DirectLink v u' w' →
    ¬ IsTipCopy v t w → ¬ IsTargetCopy v w →
    ¬ IsTipCopy v t w' → ¬ IsTargetCopy v w' → DirectLink v u u')

example : jumpDuration 0 = 1 / 2 := by norm_num [jumpDuration]
example (v : CornerPath) (u : Occurrence v) : Contact v u u :=
  Relation.EqvGen.refl u
example (v : CornerPath) (u w : Occurrence v) (h : DirectLink v u w) :
    contourProjection v u = contourProjection v w :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl h))

end CriticalFK.S07
