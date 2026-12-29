import CriticalFK.S07DefsContours

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.S07

/-- Alternative traversal durations, used only to assert independence of
parametrization. The original boundary arc still has duration one. -/
structure ContourPresentation where
  duration : ℕ → ℝ
  height : Side → ℝ → ℝ

def presentationBefore (v : CornerPath) (e : ContourPresentation) (a : Side) (t : ℝ≥0) : ℝ :=
  1 + t + ∑' n, if ∃ j, jumpEnumeration v n = some j ∧ j.2 = a ∧ j.1 < t
    then e.duration n else 0

def presentationAfter (v : CornerPath) (e : ContourPresentation) (a : Side) (t : ℝ≥0) : ℝ :=
  presentationBefore v e a t + ∑' n,
    if jumpEnumeration v n = some (t,a) then e.duration n else 0

def presentationEnd (v : CornerPath) (e : ContourPresentation) (a : Side) : ℝ :=
  1 + v.1.toReal + ∑' n,
    if ∃ j, jumpEnumeration v n = some j ∧ j.2 = a then e.duration n else 0

/-- A presentation obeys the completed-graph equations. Its existence and
continuity are not assumed of the canonical construction. -/
def Presents (v : CornerPath) (e : ContourPresentation) : Prop :=
  (∀ n, 0 < e.duration n) ∧ Summable e.duration ∧ ∀ a,
    ContinuousOn (e.height a) (Icc 0 (presentationEnd v e a)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, e.height a u = u * sidePath v a 0) ∧
    e.height a (presentationEnd v e a) = 0 ∧
    (∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < v.1 →
      e.height a (presentationBefore v e a t) = sideLeft v a t ∧
      e.height a (presentationAfter v e a t) = sidePath v a t) ∧
    ∀ t : ℝ≥0, IsJump v (t,a) → ∀ r ∈ Icc (0 : ℝ) 1,
      e.height a ((1-r) * presentationBefore v e a t + r * presentationAfter v e a t) =
        (1-r) * sideLeft v a t + r * sidePath v a t

def DurationIndependence : Prop := ∀ v, CornerRegular v →
  ∀ e f, Presents v e → Presents v f → ∀ a,
    ∃ h : Icc (0 : ℝ) (presentationEnd v e a) ≃o Icc (0 : ℝ) (presentationEnd v f a),
      (∀ u : Icc (0 : ℝ) (presentationEnd v e a), e.height a u = f.height a (h u)) ∧
      (∀ u : Icc (0 : ℝ) (presentationEnd v e a), u.val ≤ 1 → (h u).val = u.val) ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → ∀ u,
        (u.val = presentationBefore v e a t → (h u).val = presentationBefore v f a t) ∧
        (u.val = presentationAfter v e a t → (h u).val = presentationAfter v f a t))

example (e : ContourPresentation) : e.duration = e.duration := rfl
end CriticalFK.S07
