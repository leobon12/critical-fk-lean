import CriticalFK.P502Finite
import CriticalFK.P418Flag
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! P502: deterministic lift of a walk and continuity in the three area marks. -/
noncomputable section
open MeasureTheory Set Topology
open scoped ENNReal Classical
namespace CriticalFK.P502
open I01

instance : Countable WalkCode :=
  Function.Injective.countable (f := fun w : WalkCode => (w.start, w.steps))
    (by rintro ⟨a, b⟩ ⟨c, d⟩ h; cases h; rfl)

def liftEdge {k : ℕ} (c : ST1.F (ST4.size k)) (d : DartCode) (t : ℝ) :
    ST1.FlagSphere (ST1.representative c).1.val :=
  let M := (ST1.representative c).1
  let flag : ST1.Flag (ST4.size k) := (dartOf k d, false)
  if t ≤ 1/2 then ST1.flagInclusion M.val flag (edgeTriangle (2*t))
  else ST1.flagInclusion M.val (ST1.across M.val 0 flag) (edgeTriangle (2-2*t))

def liftVertex {k : ℕ} (c : ST1.F (ST4.size k)) (d : DartCode) :
    ST1.FlagSphere (ST1.representative c).1.val :=
  ST1.vertexPoint (ST1.representative c).1.val
    ((ST1.vertexGraph (ST1.representative c).1.val).connectedComponentMk (dartOf k d))

def liftWalk {k : ℕ} (c : ST1.F (ST4.size k)) (w : WalkCode) (t : ℝ) :
    ST1.FlagSphere (ST1.representative c).1.val :=
  if w.steps.isEmpty then liftVertex c w.start
  else if t ≤ 0 then liftEdge c (w.at 0) 0
  else if 1 ≤ t then liftVertex c (w.at w.steps.length)
  else
    let u := t * w.steps.length
    let i := ⌊u⌋₊
    liftEdge c (w.at i) (u-i)

theorem walkPoint_eq {k : ℕ} (x : FiniteSample k) (w : WalkCode) (t : ℝ) :
    walkPoint x w t = ST4.uniformization (ST1.representative x.1.1).1 x.1.2
      (liftWalk x.1.1 w t) := by
  simp only [walkPoint, liftWalk]
  split_ifs <;>
    simp only [vertexLocation, S19.location, liftVertex, edgePoint, liftEdge] <;> rfl

theorem uniformization_homeomorph {n : ℕ+} (M : ST1.PlanarMap n)
    (m : ST1.MarkTriple M.val) :
    ∃ e : ST1.FlagSphere M.val ≃ₜ ST1.Sphere,
      ∀ z, ST4.uniformization M m z = e z := by
  obtain ⟨f, hf⟩ := P266.uniformization_eq M
  exact ⟨P266.normed f m, hf m⟩

theorem walkPoint_marks_continuous {k : ℕ} (c : ST1.F (ST4.size k))
    (w : WalkCode) (u : Seeds) (t : ℝ) :
    Continuous fun m : ST1.MarkTriple (ST1.representative c).1.val =>
      walkPoint (⟨⟨c, m⟩, u⟩ : FiniteSample k) w t := by
  simp_rw [walkPoint_eq]
  exact P266.point_continuous _ _

theorem valid_marks {k : ℕ} (c : ST1.F (ST4.size k)) (w : WalkCode)
    (m m' : ST1.MarkTriple (ST1.representative c).1.val) (u u' : Seeds) :
    w.Valid (⟨⟨c, m⟩, u⟩ : FiniteSample k) ↔
      w.Valid (⟨⟨c, m'⟩, u'⟩ : FiniteSample k) := Iff.rfl

theorem walkPoint_measurable {k : ℕ} (w : WalkCode) (t : ℝ) :
    Measurable fun x : FiniteSample k => walkPoint x w t := by
  have h : Measurable fun s : ST1.Sample (ST4.size k) =>
      walkPoint (s, (fun _ => 0)) w t := by
    apply P418.sigma_measurable
    intro c
    exact (walkPoint_marks_continuous c w _ t).measurable
  exact h.comp measurable_fst

theorem valid_measurableSet {k : ℕ} (w : WalkCode) :
    MeasurableSet {x : FiniteSample k | w.Valid x} := by
  let p : ST1.F (ST4.size k) → Prop := fun c =>
    w.start.1 < k+1 ∧ (∀ d ∈ w.steps, d.1 < k+1) ∧
    let M := (ST1.representative c).1.val
    let v := fun d => (ST1.vertexGraph M).connectedComponentMk (dartOf k d)
    v w.start = v (w.at 0) ∧
    ∀ i, i < w.steps.length → v (flipCode (w.at i)) = v (w.at (i+1))
  exact (P266.measurable_class.comp measurable_fst) (show MeasurableSet {c | p c} from trivial)

end CriticalFK.P502
