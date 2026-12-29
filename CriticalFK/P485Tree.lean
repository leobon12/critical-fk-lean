import CriticalFK.S48StatementsStep
import CriticalFK.S07DefsRecursiveLaws
import CriticalFK.P91Circle
import CriticalFK.P140Tree
import CriticalFK.P157Domain

/-! P485: addresses in a tree space, the total charts, and the loops which are traced by positive pieces. Deterministic. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P485
open S48

/-- The rule for the lengths of paths in the pieces. -/
def ProxyStep (S : StepData) : Prop :=
  ∀ n c, S.piece n = some c →
    S07.ProxyChange S.disk.1.1 (S08.scaleDisk (c.perimeter ^ 2) (S.kids n).1.1) (S.map n)

variable {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω)

/-- The sample seen at an address; the head of the list is the piece of the root. -/
def sh : List ℕ → Ω → Ω
  | [], ω => ω
  | n :: a, ω => sh a (T.shift n ω)

/-- The total chart of a cell. -/
def fm : List ℕ → Ω → ℂ → ℂ
  | [], _ => id
  | n :: a, ω => T.map ω n ∘ fm a (T.shift n ω)

def Pr : List ℕ → Ω → Prop
  | [], _ => True
  | n :: a, ω => (T.piece ω n).isSome ∧ Pr a (T.shift n ω)

/-- All pieces on the way are negative. -/
def Ng : List ℕ → Ω → Prop
  | [], _ => True
  | n :: a, ω => (∃ c, T.piece ω n = some c ∧ c.positive = false) ∧ Ng a (T.shift n ω)

/-- Every node has a regular step. -/
def Fine (ω : Ω) : Prop := ∀ a, StepGeometry (T.step (sh T a ω))

variable {T} {ω : Ω}

lemma Fine.shift (h : Fine T ω) (n : ℕ) : Fine T (T.shift n ω) := fun a => h (n :: a)
lemma Fine.sh (h : Fine T ω) (a : List ℕ) : Fine T (sh T a ω) := by
  induction a generalizing ω with
  | nil => exact h
  | cons n a ih => exact ih (h.shift n)

lemma sh_append (a b : List ℕ) (ω : Ω) : sh T (a ++ b) ω = sh T b (sh T a ω) := by
  induction a generalizing ω with
  | nil => rfl
  | cons n a ih => exact ih _

lemma fm_append (a b : List ℕ) (ω : Ω) : fm T (a ++ b) ω = fm T a ω ∘ fm T b (sh T a ω) := by
  induction a generalizing ω with
  | nil => rfl
  | cons n a ih => change _ ∘ fm T (a ++ b) _ = _; rw [ih]; rfl

lemma Pr_append (a b : List ℕ) (ω : Ω) : Pr T (a ++ b) ω ↔ Pr T a ω ∧ Pr T b (sh T a ω) := by
  induction a generalizing ω with
  | nil => exact (iff_of_eq (true_and _)).symm
  | cons n a ih => change _ ∧ Pr T (a ++ b) _ ↔ (_ ∧ _) ∧ _; rw [ih, and_assoc]; rfl

lemma Ng_append (a b : List ℕ) (ω : Ω) : Ng T (a ++ b) ω ↔ Ng T a ω ∧ Ng T b (sh T a ω) := by
  induction a generalizing ω with
  | nil => exact (iff_of_eq (true_and _)).symm
  | cons n a ih => change _ ∧ Ng T (a ++ b) _ ↔ (_ ∧ _) ∧ _; rw [ih, and_assoc]; rfl

lemma Ng.pr {a : List ℕ} (h : Ng T a ω) : Pr T a ω := by
  induction a generalizing ω with
  | nil => trivial
  | cons n a ih => obtain ⟨⟨c, h1, -⟩, h2⟩ := h; exact ⟨by rw [h1]; rfl, ih h2⟩

/-- The cells are the images of the closed disk. -/
lemma mem_cells {d : ℕ} {K : Set ℂ} (h : K ∈ cells T d ω) :
    ∃ a : List ℕ, a.length = d ∧ Pr T a ω ∧ K = fm T a ω '' closedBall 0 1 := by
  induction d generalizing ω K with
  | zero => exact ⟨[], rfl, trivial, by rw [show K = _ from h]; exact (image_id _).symm⟩
  | succ d ih =>
    obtain ⟨n, hn, K', hK', rfl⟩ := h
    obtain ⟨a, rfl, h2, rfl⟩ := ih hK'
    exact ⟨n :: a, rfl, ⟨hn, h2⟩, (image_comp _ _ _).symm⟩

/-- A closure map is continuous on the closed disk. -/
lemma ext_cont (φ : S07.ClosureMap) : ContinuousOn (ext φ) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine φ.continuous.congr fun z => ?_
  have h : (z : ℂ) ∈ closedBall (0 : ℂ) 1 := z.2
  change φ z = S48.ext φ z
  unfold S48.ext
  rw [dite_eq_left h]

lemma closed_maps {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1)) (hm : MapsTo f (ball 0 1) (ball 0 1)) :
    MapsTo f (closedBall 0 1) (closedBall 0 1) := by
  have := hm.closure_of_continuousOn (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  rwa [closure_ball (0 : ℂ) one_ne_zero] at this

/-- One total chart. -/
structure Chart (f : ℂ → ℂ) : Prop where
  cont : ContinuousOn f (closedBall 0 1)
  closed : MapsTo f (closedBall 0 1) (closedBall 0 1)
  ball : MapsTo f (ball 0 1) (ball 0 1)
  diff : DifferentiableOn ℂ f (Metric.ball 0 1)
  inj : InjOn f (Metric.ball 0 1)

lemma Chart.comp {f g : ℂ → ℂ} (hf : Chart f) (hg : Chart g) : Chart (f ∘ g) :=
  ⟨hf.cont.comp hg.cont hg.closed, hf.closed.comp hg.closed, hf.ball.comp hg.ball,
    hf.diff.comp hg.diff hg.ball, hf.inj.comp hg.inj hg.ball⟩

lemma piece_geometry (h : StepGeometry (T.step ω)) {n : ℕ} {c : S05.PinchDisk S05.D} (hc : T.piece ω n = some c) :
    PieceGeometry (T.step ω) n c := h.2.2.2.2.2.2.2.2.2.1 n c hc

lemma step_loops (h : StepGeometry (T.step ω)) : LoopsSplit (T.step ω) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

lemma step_large (h : StepGeometry (T.step ω)) : ∀ ε > 0, {n | (T.piece ω n).isSome ∧
    ε ≤ Metric.diam (T.map ω n '' closedBall 0 1)}.Finite := h.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma step_matched (h : StepGeometry (T.step ω)) : S07.MatchedJumps (T.branch ω) := h.2.2.2.2.2.2.1

lemma map_chart (h : StepGeometry (T.step ω)) {n : ℕ} (hn : (T.piece ω n).isSome) : Chart (T.map ω n) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨-, h1, h2, -⟩ := piece_geometry h hc
  have hC := ext_cont ((T.step ω).shut n)
  exact ⟨hC, closed_maps hC h1, h1, h2.1, h2.2.1⟩

lemma fm_chart (h : Fine T ω) {a : List ℕ} (ha : Pr T a ω) : Chart (fm T a ω) := by
  induction a generalizing ω with
  | nil => exact ⟨continuousOn_id, mapsTo_id _, mapsTo_id _, differentiableOn_id, injOn_id _⟩
  | cons n a ih => exact (map_chart (h []) ha.1).comp (ih (h.shift n) ha.2)

/-! ### Labels and traces -/

/-- Every point of the circle is a boundary label. -/
lemma label_surj {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : S04.CircleLength ν s) {x : ℂ} (hx : x ∈ S04.boundaryCircle) :
    ∀ z ∈ sphere (0 : ℂ) 1, ∃ t ∈ Icc (0 : ℝ) 1, S04.boundaryLabel ν x t = z := by
  intro z hz
  have hz' : z ∈ S04.boundaryCircle := mem_sphere_zero_iff_norm.1 hz
  exact ⟨_, P91.cdf_mem hs H ⟨(P91.turn_mem x z).1, (P91.turn_mem x z).2.le⟩, P91.label_cdf_turn hs H hx hz'⟩

lemma label_surj' {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : S04.CircleLength ν s) {x : ℂ} (hx : x ∈ S04.boundaryCircle)
    (b : Bool) : ∀ z ∈ sphere (0 : ℂ) 1, ∃ t ∈ Icc (0 : ℝ) 1, S04.boundaryLabel ν x (if b then t else -t) = z := by
  intro z hz
  obtain ⟨t, ht, e⟩ := label_surj hs H hx z hz
  cases b
  · refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have := P91.label_add_one ν x (-(1 - t))
    rw [show -(1 - t) + 1 = t by ring, e] at this
    simpa using this.symm
  · exact ⟨t, ht, e⟩

end CriticalFK.P485
