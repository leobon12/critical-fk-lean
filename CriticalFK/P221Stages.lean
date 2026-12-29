import CriticalFK.P221Callers
import CriticalFK.P202Measurable

/-! Exact first-two-stage readouts. These identities concern the restart
at the caller's own mean, including when its original node was terminal. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem drawnHalfLayers_one (U : Window) (c : ℝ) (h : Fld U) :
    drawnHalfLayers U c h 1 =
      frontier (points U) ∪ (halfLayer U c h).trace := by
  have he : (⋃ a : List ℕ, ⋃ (_ : a.length < 1),
      ⋃ (_ : (sweepNode U c h a).present = true ∧
        (sweepNode U c h a).active = true),
        (halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
          (sweepNode U c h a).field).trace) = (halfLayer U c h).trace := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨a, ha, _, hz⟩
      have he : a = [] := by simpa using (show a.length = 0 by omega)
      subst a
      exact hz
    · intro hz
      exact ⟨[], by simp, ⟨rfl, rfl⟩, hz⟩
  unfold drawnHalfLayers
  rw [he]
  exact (isClosed_frontier.union (halfLayer U c h).closed.isClosed).closure_eq

theorem stageTrace_zero (C : UnroutedCaller)
    (hr : frontier (points C.node.domain) ⊆
      (halfLayer C.node.domain C.node.mean C.node.field).trace) :
    stageTrace C 0 = (halfLayer C.node.domain C.node.mean C.node.field).trace := by
  change drawnHalfLayers _ _ _ 1 = _
  rw [drawnHalfLayers_one, union_eq_right.mpr hr]

/-- The first child is active in the restarted sweep whenever the first
layer has its two prescribed adjacent means. -/
theorem restarted_child_active (U : Window) (c : ℝ) (h : Fld U)
    (hl : ∀ i, CellIndex U (halfLayer U c h) i →
      (halfLayer U c h).label i = (c - 1) * heightGap ∨
      (halfLayer U c h).label i = (c + 1) * heightGap)
    {i : ℕ} (hi : CellIndex U (halfLayer U c h) i) :
    (sweepNode U c h [i]).present = true ∧
      (sweepNode U c h [i]).active = true := by
  have hm : (halfLayer U c h).label i / heightGap = c - 1 ∨
      (halfLayer U c h).label i / heightGap = c + 1 := by
    rcases hl i hi with he | he
    · exact Or.inl (by rw [he, mul_div_cancel_right₀ _ heightGap_pos.ne'])
    · exact Or.inr (by rw [he, mul_div_cancel_right₀ _ heightGap_pos.ne'])
  refine ⟨decide_eq_true ⟨rfl, rfl, hi⟩,
    decide_eq_true ⟨⟨rfl, rfl, hi⟩, ?_, ?_⟩⟩
  · change (halfLayer U c h).label i / heightGap ≠ c - 2
    rcases hm with hm | hm <;> intro he <;> linarith
  · change (halfLayer U c h).label i / heightGap ≠ c + 2
    rcases hm with hm | hm <;> intro he <;> linarith

theorem drawnHalfLayers_two (U : Window) (c : ℝ) (h : Fld U)
    (hr : frontier (points U) ⊆ (halfLayer U c h).trace)
    (hl : ∀ i, CellIndex U (halfLayer U c h) i →
      (halfLayer U c h).label i = (c - 1) * heightGap ∨
      (halfLayer U c h).label i = (c + 1) * heightGap) :
    drawnHalfLayers U c h 2 =
      closure ((halfLayer U c h).trace ∪
        ⋃ i, ⋃ (_ : CellIndex U (halfLayer U c h) i),
          (halfLayer (cell U (halfLayer U c h) i)
            ((halfLayer U c h).label i / heightGap)
            (restrictField (cell U (halfLayer U c h) i) h)).trace) := by
  unfold drawnHalfLayers
  apply congrArg closure
  apply Set.ext
  intro z
  constructor
  · rintro (hz | hz)
    · exact Or.inl (hr hz)
    · simp only [mem_iUnion] at hz
      obtain ⟨a, ha, hp, hz⟩ := hz
      match a, ha with
      | [], _ => exact Or.inl hz
      | [i], _ =>
        have hi : CellIndex U (halfLayer U c h) i :=
          (of_decide_eq_true hp.1 : _ ∧ _ ∧ _).2.2
        exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, hz⟩)
  · rintro (hz | hz)
    · exact Or.inr (mem_iUnion.mpr ⟨[], mem_iUnion.mpr
        ⟨by simp, mem_iUnion.mpr ⟨⟨rfl, rfl⟩, hz⟩⟩⟩)
    · obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp hz
      exact Or.inr (mem_iUnion.mpr ⟨[i], mem_iUnion.mpr
        ⟨by simp, mem_iUnion.mpr ⟨restarted_child_active U c h hl hi, hz⟩⟩⟩)

/-- Data retained by a restart; the old stopping flags are discarded. -/
def restartData (N : HalfNode) : HalfNode := rootNode N.domain N.mean N.field

theorem restartData_next (c d : ℝ) (N M : HalfNode)
    (he : restartData N = restartData M) (i : ℕ) :
    restartData (nextHalf c N i) = restartData (nextHalf d M i) := by
  change restartData (nextHalf c (restartData N) i) =
    restartData (nextHalf d (restartData M) i)
  rw [he]
  rfl

theorem restartData_fold (c d : ℝ) (N M : HalfNode)
    (he : restartData N = restartData M) (a : List ℕ) :
    restartData (a.foldl (nextHalf c) N) =
      restartData (a.foldl (nextHalf d) M) := by
  induction a generalizing N M with
  | nil => exact he
  | cons i a ih => exact ih _ _ (restartData_next c d N M he i)

/-- The domain, mean and field of a restarted continuation agree with the
raw original recursion at the appended address. This deliberately says
nothing about the original stopping flags, which need not agree. -/
theorem restarted_continuation_data (U : Window) (c : ℝ) (h : Fld U)
    (a b : List ℕ) :
    let N := sweepNode U c h a
    restartData (sweepNode N.domain N.mean N.field b) =
      restartData (sweepNode U c h (a ++ b)) := by
  dsimp only
  unfold sweepNode
  rw [List.foldl_append]
  apply restartData_fold
  rfl

/-- At a live return with the original mean the stopping rules agree too.
The equality therefore retains both flags, unlike the general data lemma. -/
theorem restarted_continuation (U : Window) (c : ℝ) (h : Fld U)
    (a b : List ℕ) (hp : (sweepNode U c h a).present = true)
    (ha : (sweepNode U c h a).active = true)
    (hm : (sweepNode U c h a).mean = c) :
    let N := sweepNode U c h a
    sweepNode N.domain N.mean N.field b = sweepNode U c h (a ++ b) := by
  have he : rootNode (sweepNode U c h a).domain (sweepNode U c h a).mean
      (sweepNode U c h a).field = sweepNode U c h a := by
    cases hn : sweepNode U c h a with
    | mk V m g p q =>
      simp only [hn] at hp ha
      subst p; subst q
      rfl
  change b.foldl (nextHalf (sweepNode U c h a).mean)
    (rootNode (sweepNode U c h a).domain (sweepNode U c h a).mean
      (sweepNode U c h a).field) = _
  rw [he, hm]
  exact (List.foldl_append (l := a) (l' := b)).symm

theorem stageTrace_one (C : UnroutedCaller)
    (hr : frontier (points C.node.domain) ⊆
      (halfLayer C.node.domain C.node.mean C.node.field).trace)
    (hl : ∀ i, CellIndex C.node.domain
      (halfLayer C.node.domain C.node.mean C.node.field) i →
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean - 1) * heightGap ∨
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean + 1) * heightGap) :
    stageTrace C 1 =
      let A := halfLayer C.node.domain C.node.mean C.node.field
      closure (A.trace ∪ ⋃ i, ⋃ (_ : CellIndex C.node.domain A i),
        (halfLayer (cell C.node.domain A i) (A.label i / heightGap)
          (restrictField (cell C.node.domain A i) C.node.field)).trace) :=
  drawnHalfLayers_two _ _ _ hr hl

end CriticalFK.P221
