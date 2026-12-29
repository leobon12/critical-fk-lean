import CriticalFK.P214Sweep
import CriticalFK.P202Measurable
import MoT.S03S2A
import MoT.S05M2A

/-! The half-layer sweep started from an arbitrary live node: the decomposition by the first layer, and joint
measurability in random windows (with the guarded clause of `TwoValuedFamilySpec`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

/-- The node `a` of the sweep which starts in `D` with the mean `m` and stops at `c ± 2`. -/
def from' (c : ℝ) (D : Window) (m : ℝ) (h : Fld D) (a : List ℕ) : HalfNode :=
  a.foldl (nextHalf c) ⟨D, m, h, true, true⟩

def Live (N : HalfNode) : Prop := N.present = true ∧ N.active = true

/-- The label of a child is not a stopping value. -/
def Ok (c l : ℝ) : Prop := l / heightGap ≠ c - 2 ∧ l / heightGap ≠ c + 2

theorem sweepNode_eq_from (U : Window) (c : ℝ) (h : Fld U) (a : List ℕ) : sweepNode U c h a = from' c U c h a := rfl

theorem from_nil (c : ℝ) (D : Window) (m : ℝ) (h : Fld D) : from' c D m h [] = ⟨D, m, h, true, true⟩ := rfl

theorem from_snoc (c : ℝ) (D : Window) (m : ℝ) (h : Fld D) (a : List ℕ) (i : ℕ) :
    from' c D m h (a ++ [i]) = nextHalf c (from' c D m h a) i := by
  simp only [from', List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A live child is the start of the rest of the sweep. -/
theorem from_cons (c : ℝ) (D : Window) (m : ℝ) (h : Fld D) (i : ℕ) (a : List ℕ)
    (hi : CellIndex D (halfLayer D m h) i) (ho : Ok c ((halfLayer D m h).label i)) :
    from' c D m h (i :: a) = from' c (cell D (halfLayer D m h) i) ((halfLayer D m h).label i / heightGap)
      (restrictField (cell D (halfLayer D m h) i) h) a := by
  have e : nextHalf c ⟨D, m, h, true, true⟩ i = ⟨cell D (halfLayer D m h) i, (halfLayer D m h).label i / heightGap,
      restrictField (cell D (halfLayer D m h) i) h, true, true⟩ := by
    have h1 : (true = true ∧ true = true ∧ CellIndex D (halfLayer D m h) i) := ⟨rfl, rfl, hi⟩
    exact congrArg₂ (HalfNode.mk _ _ _) (decide_eq_true h1) (decide_eq_true ⟨h1, ho⟩)
  show List.foldl _ (nextHalf c ⟨D, m, h, true, true⟩ i) a = _
  rw [e]; rfl

theorem foldl_present (c : ℝ) (a : List ℕ) : ∀ N : HalfNode, (a.foldl (nextHalf c) N).present = true → N.present = true := by
  induction a with
  | nil => exact fun N h => h
  | cons i a ih => exact fun N h => (nextHalf_present_parent c N i (ih _ h)).1

theorem foldl_active (c : ℝ) (a : List ℕ) (ha : a ≠ []) (N : HalfNode) (h : (a.foldl (nextHalf c) N).present = true) :
    N.active = true := by
  cases a with
  | nil => exact absurd rfl ha
  | cons i a => exact (nextHalf_present_parent c N i (foldl_present c a _ h)).2

/-- A present descendant has a present ancestor in the first layer. -/
theorem from_cons_index (c : ℝ) (D : Window) (m : ℝ) (h : Fld D) (i : ℕ) (a : List ℕ)
    (hp : (from' c D m h (i :: a)).present = true) : CellIndex D (halfLayer D m h) i := by
  have h1 : (nextHalf c ⟨D, m, h, true, true⟩ i).present = true := foldl_present c a _ hp
  have h2 : true = true ∧ true = true ∧ CellIndex D (halfLayer D m h) i := of_decide_eq_true h1
  exact h2.2.2

theorem from_cons_ok (c : ℝ) (D : Window) (m : ℝ) (h : Fld D) (i : ℕ) (a : List ℕ)
    (hp : Live (from' c D m h (i :: a))) : Ok c ((halfLayer D m h).label i) := by
  have h1 : (nextHalf c ⟨D, m, h, true, true⟩ i).active = true := by
    cases a with
    | nil => exact hp.2
    | cons j a => exact foldl_active c (j :: a) (by simp) _ hp.1
  have h2 := of_decide_eq_true h1
  exact h2.2

/-- The live windows after `n` steps. -/
def act (c : ℝ) (D : Window) (m : ℝ) (h : Fld D) (n : ℕ) : Set ℂ :=
  {z | ∃ a : List ℕ, a.length = n ∧ Live (from' c D m h a) ∧ z ∈ points (from' c D m h a).domain}

theorem activeAreaSet_eq (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) : activeAreaSet U c h n = act c U c h n := by
  ext z
  rw [mem_activeAreaSet_iff]
  constructor
  · rintro ⟨a, h1, h2, h3, h4⟩; exact ⟨a, h1, ⟨h2, h3⟩, h4⟩
  · rintro ⟨a, h1, ⟨h2, h3⟩, h4⟩; exact ⟨a, h1, h2, h3, h4⟩

theorem act_zero (c : ℝ) (D : Window) (m : ℝ) (h : Fld D) : act c D m h 0 = points D := by
  ext z
  constructor
  · rintro ⟨a, ha, -, hz⟩
    rw [List.length_eq_zero_iff.1 ha] at hz; exact hz
  · exact fun hz => ⟨[], rfl, ⟨rfl, rfl⟩, hz⟩

/-- **The first layer.** -/
theorem mem_act_succ (c : ℝ) (D : Window) (m : ℝ) (h : Fld D) (n : ℕ) (z : ℂ) :
    z ∈ act c D m h (n + 1) ↔ ∃ i, CellIndex D (halfLayer D m h) i ∧ Ok c ((halfLayer D m h).label i) ∧
      z ∈ act c (cell D (halfLayer D m h) i) ((halfLayer D m h).label i / heightGap)
        (restrictField (cell D (halfLayer D m h) i) h) n := by
  constructor
  · rintro ⟨a, ha, hl, hz⟩
    cases a with
    | nil => simp at ha
    | cons i a =>
      have h1 := from_cons_index c D m h i a hl.1
      have h2 := from_cons_ok c D m h i a hl
      rw [from_cons c D m h i a h1 h2] at hl hz
      exact ⟨i, h1, h2, a, by simpa using ha, hl, hz⟩
  · rintro ⟨i, h1, h2, a, ha, hl, hz⟩
    refine ⟨i :: a, by simp [ha], ?_, ?_⟩ <;> rw [from_cons c D m h i a h1 h2]
    exacts [hl, hz]

theorem from_domain_le (c : ℝ) (D : Window) (m : ℝ) (h : Fld D) (a : List ℕ) : (from' c D m h a).domain ≤ D := by
  induction a using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton a i ih => rw [from_snoc]; exact (P202.cell_le' _ _ _).trans ih

theorem act_subset (c : ℝ) (D : Window) (m : ℝ) (h : Fld D) (n : ℕ) : act c D m h n ⊆ points D := by
  rintro z ⟨a, -, -, hz⟩; exact from_domain_le c D m h a hz

theorem restrictField_self' (U : Window) (h : Fld U) : restrictField U h = h := by
  refine MoT.S03S2.fext fun φ => ?_
  rw [MoT.S03F1.restrict_eval le_rfl]
  congr 1
  ext z
  exact MoT.S03F1.asTest_apply le_rfl φ z

theorem from_field (c : ℝ) (D : Window) (m : ℝ) (h : Fld D) (a : List ℕ) :
    (from' c D m h a).field = restrictField (from' c D m h a).domain h := by
  induction a using List.reverseRecOn with
  | nil => exact (restrictField_self' D h).symm
  | append_singleton a i ih =>
      rw [from_snoc]
      change restrictField _ (from' c D m h a).field = restrictField _ h
      rw [ih]
      exact MoT.S03S2.rest_rest (P202.cell_le' _ _ _) (from_domain_le c D m h a) h

end CriticalFK.P214
