import CriticalFK.P560Plan
import CriticalFK.P1697Trees
import CriticalFK.P1376
import CriticalFK.P1295Defs

/-! P1691: the part of a tree which the clauses of `P560.Extra` read (presence, source, area, perimeter, places of the labels), one side
of the tree at a time, and the Borel set of good trees. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1691
open I01 S48

/-- Presence, source, area, perimeter, places of the labels. -/
abbrev Slim := Bool × ℝ × ℝ≥0∞ × ℝ × (ℕ → ℝ)
/-- One side of a tree. -/
abbrev SideTree := List ℕ → Slim

def place (o : Unit ⊕ ℝ) : ℝ := o.elim (fun _ => 1) id

def slimNode (v : S12.PrimaryNode) : Slim :=
  (true, v.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2.1 0 0 + v.2.2.2.2.2.2.1 0 1, fun j => place (v.2.2.2.2.2.2.2.1 j))

def noNode : Slim := (false, 0, 0, 0, fun _ => 1)

def slim (v : Unit ⊕ S12.PrimaryNode) : Slim := v.elim (fun _ => noNode) slimNode

theorem place_continuous : Continuous place := continuous_const.sumElim continuous_id

theorem slimNode_continuous : Continuous slimNode := by
  have h1 : Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1 0 0 + v.2.2.2.2.2.2.1 0 1 := by
    have h0 : Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1 0 := P1295.continuous_eval_zero.comp (by fun_prop)
    fun_prop
  have h2 : Continuous fun v : S12.PrimaryNode => fun j => place (v.2.2.2.2.2.2.2.1 j) :=
    continuous_pi fun j => place_continuous.comp ((continuous_apply j).comp (by fun_prop))
  unfold slimNode
  exact continuous_const.prodMk ((by fun_prop : Continuous fun v : S12.PrimaryNode => v.2.2.2.1).prodMk
    ((by fun_prop : Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.1).prodMk (h1.prodMk h2)))

theorem slim_continuous : Continuous slim := continuous_const.sumElim slimNode_continuous

/-- The side `s` of a tree. -/
def side (t : S12.PrimaryInput) (s : Bool) : SideTree := fun a => slim (t (sideAddress s a))

theorem side_continuous (s : Bool) : Continuous fun t : S12.PrimaryInput => side t s :=
  continuous_pi fun _ => slim_continuous.comp (continuous_apply _)

theorem side_measurable (s : Bool) : Measurable fun t : S12.PrimaryInput => side t s := by
  have := P1311.borel_input.1
  exact (side_continuous s).measurable

/-- The child goes on with the list of its parent. -/
def Goes (τ : SideTree) (a : List ℕ) : Prop := (τ a).1 = true ∧ (τ a).2.1 = 0
def lab (τ : SideTree) (a : List ℕ) (j : ℕ) : ℝ := (τ a).2.2.2.2 j
def Here (τ : SideTree) (a : List ℕ) (j : ℕ) : Prop := lab τ a j < 1
def per (τ : SideTree) (a : List ℕ) : ℝ := (τ a).2.2.2.1
def ar (τ : SideTree) (a : List ℕ) : ℝ≥0∞ := (τ a).2.2.1

/-- `P560.LabelFine` for one side. -/
structure SideLabels (τ : SideTree) : Prop where
  pos : ∀ a j, Here τ a j → 0 < lab τ a j
  inj : ∀ a i j, Here τ a i → lab τ a i = lab τ a j → i = j
  up : ∀ a k j, Goes τ (a ++ [k]) → Here τ (a ++ [k]) j → Here τ a j
  target : ∀ a, ∃ i, Here τ a i ∧ (∀ j < i, ¬ Here τ a j) ∧ (∀ k, Goes τ (a ++ [k]) → ¬ Here τ (a ++ [k]) i) ∧
    ∀ j, j ≠ i → Here τ a j → ∃! k, Goes τ (a ++ [k]) ∧ Here τ (a ++ [k]) j

structure SideFine (τ : SideTree) : Prop where
  sum : ∀ a, ∑' k, ar τ (a ++ [k]) = ar τ a
  apart : ∀ a b, a ≠ b → per τ a ≠ per τ b
  labels : SideLabels τ

/-- Both sides are fine and have different perimeters, except for the roots. -/
def Both (σ : Bool → SideTree) : Prop :=
  (∀ s, SideFine (σ s)) ∧ ∀ a b, ¬ (a = [] ∧ b = []) → per (σ false) a ≠ per (σ true) b

theorem childAddress_side (s : Bool) (a : List ℕ) (k : ℕ) : childAddress (sideAddress s a) k = sideAddress s (a ++ [k]) := by
  rw [P1163.childAddress_eq]
  cases s <;> cases a <;> rfl

theorem goes_iff (t : S12.PrimaryInput) (s : Bool) (a : List ℕ) : P560.Inherits t (sideAddress s a) ↔ Goes (side t s) a := by
  unfold P560.Inherits Goes side slim P560.sourceOf
  cases t (sideAddress s a) <;> simp [noNode, slimNode]

theorem lab_eq (t : S12.PrimaryInput) (s : Bool) (a : List ℕ) (j : ℕ) : P560.labelAt t (sideAddress s a) j = lab (side t s) a j := by
  unfold P560.labelAt lab side slim
  cases t (sideAddress s a) <;> rfl

theorem per_eq (t : S12.PrimaryInput) (s : Bool) (a : List ℕ) : P594.perimOf (t (sideAddress s a)) = per (side t s) a := by
  unfold P594.perimOf per side slim
  cases t (sideAddress s a) <;> rfl

theorem ar_eq (t : S12.PrimaryInput) (s : Bool) (a : List ℕ) : P594.nodeArea (t (sideAddress s a)) = ar (side t s) a := by
  unfold P594.nodeArea ar side slim
  cases t (sideAddress s a) <;> rfl

theorem exists_side (A : S12.Address) : ∃ s a, sideAddress s a = A := ⟨_, _, P661.sideAddress_sideOf A⟩

theorem extra_of {t : S12.PrimaryInput} (h : Both (side t)) :
    (∀ a, (∑' k, P594.nodeArea (t (childAddress a k))) = P594.nodeArea (t a)) ∧
      (∀ a b, a ≠ b → P594.perimOf (t a) = P594.perimOf (t b) → (a = [] ∧ b = [0]) ∨ (a = [0] ∧ b = [])) ∧ P1697.FourClauses t := by
  refine ⟨fun A => ?_, fun A B hne he => ?_, ?_⟩
  · obtain ⟨s, a, rfl⟩ := exists_side A
    simp only [childAddress_side, ar_eq]
    exact (h.1 s).sum a
  · obtain ⟨s, a, rfl⟩ := exists_side A
    obtain ⟨s', b, rfl⟩ := exists_side B
    rw [per_eq, per_eq] at he
    by_cases hs : s = s'
    · subst hs
      exact absurd he ((h.1 s).apart a b fun e => hne (by rw [e]))
    · cases s <;> cases s'
      · exact absurd rfl hs
      · by_cases h0 : a = [] ∧ b = []
        · rw [h0.1, h0.2]; exact .inl ⟨rfl, rfl⟩
        · exact absurd he (h.2 a b h0)
      · by_cases h0 : b = [] ∧ a = []
        · rw [h0.1, h0.2]; exact .inr ⟨rfl, rfl⟩
        · exact absurd he.symm (h.2 b a h0)
      · exact absurd rfl hs
  · constructor
    · intro A j
      obtain ⟨s, a, rfl⟩ := exists_side A
      unfold P560.Present; rw [lab_eq]; exact (h.1 s).labels.pos a j
    · intro A i j
      obtain ⟨s, a, rfl⟩ := exists_side A
      unfold P560.Present; rw [lab_eq, lab_eq]; exact (h.1 s).labels.inj a i j
    · intro A k j
      obtain ⟨s, a, rfl⟩ := exists_side A
      unfold P560.Present; rw [childAddress_side, lab_eq, lab_eq, goes_iff]; exact (h.1 s).labels.up a k j
    · intro A
      obtain ⟨s, a, rfl⟩ := exists_side A
      unfold P560.Present; simp only [childAddress_side, lab_eq, goes_iff]; exact (h.1 s).labels.target a

/-! Measurability. -/

theorem m_goes (a : List ℕ) : Measurable fun τ : SideTree => Goes τ a := by
  have h : Measurable fun τ : SideTree => τ a := measurable_pi_apply a
  exact (measurableSet_eq_fun h.fst measurable_const).inter (measurableSet_eq_fun h.snd.fst measurable_const) |>.mem

theorem m_lab (a : List ℕ) (j : ℕ) : Measurable fun τ : SideTree => lab τ a j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply a : Measurable fun τ : SideTree => τ a).snd.snd.snd.snd)

theorem m_here (a : List ℕ) (j : ℕ) : Measurable fun τ : SideTree => Here τ a j :=
  (measurableSet_lt (m_lab a j) measurable_const).mem

theorem m_per (a : List ℕ) : Measurable fun τ : SideTree => per τ a :=
  (measurable_pi_apply a : Measurable fun τ : SideTree => τ a).snd.snd.snd.fst

theorem m_ar (a : List ℕ) : Measurable fun τ : SideTree => ar τ a :=
  (measurable_pi_apply a : Measurable fun τ : SideTree => τ a).snd.snd.fst

theorem sideLabels_iff (τ : SideTree) : SideLabels τ ↔ (∀ a j, Here τ a j → 0 < lab τ a j) ∧
    (∀ a i j, Here τ a i → lab τ a i = lab τ a j → i = j) ∧
    (∀ a k j, Goes τ (a ++ [k]) → Here τ (a ++ [k]) j → Here τ a j) ∧
    ∀ a, ∃ i, Here τ a i ∧ (∀ j, j < i → ¬ Here τ a j) ∧ (∀ k, Goes τ (a ++ [k]) → ¬ Here τ (a ++ [k]) i) ∧
      ∀ j, j ≠ i → Here τ a j → ∃ k, (Goes τ (a ++ [k]) ∧ Here τ (a ++ [k]) j) ∧
        ∀ k', Goes τ (a ++ [k']) ∧ Here τ (a ++ [k']) j → k' = k :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

theorem measurableSet_sideLabels : MeasurableSet {τ | SideLabels τ} := by
  have h1 := m_goes
  have h2 := m_here
  have h3 := m_lab
  simp only [sideLabels_iff]
  have h4 : ∀ a j, Measurable fun τ : SideTree => 0 < lab τ a j := fun a j => (measurableSet_lt measurable_const (h3 a j)).mem
  have h5 : ∀ a i j, Measurable fun τ : SideTree => lab τ a i = lab τ a j := fun a i j => (measurableSet_eq_fun (h3 a i) (h3 a j)).mem
  refine measurableSet_setOfPred.2 ?_
  refine Measurable.and (Measurable.forall fun a => .forall fun j => (h2 a j).imp (h4 a j)) (.and ?_ (.and ?_ ?_))
  · exact .forall fun a => .forall fun i => .forall fun j => (h2 a i).imp ((h5 a i j).imp measurable_const)
  · exact .forall fun a => .forall fun k => .forall fun j => (h1 _).imp ((h2 _ _).imp (h2 _ _))
  · refine .forall fun a => .exists fun i => (h2 a i).and (.and ?_ (.and ?_ ?_))
    · exact .forall fun j => measurable_const.imp (h2 a j).not
    · exact .forall fun k => (h1 _).imp (h2 _ _).not
    · exact .forall fun j => measurable_const.imp ((h2 a j).imp (.exists fun k => ((h1 _).and (h2 _ _)).and
        (.forall fun k' => ((h1 _).and (h2 _ _)).imp measurable_const)))

theorem measurableSet_sideFine : MeasurableSet {τ | SideFine τ} := by
  have e : {τ | SideFine τ} = {τ | ∀ a, ∑' k, ar τ (a ++ [k]) = ar τ a} ∩ ({τ | ∀ a b, a ≠ b → per τ a ≠ per τ b} ∩ {τ | SideLabels τ}) := by
    ext τ; exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  refine .inter ?_ (.inter ?_ measurableSet_sideLabels)
  · refine measurableSet_setOfPred.2 (.forall fun a => (measurableSet_eq_fun (.tsum fun k => m_ar _) (m_ar a)).mem)
  · exact measurableSet_setOfPred.2 (.forall fun a => .forall fun b => measurable_const.imp (measurableSet_eq_fun (m_per a) (m_per b)).mem.not)

theorem measurableSet_both : MeasurableSet {σ | Both σ} := by
  have h : ∀ s, Measurable fun σ : Bool → SideTree => σ s := fun s => measurable_pi_apply s
  refine measurableSet_setOfPred.2 (Measurable.and (.forall fun s => (measurableSet_sideFine.preimage (h s)).mem) ?_)
  exact .forall fun a => .forall fun b => measurable_const.imp
    (measurableSet_eq_fun ((m_per a).comp (h false)) ((m_per b).comp (h true))).mem.not

/-- The Borel set of trees. -/
def goodTrees : Set S12.PrimaryInput := {t | Both (side t)}

theorem measurableSet_goodTrees : MeasurableSet goodTrees :=
  measurableSet_both.preimage (measurable_pi_iff.2 fun s => side_measurable s)

/-- The task, from the almost sure statement; the clauses `aim` and `outside` are from P1697. -/
theorem fineTrees_of (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem)
    (h : ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), P560.Kind p → ∀ᵐ ω ∂p.law, Both (side (p.limit ω).tree)) :
    P560.Gap2 := P1697.fineTrees_of k1 k2 fun Ω _ p hp => ⟨goodTrees, measurableSet_goodTrees, fun _ ht => extra_of ht, h Ω p hp⟩

end CriticalFK.P1691
