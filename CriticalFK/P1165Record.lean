import CriticalFK.P203SignedConditional
import CriticalFK.P203GenerationCells

/-! P1165: the state, the activity and the wall of a node are explicit measurable functions of the
finitely many generation layers up to the depth of the node. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1165
open S10 P38 P201 P203

/-- Domain and height of an address, read from the generations. -/
def stateOf (U : Window) (c : ℝ) (A : ℕ → Layer) : List ℕ → Window × ℝ
  | [] => (U, c)
  | i :: t => (cel (off U (A t.length)) i, (A t.length).label i)

/-- Activity of an address, read from the generations. -/
def ActOf (U : Window) (c : ℝ) (A : ℕ → Layer) : List ℕ → Prop
  | [] => True
  | i :: t => ActOf U c A t ∧ idx (off U (A t.length)) i ∧ rationalPoint i ∈ (stateOf U c A t).1

/-- Shift and wall as functions of the two states at a node. -/
def wallAt (i : ℕ) (p q : Window × ℝ) : S10.Wall :=
  ⟨compactJordanReader (windowBoundary q.1), if p.2 < q.2 then pole else pt (rationalPoint i),
    midpointResidue p.2 q.2⟩

def shiftAt (p q : Window × ℝ) : ℝ :=
  integerHeight (midpointResidue p.2 q.2) - (p.2 + q.2) / 2

theorem nodeWall_cons (U : Window) (c : ℝ) (h : Fld U) (i : ℕ) (t : List ℕ) :
    nodeWall U c h (i :: t) = wallAt i (nodeState U c h t) (nodeState U c h (i :: t)) := rfl

section determination
variable {U : Window} {c : ℝ} {h : Fld U}

/-- The name of an active node is the name of its cell in the filled generation. -/
theorem node_index {n : ℕ} {A : Layer} (hA : GenerationCells U c h n A) {i : ℕ} {t : List ℕ}
    (hl : t.length = n) (ha : ActiveNode U c h (i :: t)) :
    idx (off U A) i ∧ nodeState U c h (i :: t) = (cel (off U A) i, A.label i) := by
  obtain ⟨k, hk, he⟩ := hA.1 (i :: t) (by simp [hl]) ha
  have hi : idx (off (nodeState U c h t).1 (nodeLayer U c h t)) i := ha.2
  have hd : cel (off (nodeState U c h t).1 (nodeLayer U c h t)) i = cel (off U A) k := by
    have h1 := congrArg Prod.fst he
    change cell (nodeState U c h t).1 (nodeLayer U c h t) i = _ at h1
    rwa [cell_eq] at h1
  rw [cel_idx hi, cel_idx hk] at hd
  have h1 : rationalPoint i ∈ cmp (off U A) k := hd ▸ self_cmp hi.1
  have h2 : rationalPoint k ∈ cmp (off (nodeState U c h t).1 (nodeLayer U c h t)) i :=
    hd ▸ self_cmp hk.1
  have hki : k = i := by
    rcases lt_trichotomy k i with hlt | heq | hlt
    · exact absurd h2 (hi.2 k hlt)
    · exact heq
    · exact absurd h1 (hk.2 i hlt)
  subst hki
  exact ⟨hk, he⟩

theorem active_unique {A : ℕ → Layer} (hA : ∀ n, GenerationCells U c h n (A n)) :
    ∀ (s t : List ℕ), s.length = t.length → ActiveNode U c h s → ActiveNode U c h t →
      ∀ z : ℂ, z ∈ (nodeState U c h s).1 → z ∈ (nodeState U c h t).1 → s = t := by
  intro s
  induction s with
  | nil => intro t hl _ _ _ _ _; exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons i s ih =>
    intro t hl hs ht z hz hw
    cases t with
    | nil => simp at hl
    | cons j t =>
      have hl' : s.length = t.length := by simpa using hl
      have h1 := (node_index (hA t.length) hl' hs).2
      have h2 := (node_index (hA t.length) rfl ht).2
      have hz1 := hz
      have hw1 := hw
      rw [h1] at hz1
      rw [h2] at hw1
      have hij : i = j := (mem_cel.1 hz1).2.1.symm.trans (mem_cel.1 hw1).2.1
      have := ih t hl' hs.1 ht.1 z (node_domain_subset_parent U c h s i hz)
        (node_domain_subset_parent U c h t j hw)
      rw [hij, this]

/-- **The nodes are read from the generations.** -/
theorem node_read {A : ℕ → Layer} (hA : ∀ n, GenerationCells U c h n (A n)) (s : List ℕ) :
    (ActiveNode U c h s ↔ ActOf U c A s) ∧
      (ActiveNode U c h s → nodeState U c h s = stateOf U c A s) := by
  induction s with
  | nil => exact ⟨Iff.rfl, fun _ => rfl⟩
  | cons i t ih =>
    refine ⟨⟨fun ha => ?_, fun ha => ?_⟩, fun ha => (node_index (hA t.length) rfl ha).2⟩
    · refine ⟨ih.1.1 ha.1, (node_index (hA t.length) rfl ha).1, ?_⟩
      rw [← ih.2 ha.1]
      exact off_le _ _ (show idx (off (nodeState U c h t).1 (nodeLayer U c h t)) i from ha.2).1
    · obtain ⟨h1, h2, h3⟩ := ha
      have ht := ih.1.2 h1
      rw [← ih.2 ht] at h3
      obtain ⟨s, hs, has, he⟩ := (hA t.length).2 i h2
      cases s with
      | nil => simp at hs
      | cons j s =>
        have hs' : s.length = t.length := by simpa using hs
        obtain ⟨h4, h5⟩ := node_index (hA t.length) hs' has
        have hm : rationalPoint i ∈ (nodeState U c h (j :: s)).1 := by
          rw [he]
          change rationalPoint i ∈ cel _ i
          rw [cel_idx h2]
          exact self_cmp h2.1
        have hm' := hm
        rw [h5] at hm'
        have hij : i = j := (ix_rat h2).symm.trans (mem_cel.1 hm').2.1
        have hst : s = t := active_unique hA s t hs' has.1 ht _
          (node_domain_subset_parent U c h s j hm) h3
        rw [hij, ← hst]
        exact has

end determination

section measurability
variable {X : Type} [MeasurableSpace X] {U : Window} {A : X → ℕ → Layer}

theorem measurable_stateOf (c : ℝ) (s : List ℕ)
    (hA : ∀ m, m < s.length → Measurable fun x => A x m) :
    Measurable fun x => stateOf U c (A x) s := by
  cases s with
  | nil => exact measurable_const
  | cons i t =>
    have h := hA t.length (by simp)
    exact ((meas_cel i).comp (meas_offU.comp h)).prodMk ((meas_lab i).comp h)

theorem measurableSet_actOf (c : ℝ) (s : List ℕ)
    (hA : ∀ m, m < s.length → Measurable fun x => A x m) :
    MeasurableSet {x | ActOf U c (A x) s} := by
  induction s with
  | nil => exact MeasurableSet.univ
  | cons i t ih =>
    have hA' : ∀ m, m < t.length → Measurable fun x => A x m :=
      fun m hm => hA m (hm.trans (by simp))
    refine (ih hA').inter ((meas_offU.comp (hA t.length (by simp)) (meas_idx i)).inter ?_)
    exact ((measurable_stateOf c t hA').fst.prodMk (measurable_const (a := rationalPoint i))) meas_mem2

theorem stateOf_bounded (hU : Bornology.IsBounded (points U)) (c : ℝ) (A : ℕ → Layer) (s : List ℕ) :
    Bornology.IsBounded (points (stateOf U c A s).1) := by
  cases s with
  | nil => exact hU
  | cons i t => exact hU.subset ((cel_le _ _).trans (off_le _ _))

theorem measurable_shiftOf (c : ℝ) (i : ℕ) (t : List ℕ)
    (hA : ∀ m, m < (i :: t).length → Measurable fun x => A x m) :
    Measurable fun x => shiftAt (stateOf U c (A x) t) (stateOf U c (A x) (i :: t)) := by
  have ha := (measurable_stateOf (U := U) c t fun m hm => hA m (hm.trans (by simp))).snd
  have hb := (measurable_stateOf (U := U) c (i :: t) hA).snd
  exact ((measurable_of_countable fun n : ℤ => integerHeight (n % 4)).comp
    ((ha.add hb).div_const (2 * heightGap)).floor).sub ((ha.add hb).div_const 2)

theorem measurable_wallOf (hU : Bornology.IsBounded (points U)) (c : ℝ) (i : ℕ) (t : List ℕ)
    (hA : ∀ m, m < (i :: t).length → Measurable fun x => A x m) :
    Measurable fun x => wallAt i (stateOf U c (A x) t) (stateOf U c (A x) (i :: t)) := by
  have ha := (measurable_stateOf (U := U) c t fun m hm => hA m (hm.trans (by simp))).snd
  have hs := measurable_stateOf (U := U) c (i :: t) hA
  have hb := hs.snd
  apply measurable_comap_iff.mpr
  exact (measurable_windowBoundaryLoop hs.fst fun x => stateOf_bounded hU c (A x) (i :: t)).prodMk
    ((measurable_const.ite (measurableSet_lt ha hb) measurable_const).prodMk
      ((measurable_of_countable (fun n : ℤ => n % 4)).comp
        (((ha.add hb).div_const (2 * heightGap)).floor)))

end measurability
end CriticalFK.P1165
