import CriticalFK.P38PointCells

/-! The measurable branch containing a fixed point. Addresses are totalized
on exceptional fields; their geometric interpretation is asserted only on
the full-probability event proved in P38PointCells. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : DiscreteMeasurableSpace (List ℕ) := ⟨fun _ => trivial⟩

theorem cellIndexAt_mem {U : Window} {A : Layer} {z : ℂ}
    (h : ∃ i, z ∈ points (cell U A i)) :
    z ∈ points (cell U A (cellIndexAt U A z)) := by
  unfold cellIndexAt
  rw [dif_pos h]
  exact Nat.find_spec h

theorem measurable_cellIndexAt :
    Measurable (fun p : (Window × Layer) × ℂ => cellIndexAt p.1.1 p.1.2 p.2) := by
  let E : Set ((Window × Layer) × ℂ) := {p | ∃ i, p.2 ∈ points (cell p.1.1 p.1.2 i)}
  have hE : MeasurableSet E := by
    simp only [E, ofPred_exists]
    exact MeasurableSet.iUnion P202.measurableSet_mem_cell
  have hm : Measurable (fun p : E => Nat.find p.property) :=
    measurable_find (fun p : E => p.property)
      (fun i => measurable_subtype_coe (P202.measurableSet_mem_cell i))
  exact hm.dite measurable_const hE

def pointAddress (U : Window) (c : ℝ) (k : Fld U) (z : ℂ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let s := pointAddress U c k z n
    cellIndexAt (nodeState U c k s).1 (nodeLayer U c k s) z :: s

def pointState (U : Window) (c : ℝ) (k : Fld U) (z : ℂ) (n : ℕ) : Window × ℝ :=
  nodeState U c k (pointAddress U c k z n)

theorem pointAddress_length (U : Window) (c : ℝ) (k : Fld U) (z : ℂ) (n : ℕ) :
    (pointAddress U c k z n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pointAddress, List.length_cons, ih]

theorem measurable_pointAddress (hF : TwoValuedFamilySpec twoValuedFamily)
    (U : Window) (n : ℕ) :
    Measurable (fun p : (ℝ × Fld U) × ℂ => pointAddress U p.1.1 p.1.2 p.2 n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hs : Measurable (fun p : (ℝ × Fld U) × List ℕ =>
        nodeState U p.1.1 p.1.2 p.2) :=
      measurable_from_prod_countable_left (measurable_nodeState hF U)
    have hl : Measurable (fun p : (ℝ × Fld U) × List ℕ =>
        nodeLayer U p.1.1 p.1.2 p.2) :=
      measurable_from_prod_countable_left (measurable_nodeLayer hF U)
    have he := measurable_fst.prodMk ih
    have hi := measurable_cellIndexAt.comp
      (((hs.comp he).fst.prodMk (hl.comp he)).prodMk measurable_snd)
    exact (measurable_of_countable (fun p : ℕ × List ℕ => p.1 :: p.2)).comp
      (hi.prodMk ih)

theorem measurable_pointState (hF : TwoValuedFamilySpec twoValuedFamily)
    (U : Window) (n : ℕ) :
    Measurable (fun p : (ℝ × Fld U) × ℂ => pointState U p.1.1 p.1.2 p.2 n) := by
  have hs : Measurable (fun p : (ℝ × Fld U) × List ℕ =>
      nodeState U p.1.1 p.1.2 p.2) :=
    measurable_from_prod_countable_left (measurable_nodeState hF U)
  exact hs.comp (measurable_fst.prodMk (measurable_pointAddress hF U n))

theorem pointAddress_valid {U : Window} {c : ℝ} {k : Fld U} {z : ℂ}
    (hz : z ∈ points U)
    (hc : ∀ s, ActiveNode U c k s → z ∈ points (nodeState U c k s).1 →
      ∃ i, ActiveNode U c k (i :: s) ∧ z ∈ points (nodeState U c k (i :: s)).1) :
    ∀ n, ActiveNode U c k (pointAddress U c k z n) ∧
      z ∈ points (pointState U c k z n).1 := by
  intro n
  induction n with
  | zero => exact ⟨trivial, hz⟩
  | succ n ih =>
    obtain ⟨i, -, hi⟩ := hc _ ih.1 ih.2
    have hh := cellIndexAt_mem ⟨i, hi⟩
    exact ⟨⟨ih.1, P202.index_of_mem hh⟩, hh⟩

theorem ae_pointAddress_valid (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) {z : ℂ} (hz : z ∈ points U) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ n,
      ActiveNode U c k (pointAddress U c k z n) ∧
      z ∈ points (pointState U c k z n).1 := by
  filter_upwards [ae_point_child_at_every_node hF hU c z] with k hk
  exact pointAddress_valid hz hk

theorem point_node_unique {U : Window} {c : ℝ} {k : Fld U} {z : ℂ}
    {s t : List ℕ} (hlen : s.length = t.length)
    (hs : z ∈ points (nodeState U c k s).1)
    (ht : z ∈ points (nodeState U c k t).1) : s = t := by
  induction s generalizing t with
  | nil => exact (List.length_eq_zero_iff.1 hlen.symm).symm
  | cons i s ih =>
    cases t with
    | nil => simp at hlen
    | cons j t =>
      have he : s = t := ih (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen)
        (node_domain_subset_parent U c k s i hs)
        (node_domain_subset_parent U c k t j ht)
      subst t
      exact congrArg (fun n => n :: s) (P202.cell_unique hs ht)

theorem pointState_antitone (U : Window) (c : ℝ) (k : Fld U) (z : ℂ) :
    Antitone (fun n => (pointState U c k z n).1) := by
  apply antitone_nat_of_succ_le
  intro n
  exact P202.cell_le' _ _ _

theorem pointAddress_add (U : Window) (c : ℝ) (k : Fld U) (z : ℂ) (m n : ℕ) :
    pointAddress U c k z (m + n) =
      pointAddress (pointState U c k z n).1 (pointState U c k z n).2
        (restrictField (pointState U c k z n).1 k) z m ++ pointAddress U c k z n := by
  induction m with
  | zero => simp only [Nat.zero_add, pointAddress, List.nil_append]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [pointAddress, ih, nodeState_append, nodeLayer_append, List.cons_append,
      pointState]

theorem pointState_add (U : Window) (c : ℝ) (k : Fld U) (z : ℂ) (m n : ℕ) :
    pointState U c k z (m + n) =
      pointState (pointState U c k z n).1 (pointState U c k z n).2
        (restrictField (pointState U c k z n).1 k) z m := by
  unfold pointState
  rw [pointAddress_add, nodeState_append]
  rfl

#print axioms measurable_pointState
#print axioms ae_pointAddress_valid
#print axioms pointState_add

end CriticalFK.P38
