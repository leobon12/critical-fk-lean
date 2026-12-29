import CriticalFK.S07StatementsTiling

/-! Two general lemmas of Section 5: finiteness of the large nodes of a nested
tree with null siblings and null rays, and additivity over a null skeleton. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P140
open CriticalFK.S07

/-- Large nodes which extend `v`. -/
def Above (C : Node → Set ℂ) (ε : ℝ) (v : Node) : Set Node :=
  {w | v <+: w ∧ ENNReal.ofReal ε ≤ Metric.ediam (C w)}

theorem nested_prefix {C : Node → Set ℂ} (h : ∀ v j, C (v ++ [j]) ⊆ C v) (v u : Node) :
    C (v ++ u) ⊆ C v := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u j ih =>
    rw [← List.append_assoc]
    exact (h _ _).trans ih

/-- An infinite branch goes on through one child. -/
theorem above_step {C : Node → Set ℂ} (hC : NestedNullTree C) {ε : ℝ} (hε : 0 < ε) (v : Node)
    (hv : (Above C ε v).Infinite) : ∃ j, (Above C ε (v ++ [j])).Infinite := by
  by_contra hcon
  have hcon' : ∀ j, (Above C ε (v ++ [j])).Finite := fun j => by
    by_contra h
    exact hcon ⟨j, h⟩
  apply hv
  refine ((finite_singleton v).union
    ((hC.2.1 v ε hε).biUnion (t := fun j => Above C ε (v ++ [j])) fun j _ => hcon' j)).subset ?_
  rintro w ⟨⟨u, rfl⟩, hw⟩
  cases u with
  | nil => left; simp
  | cons j u =>
    right
    have he : v ++ j :: u = (v ++ [j]) ++ u := by simp
    refine mem_biUnion (x := j) ?_ ⟨⟨u, he.symm⟩, hw⟩
    rw [he] at hw
    exact hw.trans (Metric.ediam_mono (nested_prefix hC.1 _ _))

/-- **König's argument.** No other statement is used. -/
theorem NullTree_finite_of : CriticalFK.S07.NullTree_finite := by
  intro C hC ε hε
  by_contra hinf
  have h0 : (Above C ε []).Infinite := by
    refine fun hf => hinf (hf.subset ?_)
    intro w hw
    exact ⟨List.nil_prefix, hw⟩
  choose! next hnext using fun v => above_step hC hε v
  let g : ℕ → Node := fun n => Nat.rec [] (fun _ v => v ++ [next v]) n
  have hg : ∀ n, (Above C ε (g n)).Infinite := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => exact hnext _ ih
  have hray : ∀ n, List.ofFn (fun i : Fin n => next (g i.val)) = g n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.ofFn_succ_last]
      show List.ofFn (fun i : Fin n => next (g i.val)) ++ [next (g n)] = _
      rw [ih]
  have ht := hC.2.2 fun n => next (g n)
  simp only [hray] at ht
  have hlt := ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))
  obtain ⟨n, hn⟩ := hlt.exists
  obtain ⟨w, ⟨u, rfl⟩, hw⟩ := (hg n).nonempty
  exact absurd (hw.trans (Metric.ediam_mono (nested_prefix hC.1 _ _))) (not_le.2 hn)

/-- Countable additivity over the components of the complement of a null set. -/
theorem Area_from_nullSkeleton_of : CriticalFK.S07.Area_from_nullSkeleton := by
  intro μ U V _ hV hVU hd h0
  rw [← Measure.restrict_iUnion hd hV]
  refine Measure.restrict_congr_set ?_
  exact (LE.le.eventuallySubset (iUnion_subset hVU)).antisymm (ae_le_set.2 h0) |>.symm

end CriticalFK.P140
#print axioms CriticalFK.P140.NullTree_finite_of
#print axioms CriticalFK.P140.Area_from_nullSkeleton_of
