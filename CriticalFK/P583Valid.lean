import CriticalFK.P583Count

/-! P583: every plan of an exact choice is valid (pp.200--202, 206--208). -/
noncomputable section
open Filter Topology
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P583
open CriticalFK.I01

variable {d : ℕ} {f : AddressFrame d} {w : TagTable d f.scales.J}

theorem mem_indices {m H b : ℕ} {q : S21.ExactAssignment m H b} {k : Fin H} :
    k ∈ q.indices ↔ ∃ e, q.forced e = some k := by simp [S21.ExactAssignment.indices]
theorem mem_group {m H b : ℕ} {q : S21.ExactAssignment m H b} {k : Fin H} {e : Fin m} :
    e ∈ q.group k ↔ q.forced e = some k := by simp [S21.ExactAssignment.group]

theorem planOf_valid (h64 : 64 ≤ f.scales.R) {r₀ κ : ℝ}
    (hr : ∀ j ≤ f.scales.J+1, r₀ ≤ f.scales.r j ∧
      κ * Real.log (f.scales.r 0) ≤ Real.log (f.scales.r j))
    (hP : ∀ j ≤ f.scales.J, 1 ≤ f.scales.P j) {c : f.Code w} (q : f.Assignment w c)
    (hq : q.Valid c (f.codeLayout w c) f.scales f.shift) {δ : ℕ × ℕ × ℕ}
    (h : AddressFrame.dims q = δ) : (f.planOf w q h).Valid r₀ κ := by
  subst h
  obtain ⟨-, -, -, hb, hrep, hfo, -, -⟩ := hq
  have htime : ∀ a, 0 ≤ (AddressFrame.leavesOf q).time a ∧
      (AddressFrame.leavesOf q).time a ≤ f.horizon := by
    intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa [AddressFrame.leavesOf, S21.ExactAssignment.leaves] using hb a
    · simpa [AddressFrame.leavesOf, S21.ExactAssignment.leaves] using hrep a
  refine ⟨h64, hr, htime, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    change 1 ≤ S21.rowTolerance 2 (f.scales.P (w.link e).1) f.L (q.bin e).val
    have h1 := hP (w.link e).1 (Nat.lt_succ_iff.1 (w.link e).1.isLt)
    have h2 := Real.exp_pos (Real.sqrt f.L)
    have h3 := Real.one_le_exp (Nat.cast_nonneg (α := ℝ) (q.bin e).val)
    unfold S21.rowTolerance
    nlinarith
  · intro i
    exact (mem_chunkSet.1 (((AddressFrame.chunkSet (AddressFrame.leavesOf q)).equivFin.symm
      (Fin.cast rfl i)).2)).2.2
  · intro i j hij
    refine chunk_disjoint (((AddressFrame.chunkSet (AddressFrame.leavesOf q)).equivFin.symm
      (Fin.cast rfl i)).2) (((AddressFrame.chunkSet (AddressFrame.leavesOf q)).equivFin.symm
      (Fin.cast rfl j)).2) fun h => hij ?_
    exact (AddressFrame.chunkSet (AddressFrame.leavesOf q)).equivFin.symm.injective (Subtype.ext h)
  · intro i
    set z := ((AddressFrame.testSet (f := f) (AddressFrame.graphOf q)).equivFin.symm
      (Fin.cast rfl i)) with hz
    have ht : AddressFrame.testOf (f := f) (AddressFrame.graphOf q) z.1.1 z.1.2 =
        some ((f.planOf w q rfl).tests i) := (Option.some_get _).symm
    obtain ⟨h1, h2, h3, h4, h5⟩ := testOf_some ht
    refine ⟨?_, ?_, ?_, ?_, ?_, h5⟩
    · rw [h2]; exact Nat.lt_succ_iff.1 z.1.2.isLt
    · rw [h2]; exact (center_some h1).2
    · intro x hx
      unfold S22.IntegrationPlan.window at hx
      rw [h2, h3] at hx
      exact h4 x hx
    · intro h; rw [h3] at h; cases h
    · intro h; rw [h3] at h; cases h
  · intro i j hij hl heq
    set z := ((AddressFrame.testSet (f := f) (AddressFrame.graphOf q)).equivFin.symm
      (Fin.cast rfl i)) with hz
    set y := ((AddressFrame.testSet (f := f) (AddressFrame.graphOf q)).equivFin.symm
      (Fin.cast rfl j)) with hy
    have ht : AddressFrame.testOf (f := f) (AddressFrame.graphOf q) z.1.1 z.1.2 =
        some ((f.planOf w q rfl).tests i) := (Option.some_get _).symm
    have ht' : AddressFrame.testOf (f := f) (AddressFrame.graphOf q) y.1.1 y.1.2 =
        some ((f.planOf w q rfl).tests j) := (Option.some_get _).symm
    obtain ⟨h1, h2, -⟩ := testOf_some ht
    obtain ⟨h1', h2', -⟩ := testOf_some ht'
    have e1 := (center_some h1).1
    have e2 := (center_some h1').1
    rw [h2, h2'] at hl heq
    have e3 : z.1.1 = y.1.1 := e1.symm.trans (heq.trans e2)
    have e4 : z = y := Subtype.ext (Prod.ext e3 (Fin.ext hl))
    exact hij ((AddressFrame.testSet (f := f) (AddressFrame.graphOf q)).equivFin.symm.injective e4)
  · intro i j hij
    exact q.indices.equivFin.symm.injective (Subtype.ext hij)
  · intro i
    set k := (q.indices.equivFin.symm (Fin.cast rfl i)) with hk
    obtain ⟨e, he⟩ := mem_indices.1 k.2
    have hne : ({j | ∃ e ∈ q.group k.1, j = (w.link e).1.val} : Set ℕ).Nonempty :=
      ⟨_, e, mem_group.2 he, rfl⟩
    refine ⟨?_, ?_, Fin.natAdd d e, ?_⟩
    · obtain ⟨e', he', h'⟩ := Nat.sInf_mem hne
      change sInf {j | ∃ e ∈ q.group k.1, j = (w.link e).1.val} ≤
        (q.group k.1).sup fun e => (w.link e).1.val
      rw [h']
      exact Finset.le_sup (f := fun e => (w.link e).1.val) he'
    · change ((q.group k.1).sup fun e => (w.link e).1.val) ≤ f.scales.J
      exact Finset.sup_le fun e _ => Nat.lt_succ_iff.1 (w.link e).1.isLt
    · have h1 : (AddressFrame.leavesOf q).time (Fin.natAdd d e) = (k.1.val : ℤ) + 1 := by
        simp [AddressFrame.leavesOf, S21.ExactAssignment.leaves,
          S21.ExactAssignment.representative, he]
      change |((k.1 : Fin f.horizon) : ℤ) - (AddressFrame.leavesOf q).time (Fin.natAdd d e)| ≤ 1
      rw [h1]; simp

/-- The data of one plan which `PlansValid_actual` asks for. -/
theorem family_facts (h64 : 64 ≤ f.scales.R) (hT : 0 < f.scales.T)
    (δ : ℕ × ℕ × ℕ) (c : (f.family w δ).Code 0) (i : Fin ((f.family w δ).assignments 0 c)) :
    ∃ q : f.Assignment w c, q ∈ f.admissible w δ c ∧
      q.Valid c (f.codeLayout w c) f.scales f.shift ∧
      (f.family w δ).windows 0 ≤ c.total w.depth ∧
      ((f.family w δ).auxiliary 0 c i).K ≤ (f.family w δ).windows 0 ∧
      δ.1 + δ.2.2 ≤ d + 2 * w.links := by
  let q := (f.admissible w δ c).equivFin.symm i
  have hm := Finset.mem_filter.1 q.2
  have hv : q.1.Valid c (f.codeLayout w c) f.scales f.shift := (Finset.mem_filter.1 hm.1).2
  have hδ : AddressFrame.dims q.1 = δ := hm.2.1
  refine ⟨q.1, q.2, hv, ?_, ?_, ?_⟩
  · exact (congrArg (fun x => x.2.1) hδ).ge.trans (tests_le q.1 hT (by omega) hv)
  · exact ((List.length_filterMap_le _ _).trans (Finset.length_toList _).le).trans
      (congrArg (fun x => x.2.1) hδ).le
  · have h1 := chunkSet_card (AddressFrame.leavesOf q.1)
    have h2 := indices_card q.1
    have h3 : (AddressFrame.chunkSet (AddressFrame.leavesOf q.1)).card = δ.1 := congrArg Prod.fst hδ
    have h4 : q.1.indices.card = δ.2.2 := congrArg (fun x => x.2.2) hδ
    omega

end CriticalFK.P583
