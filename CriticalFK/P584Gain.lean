import CriticalFK.P584Level
import CriticalFK.P583Valid
import CriticalFK.P666

/-! P584: the deterministic gain of one exact choice, with explicit losses (p.210). -/
noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P584
open CriticalFK.I01 CriticalFK.S21

variable {d : ℕ} {f : AddressFrame d} {w : TagTable d f.scales.J}

/-- A sum over the selected tests is a sum over levels and nodes. -/
theorem testSet_sum (D : EqualityData (d + w.links) w.links) (G : Fin (d + w.links) → ℕ → ℝ) :
    ∑ z ∈ AddressFrame.testSet (f := f) D, G z.1 z.2 =
      ∑ j ∈ Finset.range (f.scales.J+1), ∑ v ∈ D.leaves.nodes (f.scales.r j) j,
        if (AddressFrame.testOf (f := f) D v j).isSome then G v j else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ v ∈ D.leaves.nodes (f.scales.r j) j,
      if (AddressFrame.testOf (f := f) D v j).isSome then G v j else 0) (f.scales.J+1)]
  unfold AddressFrame.testSet
  rw [Finset.sum_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v => v ∈ D.leaves.nodes (f.scales.r j) j)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h0 : ∑ v ∈ Finset.univ.filter (fun v => v ∉ D.leaves.nodes (f.scales.r j) j),
      (if v ∈ D.leaves.nodes (f.scales.r j) j ∧
        (AddressFrame.testOf (f := f) D v j).isSome = true then G v j else 0) = 0 :=
    Finset.sum_eq_zero fun v hv => ite_eq_right fun h => (Finset.mem_filter.1 hv).2 h.1
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [hv, true_and]

theorem filterMap_length {α β : Type*} (g : α → Option β) (l : List α) :
    ((l.filterMap g).length : ℝ) = (l.map fun z => if (g z).isSome then (1:ℝ) else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases h : g a with _ | b
    · simp [h, ih]
    · simp [h, ih, add_comm]

theorem charges_count (D : EqualityData (d + w.links) w.links) :
    ((AddressFrame.chargesOf (f := f) D).length : ℝ) =
      ∑ z ∈ AddressFrame.testSet (f := f) D,
        if (extra (f := f) D z.1 z.2).isSome then (1:ℝ) else 0 := by
  rw [← Finset.sum_map_toList]
  exact filterMap_length (fun z : Fin (d + w.links) × Fin (f.scales.J+1) =>
    extra (f := f) D z.1 z.2) _

/-- All tests and all auxiliary charges together. -/
theorem supply_sum (lambda θ : ℝ) (D : EqualityData (d + w.links) w.links) :
    ∑ j ∈ Finset.range (f.scales.J+1), ∑ v ∈ D.leaves.nodes (f.scales.r j) j,
      supply (f := f) lambda θ D v j =
    ∑ z ∈ AddressFrame.testSet (f := f) D,
      payOf lambda θ (AddressFrame.testOf (f := f) D z.1 z.2) +
      lambda / 2 * (AddressFrame.chargesOf (f := f) D).length := by
  rw [charges_count, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact (testSet_sum D fun v j => payOf lambda θ (AddressFrame.testOf (f := f) D v j) +
    lambda / 2 * (if (extra (f := f) D v j).isSome then 1 else 0)).symm

theorem shellProfit_eq {c : f.Code w} (q : f.Assignment w c) {δ : ℕ × ℕ × ℕ}
    (h : AddressFrame.dims q = δ) (lambda θ : ℝ) :
    (f.planOf w q h).shellProfit lambda θ = f.scales.g *
      ∑ z ∈ AddressFrame.testSet (f := f) (AddressFrame.graphOf q),
        payOf lambda θ (AddressFrame.testOf (f := f) (AddressFrame.graphOf q) z.1 z.2) := by
  subst h
  unfold S22.IntegrationPlan.shellProfit
  refine congrArg (f.scales.g * ·) ?_
  refine Eq.trans ?_ (Finset.sum_coe_sort (AddressFrame.testSet (f := f) (AddressFrame.graphOf q))
    fun z => payOf lambda θ (AddressFrame.testOf (f := f) (AddressFrame.graphOf q) z.1 z.2))
  rw [← Equiv.sum_comp (AddressFrame.testSet (f := f) (AddressFrame.graphOf q)).equivFin.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : AddressFrame.testOf (f := f) (AddressFrame.graphOf q)
      ((AddressFrame.testSet (f := f) (AddressFrame.graphOf q)).equivFin.symm i).1.1
      ((AddressFrame.testSet (f := f) (AddressFrame.graphOf q)).equivFin.symm i).1.2 =
      some ((f.planOf w q rfl).tests i) := (Option.some_get _).symm
  rw [ht]
  rfl

theorem profit_choice {c : f.Code w} (q : f.Assignment w c) {δ : ℕ × ℕ × ℕ}
    (h : AddressFrame.dims q = δ) (hR : 1 ≤ f.scales.R)
    (h4 : ∀ j ≤ f.scales.J + 1, 4 ≤ f.scales.r j) (hP : ∀ j ≤ f.scales.J, 0 < f.scales.P j) :
    f.scales.g * ∑ j ∈ Finset.range (f.scales.J+1),
      ((((AddressFrame.graphOf q).leaves.nodes (f.scales.r j) j).card : ℝ) -
        ((AddressFrame.graphOf q).components (f.scales.r j) j).card -
        ((AddressFrame.graphOf q).imprecise f.scales j).card) ≤ (f.planOf w q h).profit := by
  subst h
  refine profit_ge (f.planOf w q rfl)
    (AddressFrame.chunkSet (AddressFrame.leavesOf q)).equivFin.symm (fun _ => rfl) (fun _ => rfl)
    (fun e => ?_) hR h4
  change 0 < S21.rowTolerance 2 (f.scales.P (w.link e).1) f.L (q.bin e).val
  have h1 := hP (w.link e).1 (Nat.lt_succ_iff.1 (w.link e).1.isLt)
  unfold S21.rowTolerance
  positivity

theorem graph_of {c : f.Code w} {q : f.Assignment w c} {δ : ℕ × ℕ × ℕ}
    (hq : q ∈ f.admissible w δ c) : Graph (f := f) (AddressFrame.graphOf q) := by
  obtain ⟨hv, -, -, hfar⟩ := Finset.mem_filter.1 hq
  obtain ⟨-, -, -, hb, hrep, -⟩ := (Finset.mem_filter.1 hv).2
  refine ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, hfar, fun e => ?_⟩
  change 0 ≤ (AddressFrame.leavesOf q).time e ∧ (AddressFrame.leavesOf q).time e ≤ f.horizon
  refine Fin.addCases (fun a => ?_) (fun a => ?_) e
  · simpa [AddressFrame.leavesOf, ExactAssignment.leaves] using hb a
  · simpa [AddressFrame.leavesOf, ExactAssignment.leaves] using hrep a

/-- p.210 for one exact choice. The losses: imprecise rows, irregular nodes, and the
two nodes of each level whose window leaves the timeline. -/
theorem choice_gain (hw : f.Proper w) (hR : 2 ≤ f.scales.R) (hT : 0 < f.scales.T)
    (h4 : ∀ j ≤ f.scales.J + 1, 4 ≤ f.scales.r j) (hP : ∀ j ≤ f.scales.J, 0 < f.scales.P j)
    (hL : 0 ≤ f.L) {lambda θ : ℝ} (hl : 0 < lambda) (hl2 : lambda < 1/2)
    (hθ : 2 * lambda < θ) {c : f.Code w} {q : f.Assignment w c} {δ : ℕ × ℕ × ℕ}
    (hq : q ∈ f.admissible w δ c) (h : AddressFrame.dims q = δ) :
    f.scales.g * ∑ j ∈ Finset.range (f.scales.J+1),
      (((AddressFrame.graphOf q).v (f.scales.r j) j : ℝ) - (AddressFrame.graphOf q).c (f.scales.r j) j
        + lambda * (AddressFrame.graphOf q).v (f.scales.r j) j
        + (3/2:ℝ) * lambda * (covered f w (AddressFrame.graphOf q) j).card) ≤
    (f.planOf w q h).profit + (f.planOf w q h).shellProfit lambda θ +
      lambda * f.scales.g / 2 * (AddressFrame.chargesOf (f := f) (AddressFrame.graphOf q)).length +
      2 * f.budget w c + w.links * (2 * (Real.sqrt f.L + Real.log 4 + 2 * f.scales.g)) +
      f.scales.g * (995 * ((d + w.links : ℕ) : ℝ)) + 3/2 * (f.scales.g * (f.scales.J+1)) := by
  have hG := graph_of hq
  obtain ⟨-, -, -, -, -, -, -, hbin⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).2
  have hg : 0 ≤ f.scales.g := Real.log_natCast_nonneg _
  have hprofit := profit_choice q h (by omega) h4 hP
  have hshell := shellProfit_eq q h lambda θ
  set D := AddressFrame.graphOf q with hD
  have himp := P666.E11_8_of _ _ D f.scales 2 f.L hR (by linarith [h4 _ le_rfl]) (by norm_num) hL
    fun e => ⟨Nat.lt_succ_iff.1 (w.link e).1.isLt, rfl⟩
  have hbin' : (∑ e, ((D.row e).erasureBin : ℝ)) ≤ f.budget w c := by
    have : (∑ e, (D.row e).erasureBin) ≤ f.budget w c := hbin
    exact_mod_cast this
  have hirr := P404.irregular_le D.leaves f.scales hT hR f.shift (f.scales.J+1)
  have hlev := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (f.scales.J+1)) =>
    level_pays hG hw hR hT hl hl2 hθ f.shift j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hlev
  rw [supply_sum lambda θ D, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlev
  have hvc : ∀ j ∈ Finset.range (f.scales.J+1), ((D.v (f.scales.r j) j : ℝ) - D.c (f.scales.r j) j +
      lambda * D.v (f.scales.r j) j + (3/2:ℝ) * lambda * (covered f w D j).card) =
      (((D.leaves.nodes (f.scales.r j) j).card : ℝ) - (D.components (f.scales.r j) j).card -
        (D.imprecise f.scales j).card) + (D.imprecise f.scales j).card +
      (lambda * D.v (f.scales.r j) j + 3/2 * lambda * (covered f w D j).card) := by
    intro j hj
    have h1 := P405.D11_2_Graph_of _ _ _ D hG.valid (f.scales.r j) j (P404.r_pos hT hR j)
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    have h2 : D.u (f.scales.r j) j ≤ (D.components (f.scales.r j) j).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h3 : (D.c (f.scales.r j) j : ℝ) = (D.components (f.scales.r j) j).card -
        D.u (f.scales.r j) j := by
      rw [← Nat.cast_sub h2]; rfl
    have h4 : ((D.leaves.nodes (f.scales.r j) j).card : ℝ) = D.u (f.scales.r j) j +
        D.v (f.scales.r j) j := by exact_mod_cast h1.2.2.2.symm
    rw [h3, h4]; ring
  rw [Finset.sum_congr rfl hvc]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [mul_add, mul_add]
  have hlev' := mul_le_mul_of_nonneg_left hlev hg
  have hirr' := mul_le_mul_of_nonneg_left hirr hg
  have hn : (0:ℝ) ≤ f.scales.g * ((d + w.links : ℕ) : ℝ) := by positivity
  rw [hshell]
  rw [show (2:ℝ) * 2 = 4 by norm_num] at himp
  push_cast at hlev' hirr' himp hn hprofit ⊢
  linarith

end CriticalFK.P584
