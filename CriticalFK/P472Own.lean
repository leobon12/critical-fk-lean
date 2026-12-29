import CriticalFK.P472Aut
import CriticalFK.P86Full
import CriticalFK.P62BoundaryGluing

/-! P472, part 2c: **the own chart of a good surface is good**: two generic charts cover the boundary without the two ends, and the critical
length is glued from them. So a surface which is good in almost every chart has a length which is not zero in its own chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S04 P291
open P88 (moved act autM autI GoodLen)
open P104 (LM)
open P114 (lift edge edge_open edge_chart uncayley_circle)

/-- The part of the edge seen in the chart `g`. -/
def part (g : DiskAut) : Set ℝ := edge (fun z => autMap (autI g) z) (univ \ {-1}) ∩ {0}ᶜ

theorem part_cg {k : HField} {g : DiskAut} (HA : CG (U := hWin) {0}ᶜ (moved 2 g k)) :
    IsOpen (part g) ∧ CG (U := hWin) (part g) k ∧ EdgeChart (lift fun z => autMap (autI g) z) hWin hWin (part g) {0}ᶜ
      (fun x => (lift (fun z => autMap (autI g) z) x).re) := by
  have hc : ContinuousOn (fun z => autMap (autI g) z) (Metric.closedBall 0 1) := P88.autMap_cont _
  have h : Conf (fun z => autMap (autI g) z) dWin dWin := P88.conf_aut _
  have hO' : IsOpen (univ \ {-1} : Set ℂ) := isOpen_univ.sdiff isClosed_singleton
  have hI : IsOpen (part g) := (edge_open hc hO').inter isOpen_compl_singleton
  have hE0 := edge_chart h hc (O := univ \ {-1}) (fun x hx _ => P88.autMap_circle _ hx) hI inter_subset_left
  have hE : EdgeChart (lift fun z => autMap (autI g) z) hWin hWin (part g) {0}ᶜ (fun x => (lift (fun z => autMap (autI g) z) x).re) := by
    refine ⟨hE0.1, hE0.2.1, fun x hx => ⟨?_, (hE0.2.2 x hx).2⟩⟩
    obtain ⟨⟨a1, a2⟩, -⟩ := hx
    exact uncayley_ne (P88.autMap_circle _ (P91.cayley_mem x)) a2 a1.2
  refine ⟨hI, ?_, hE⟩
  have h4 := (cg_chart flat HA hE).1
  have e : chg 2 hWin (lift fun z => autMap (autI g) z) (moved 2 g k) = k := by
    rw [← chg_turn g conf_id]; exact lift_id k
  rwa [e] at h4

theorem Surf5.ne {k : HField} (H : Surf5 k) : cr k ≠ 0 := by
  have hP : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  obtain ⟨s, hs, h⟩ := H
  obtain ⟨g, g1, g2⟩ := h.exists
  have n1 : ‖autMap g 1‖ = 1 := P88.autMap_circle g norm_one
  have n2 : ‖autMap g (-1)‖ = 1 := P88.autMap_circle g (by simp)
  obtain ⟨g', ⟨g1', -⟩, a1, a2, a3, a4⟩ := (h.and ((generic (a := 1) norm_one n1).and ((generic (a := 1) norm_one n2).and
    ((generic (a := -1) (by simp) n1).and (generic (a := -1) (by simp) n2))))).exists
  let V : ℕ → Set ℝ := fun i => if i = 0 then part g else part g'
  have hV : ∀ i, IsOpen (V i) ∧ CG (U := hWin) (V i) k := fun i => by
    by_cases hi : i = 0
    · simp only [V, hi, ite_true]; exact ⟨(part_cg g1).1, (part_cg g1).2.1⟩
    · simp only [V, hi, ite_false]; exact ⟨(part_cg g1').1, (part_cg g1').2.1⟩
  have hVU : ∀ i, V i ⊆ {0}ᶜ := fun i => by
    by_cases hi : i = 0
    · simp only [V, hi, ite_true]; exact inter_subset_right
    · simp only [V, hi, ite_false]; exact inter_subset_right
  have hUV : ({0}ᶜ : Set ℝ) ⊆ ⋃ i, V i := fun x hx => by
    by_cases h1 : x ∈ part g
    · exact mem_iUnion.2 ⟨0, h1⟩
    · refine mem_iUnion.2 ⟨1, ?_⟩
      show x ∈ part g'
      have hx1 : ‖S04.cayley x‖ = 1 := P91.cayley_mem x
      have back : ∀ (a : DiskAut) {w : ℂ}, autMap (autI a) (S04.cayley x) = w → S04.cayley x = autMap a w := fun a w e => by
        rw [← e, P88.autMap_autI a hx1.le]
      have h2 : S04.cayley x = autMap g 1 ∨ S04.cayley x = autMap g (-1) := by
        by_contra hn
        push Not at hn
        exact h1 ⟨⟨⟨mem_univ _, fun e => hn.2 (back g e)⟩, fun e => hn.1 (back g e)⟩, hx⟩
      refine ⟨⟨⟨mem_univ _, fun e => ?_⟩, fun e => ?_⟩, hx⟩
      · have := back g' e
        rcases h2 with h2 | h2 <;> rw [h2] at this
        exacts [a3 this.symm, a4 this.symm]
      · have := back g' e
        rcases h2 with h2 | h2 <;> rw [h2] at this
        exacts [a1 this.symm, a2 this.symm]
  -- the subcritical lengths
  have L1 : ∀ n, QuantumZipper.IsVagueLimitOnR {0}ᶜ (edgeSeq (sq n) k) (edgeLen (sq n) {0}ᶜ k) := fun n => by
    have hf : S03A2.LocFin ({0}ᶜ : Set ℝ) (edgeSeq (sq n) k) := fun K hK hKJ =>
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (P86.app_locFin flat k K hK hKJ)
    exact S03A2.edgeLen_spec (S03A2.Vg.glue (m := edgeSeq (sq n) k) (μ := fun i => edgeLen (sq n) (V i) k) (fun i => (hV i).1) hVU hUV hf
      fun i => ((hV i).2.good n).lim)
  have L2 : ∀ n i, boundaryBelow (sq n) (V i) k = (boundaryBelow (sq n) {0}ᶜ k).restrict (V i) := fun n i => by
    have h3 := (S03A4.edge_restrict (W := hWin) le_rfl (S34J1.flat (hV i).1) (hVU i) (L1 n)).2
    rw [Lib.N21_2.restrictField_self] at h3
    unfold boundaryBelow
    rw [h3, Measure.restrict_smul]
  choose μ hμ using fun i => (hV i).2.lim
  have L3 : ∀ i, S03A2.Vg (V i) (fun n => boundaryBelow (sq n) {0}ᶜ k) (μ i) := fun i => by
    have := hμ i
    unfold P62.Boundary.Limit at this
    simp only [L2 _ i] at this
    exact P62.Boundary.vague_restrict_source.mp this
  have hlt : ∀ n, P291.sq n < 2 := fun n => (sq_mem n).2
  have L4 : P62.Boundary.Limit (U := hWin) {0}ᶜ sq k (S03A2.glued V μ) :=
    S03A2.Vg.glue (fun i => (hV i).1) hVU hUV (P62.Boundary.below_locFin _ hlt k) L3
  have e1 : cr k = S03A2.glued V μ := crit_eq isOpen_compl_singleton L4
  intro h0
  have e2 : μ 0 = 0 := by
    rw [← S03A2.glued_restrict (fun i => (hV i).1) L3 0, ← e1, h0, Measure.restrict_zero]
  -- the length in the first chart
  obtain ⟨hI, -, hE⟩ := part_cg g1
  have h5 := (cg_chart flat g1 hE).2 (part g) Subset.rfl hI.measurableSet
  have e : chg 2 hWin (lift fun z => autMap (autI g) z) (moved 2 g k) = k := by
    rw [← chg_turn g conf_id]; exact lift_id k
  rw [e, show boundaryCritical hWin (part g) k = μ 0 from crit_eq hI (hμ 0), e2] at h5
  have h6 : cr (moved 2 g k) ((fun x : ℝ => (lift (fun z => autMap (autI g) z) x).re) '' part g) = 0 := h5.symm
  have hat := GoodLen.atom hs g2
  refine len_ne hs g2 (Measure.measure_univ_eq_zero.1 ?_)
  let F : Set ℝ := {0} ∪ ({y : ℝ | S04.cayley y = autMap (autI g) 1} ∪ {y : ℝ | S04.cayley y = autMap (autI g) (-1)})
  have hF : cr (moved 2 g k) F = 0 := by
    have sub : ∀ w : ℂ, cr (moved 2 g k) {y : ℝ | S04.cayley y = w} = 0 := fun w => by
      by_cases hw : ∃ y : ℝ, S04.cayley y = w
      · obtain ⟨y, hy⟩ := hw
        exact measure_mono_null (fun y' hy' => P91.cayley_inj (hy'.trans hy.symm)) (hat y)
      · exact measure_mono_null (fun y' hy' => (hw ⟨y', hy'⟩).elim) (measure_empty (μ := cr (moved 2 g k)))
    exact measure_union_null (hat 0) (measure_union_null (sub _) (sub _))
  refine measure_mono_null (fun y _ => ?_) (measure_union_null h6 hF)
  by_cases hy : y ∈ F
  · exact Or.inr hy
  left
  simp only [F, mem_union, mem_singleton_iff, not_or] at hy
  obtain ⟨y0, y1, y2⟩ := hy
  have hy1 : ‖S04.cayley y‖ = 1 := P91.cayley_mem y
  set w := autMap g (S04.cayley y) with hw
  have hw1 : ‖w‖ = 1 := P88.autMap_circle g hy1
  have hwi : autMap (autI g) w = S04.cayley y := P88.autI_autMap g hy1.le
  have b1 : w ≠ 1 := fun e => y1 (by show S04.cayley y = _; rw [← hwi, e])
  have b2 : w ≠ -1 := fun e => y2 (by show S04.cayley y = _; rw [← hwi, e])
  have hx : S04.cayley (((uncayley w).re : ℝ) : ℂ) = w := by rw [uncayley_circle hw1 b1, P88.cayley_uncayley b1]
  refine ⟨(uncayley w).re, ⟨⟨⟨mem_univ _, ?_⟩, ?_⟩, fun e => uncayley_ne hw1 b1 b2 e⟩, ?_⟩
  · show autMap (autI g) (S04.cayley _) ≠ -1
    rw [hx, hwi]; intro e
    refine y0 (P91.cayley_inj (e.trans ?_)); norm_num [S04.cayley]
  · show autMap (autI g) (S04.cayley _) ≠ 1
    rw [hx, hwi]; exact cayley_real_one y
  · show (uncayley (autMap (autI g) (S04.cayley _))).re = y
    rw [hx, hwi, P88.uncayley_cayley (by rw [Complex.ofReal_im]), Complex.ofReal_re]

theorem Surf5.good' {k : HField} (H : Surf5 k) : Good4 k := H.good H.ne

end CriticalFK.P472
