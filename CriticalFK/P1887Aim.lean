import CriticalFK.P1848
import CriticalFK.P1697Trees

/-! P1887, part 1: the first label which is left at a node is the target of its route: it lies where the left side ends, up to a whole turn. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1887
open I01 P1153 P1697
open P560 (labelAt Present sourceOf)
open P594 (perimOf)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- **Place of the first label.** (The proof follows `P1697.aim_of`.) -/
theorem first_place (T : Typ p ω) {A B : S12.Address} (hB : Rooted p ω A B) {n : ℕ} (h1 : Present (p.limit ω).tree A n)
    (h2 : ∀ i < n, ¬ Present (p.limit ω).tree A i) : ∃ z : ℤ, labelAt (p.limit ω).tree A n * perimOf ((p.limit ω).tree A) -
      (sourceOf ((p.limit ω).tree A) * perimOf ((p.limit ω).tree A) + P560.leftOf ((p.limit ω).tree A)) = z * perimOf ((p.limit ω).tree A) := by
  set t := (p.limit ω).tree
  obtain ⟨v, hv, hg⟩ := P964.present T.conv.good A
  have hT : 0 < perimOf (t A) := by change 0 < perimOf ((p.limit ω).tree A); rw [hv]; exact hg.start
  have hper : Tendsto (fun j => (P594.diskPerimeter A (p.finite j ω) : ℝ) / p.scale j) atTop (𝓝 (perimOf (t A))) := by
    rw [← P594.perimeter_eq]
    exact P874.length_limit T.base.scale hv (T.conv.node A) (.of_forall fun j d hd => by simp [P594.diskPerimeter, hd])
  have hab : ∀ᶠ j in atTop, ∀ i ∈ Finset.range n, ∀ c u, finiteCaller (p.finite j ω) A = some c → c.targetAt (p.finite j ω).2.1 i = some u →
      c.disk.boundary.idxOf u = c.disk.boundary.length :=
    (eventually_all_finset _).2 fun i hi => absent_ev T (h2 i (Finset.mem_range.1 hi))
  refine whole (ε := fun j => 2 / p.scale j) (((label_lim' T A n).mul hper).sub (((source_lim' T A).mul hper).add (left_lim' T A))) hper hT
    (tendsto_const_nhds.div_atTop T.base.scale) ?_
  filter_upwards [data_ev T A, hab, P964.pick_stable T.base.scale T.conv T.keyed hB n, T.base.scale.eventually_gt_atTop 1]
    with j ⟨c, a1, a2, a3, _, a5, a6⟩ s1 s2 hP
  have hP0 : 0 < p.scale j := one_pos.trans hP
  have hl : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast a2
  obtain ⟨u, hu, u2, u3⟩ := (s2 c a1).2 (by
    rw [(keyed_label T A n).1]
    exact fun h => (show labelAt (p.limit ω).tree A n < 1 from h1).ne (Sum.inr.inj h))
  have ht : c.target (p.finite j ω).2.1 = some u := P1479.target_first c hu u2 u3 fun i hi u' hu' h' =>
    absurd (s1 i (Finset.mem_range.2 hi) c u' a1 hu') (List.idxOf_lt_length_iff.2 ((a3.el u').1 h').2).ne
  obtain ⟨m, hm⟩ := target_mod a3 a5 ht
  have hm : (c.disk.boundary.idxOf u : ℝ) = c.sourceIndex + (S48.callerSplit (p.finite j ω).2.1 c).left + 1 + m * c.disk.filling.1 := by exact_mod_cast hm
  refine ⟨m, ?_⟩
  have e1 : (P594.diskPerimeter A (p.finite j ω) : ℝ) = c.disk.filling.1 := by simp [P594.diskPerimeter, a1]
  rw [label_fin a1 hu, left_fin a1 hP, e1]
  have e2 : (c.disk.boundary.idxOf u : ℝ) / c.disk.filling.1 * (c.disk.filling.1 / p.scale j) - (sourceOf (tr p ω j A) * (c.disk.filling.1 / p.scale j) +
      ((S48.callerSplit (p.finite j ω).2.1 c).left : ℝ) / p.scale j) - m * (c.disk.filling.1 / p.scale j) =
      ((c.sourceIndex : ℝ) - sourceOf (tr p ω j A) * c.disk.filling.1 + 1) / p.scale j := by rw [hm]; field_simp; ring
  rw [e2, abs_div, abs_of_pos hP0]
  refine div_le_div_of_nonneg_right ?_ hP0.le
  rw [abs_le] at a6 ⊢
  constructor <;> linarith [a6.1, a6.2]

end CriticalFK.P1887
#print axioms CriticalFK.P1887.first_place
