import CriticalFK.P1078Plan

/-! Regularity and bounded traces after filling all cells of a layer, including the exterior cell. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint Metric
open scoped Classical
namespace CriticalFK.P1145
open S10 P201 P1078

/-! ### Measurable carriers -/

theorem meas_bdd : MeasurableSet {g : Layer | Bornology.IsBounded g.trace} := by
  have e : {g : Layer | Bornology.IsBounded g.trace} =
      ⋃ N : ℕ, {g : Layer | (g.trace ∩ (closedBall (0 : ℂ) N)ᶜ).Nonempty}ᶜ := by
    ext g
    simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff]
    constructor
    · intro h
      obtain ⟨R, hR⟩ := h.subset_closedBall (0 : ℂ)
      obtain ⟨N, hN⟩ := exists_nat_ge R
      exact ⟨N, fun ⟨z, h1, h2⟩ => h2 (closedBall_subset_closedBall hN (hR h1))⟩
    · rintro ⟨N, hN⟩
      exact isBounded_closedBall.subset fun z hz => by_contra fun h => hN ⟨z, hz, h⟩
  rw [e]
  exact MeasurableSet.iUnion fun N => (meas_hit isClosed_closedBall.isOpen_compl).compl

theorem meas_layerData (U : Window) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet {a : Layer | LayerData U S a} := by
  have e : {a : Layer | LayerData U S a} =
      (⋂ n, ({a : Layer | idx (off U a) n}ᶜ ∪ {a : Layer | a.label n ∈ S})) ∩
      ⋂ n, ({a : Layer | idx (off U a) n}ᶜ ∪ {a : Layer | IsDirichletDomain (cel (off U a) n)}) := by
    ext a
    simp only [LayerData, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
      imp_iff_not_or]
  rw [e]
  have hi : ∀ n, MeasurableSet {a : Layer | idx (off U a) n} := fun n => meas_offU (meas_idx n)
  exact (MeasurableSet.iInter fun n => (hi n).compl.union ((meas_lab n) hS)).inter
    (MeasurableSet.iInter fun n => (hi n).compl.union
      (((meas_cel n).comp meas_offU) meas_dirichlet))

/-- A measurable form of: the filler `g` of the cell `n` of `a` is regular, bounded, with the right labels. -/
def Fine (U : Window) (α β : ℝ) (n : ℕ) (a g : Layer) : Prop :=
  idx (off U a) n → (frontier (points (cel (off U a) n)) ⊆ g.trace ∧
    g.trace ⊆ closure (points (cel (off U a) n)) ∧
    volume (g.trace ∩ points (cel (off U a) n)) = 0 ∧ Ring (off (cel (off U a) n) g)) ∧
    Bornology.IsBounded g.trace ∧
    ∀ k, idx (off (cel (off U a) n) g) k → g.label k = a.label n - α ∨ g.label k = a.label n + β

theorem meas_fine (U : Window) (α β : ℝ) (n : ℕ) :
    MeasurableSet {q : Layer × Layer | Fine U α β n q.1 q.2} := by
  have h1 : Measurable fun q : Layer × Layer => cel (off U q.1) n :=
    ((meas_cel n).comp meas_offU).comp measurable_fst
  have h2 : Measurable fun q : Layer × Layer => (cel (off U q.1) n, q.2) := h1.prodMk measurable_snd
  have h3 : Measurable fun q : Layer × Layer => off (cel (off U q.1) n) q.2 := meas_off.comp h2
  have hl : Measurable fun q : Layer × Layer => q.1.label n := (meas_lab n).comp measurable_fst
  have h4 : ∀ k, MeasurableSet {q : Layer × Layer | q.2.label k = q.1.label n - α} := fun k =>
    measurableSet_eq_fun ((meas_lab k).comp measurable_snd) (hl.sub_const _)
  have h5 : ∀ k, MeasurableSet {q : Layer × Layer | q.2.label k = q.1.label n + β} := fun k =>
    measurableSet_eq_fun ((meas_lab k).comp measurable_snd) (hl.add_const _)
  have e : {q : Layer × Layer | Fine U α β n q.1 q.2} =
      {q : Layer × Layer | idx (off U q.1) n}ᶜ ∪
      (({q : Layer × Layer | frontier (points (cel (off U q.1) n)) ⊆ q.2.trace} ∩
        ({q : Layer × Layer | q.2.trace ⊆ closure (points (cel (off U q.1) n))} ∩
        ({q : Layer × Layer | volume (q.2.trace ∩ points (cel (off U q.1) n)) = 0} ∩
        {q : Layer × Layer | Ring (off (cel (off U q.1) n) q.2)}))) ∩
      ({q : Layer × Layer | Bornology.IsBounded q.2.trace} ∩
        ⋂ k, ({q : Layer × Layer | idx (off (cel (off U q.1) n) q.2) k}ᶜ ∪
          ({q : Layer × Layer | q.2.label k = q.1.label n - α} ∪
            {q : Layer × Layer | q.2.label k = q.1.label n + β})))) := by
    ext q
    simp only [Fine, mem_ofPred_eq, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, imp_iff_not_or]
  rw [e]
  exact (measurable_fst (meas_offU (meas_idx n))).compl.union
    (((h2 meas_fr).inter ((h2 meas_incl).inter ((h2 meas_nul).inter (h3 meas_ring)))).inter
      ((measurable_snd meas_bdd).inter (MeasurableSet.iInter fun k =>
        (h3 (meas_idx k)).compl.union ((h4 k).union (h5 k)))))

/-! ### Deterministic geometry -/

/-- A bounded regular layer of a Dirichlet domain is in the measurable carrier. -/
theorem ring_of {V : Window} (hV : IsDirichletDomain V) {g : Layer} (hg : Reg V g)
    (hb : Bornology.IsBounded g.trace) : P201.Ring (off V g) := by
  refine ⟨by rw [off_compl]; exact hg.2.2.2, ?_⟩
  rcases hV with h | h
  · exact Or.inl (h.2.subset (off_le _ _))
  · right
    rw [off_compl]
    exact hb.union (P202.bounded_compl h)

/-- **The filled trace is bounded.** At most one cell leaves a large ball. -/
theorem fill_bdd {U : Window} (hU : IsDirichletDomain U) {Sel : Set ℝ} {x : Rec} (hx : GR U Sel x)
    (h0 : Bornology.IsBounded x.1.trace)
    (hb : ∀ n, idx (off U x.1) n → x.1.label n ∈ Sel → Bornology.IsBounded (x.2 n).trace) :
    Bornology.IsBounded (fillL U Sel x).trace := by
  rcases hU with h | h
  · exact h.2.closure.subset (fill_reg hx).2.1
  · obtain ⟨R₁, hR₁⟩ := (h0.union (P202.bounded_compl h)).subset_closedBall (0 : ℂ)
    set R := max R₁ 0
    have hR : x.1.trace ∪ (points U)ᶜ ⊆ closedBall (0 : ℂ) R :=
      hR₁.trans (closedBall_subset_closedBall (le_max_left _ _))
    have hE : IsPreconnected (closedBall (0 : ℂ) R)ᶜ :=
      Lib.N34_4.isPreconnected_compl_closedBall 0 (le_max_right _ _)
    have hEW : (closedBall (0 : ℂ) R)ᶜ ⊆ off U x.1 := fun z hz =>
      ⟨by_contra fun h' => hz (hR (Or.inr h')), fun h' => hz (hR (Or.inl h'))⟩
    -- the name of the only cell which leaves the ball
    obtain ⟨m, hm⟩ : ∃ m, ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ, ix (off U x.1) z = m := by
      by_cases hne : ((closedBall (0 : ℂ) R)ᶜ).Nonempty
      · obtain ⟨w, hw⟩ := hne
        exact ⟨_, fun z hz => ix_conn hE hEW hw hz⟩
      · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hne⟩
    have hF : Bornology.IsBounded (if idx (off U x.1) m ∧ x.1.label m ∈ Sel then (x.2 m).trace else ∅) := by
      split_ifs with h1
      · exact hb m h1.1 h1.2
      · exact Bornology.isBounded_empty
    rw [fillL_trace]
    refine Bornology.IsBounded.closure (((isBounded_closedBall (x := (0 : ℂ)) (r := R)).union hF).subset
      (union_subset (subset_union_left.trans (hR.trans subset_union_left)) (iUnion₂_subset fun n hn => ?_)))
    by_cases e : n = m
    · subst e
      rw [ite_eq_left (show idx (off U x.1) n ∧ x.1.label n ∈ Sel from hn)]
      exact subset_union_right
    · refine ((hx.2 n hn.1 hn.2).2.1.trans (closure_minimal (fun z hz => ?_) isClosed_closedBall)).trans
        subset_union_left
      by_contra h'
      exact e ((mem_cel.1 hz).2.1.symm.trans (hm z h'))

end CriticalFK.P1145
