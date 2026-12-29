import CriticalFK.P1019Defs
import CriticalFK.P203EnumeratedSigns
import CriticalFK.P203SignedLabels

/-! Infinitely many children of each sign, from the named step
`S43.U6_1a_signs`: a fair sequence takes each value infinitely often. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1019
open S10 P801

theorem fairSequence_tail_null (b : Bool) (N : ℕ) :
    P203.fairSequenceLaw {a : ℕ → Bool | ∀ n, N ≤ n → a n = b} = 0 := by
  have hb : ∀ k : ℕ, P203.fairSequenceLaw {a : ℕ → Bool | ∀ n, N ≤ n → a n = b} ≤
      (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    let s : Finset ℕ := Finset.Ico N (N + k)
    have hr : Measurable (s.restrict : (ℕ → Bool) → (s → Bool)) :=
      measurable_pi_iff.2 fun j => measurable_pi_apply (j : ℕ)
    have he := P203.fairSequenceLaw_finite_singleton s (fun _ => b)
    rw [Measure.map_apply hr (measurableSet_singleton _)] at he
    have hc : s.card = k := by simp [s]
    rw [hc] at he
    rw [← he]
    refine measure_mono fun a ha => ?_
    exact funext fun j => ha j (Finset.mem_Ico.1 j.2).1
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto'
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)) hb)

theorem ae_fairSequence_infinite :
    ∀ᵐ a ∂P203.fairSequenceLaw, ∀ b : Bool, {n | a n = b}.Infinite := by
  have h : ∀ᵐ a ∂P203.fairSequenceLaw, ∀ b : Bool, ∀ N : ℕ,
      ¬ ∀ n, N ≤ n → a n = !b := by
    refine ae_all_iff.2 fun b => ae_all_iff.2 fun N => ?_
    simpa only [ae_iff, not_not] using fairSequence_tail_null (!b) N
  filter_upwards [h] with a ha b
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  by_contra hn
  refine ha b (N + 1) fun n hN => ?_
  have hx : a n ≠ b := fun he => hn ⟨n, he, hN⟩
  exact Bool.eq_not_iff.2 hx

/-- Both values of the label occur at infinitely many indices of the first layer. -/
def RootBothSigns (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  ∀ b : Bool, {i | CellIndex U (P38.rootLayer U c h) i ∧
    (P38.rootLayer U c h).label i = c + (if b then 2 else -2) * heightGap}.Infinite

theorem measurable_rootBothSigns (hF : TwoValuedFamilySpec twoValuedFamily) :
    P38.MeasurableLocalProperty RootBothSigns := by
  intro V
  let A := P202.firstLayer V
  have hA : Measurable A := P202.measurable_firstLayer hF V
  have hl : MeasurableSet {p : Window × ℝ × Fld V | ∀ b : Bool, ∀ N : ℕ, ∃ i : ℕ,
      N < i ∧ CellIndex p.1 (A p) i ∧
        (A p).label i = p.2.1 + (if b then 2 else -2) * heightGap} := by
    simp only [ofPred_forall, ofPred_exists]
    refine MeasurableSet.iInter fun b => MeasurableSet.iInter fun N =>
      MeasurableSet.iUnion fun i => (MeasurableSet.const (N < i)).inter
        (((measurable_fst.prodMk hA) (P202.measurableSet_cellIndex i)).inter
          (measurableSet_eq_fun ((P202.measurable_label_apply i).comp hA)
            (measurable_snd.fst.add_const _)))
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  have hinf : ∀ S : Set ℕ, S.Infinite ↔ ∀ N, ∃ i, N < i ∧ i ∈ S := fun S =>
    ⟨fun hS N => (hS.exists_gt N).imp fun _ hi => ⟨hi.2, hi.1⟩,
      fun hS => Set.infinite_of_forall_exists_gt fun N => (hS N).imp fun _ hi => ⟨hi.2, hi.1⟩⟩
  convert hle.inter hl using 1
  ext p
  by_cases hp : p.1 ≤ V
  · simp only [mem_ofPred_eq, mem_inter_iff, hp, true_and, RootBothSigns, hinf,
      A, P202.firstLayer, P38.rootLayer, ite_true]
  · simp only [mem_ofPred_eq, mem_inter_iff, hp, false_and]

theorem ae_rootBothSigns (hF : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U)
    {c : ℝ} (hfair : S43.FairLabels U c) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), RootBothSigns U c h := by
  have : IsProbabilityMeasure (gffLaw U (fun _ => c)) := P201.gff_prob hU.2 c
  have hT := P203.measurable_hierarchyFuture hF hU.2 c
  have hS := P203.measurable_enumeratedSigns hF U c
  have he := congrArg Measure.snd (P203.enumeratedSigns_joint_law hF hU hfair)
  have : IsProbabilityMeasure ((gffLaw U (fun _ => c)).map (P203.hierarchyFuture U c)) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  rw [Measure.snd_map_prodMk hT, Measure.snd_prod] at he
  swap
  · exact hS
  have ha := ae_fairSequence_infinite
  rw [← he] at ha
  have hm := P38.rootLayer_map hF.1 hU c
  have hlab := ae_of_ae_map (measurable_id.prodMk hm.1).aemeasurable hm.2.2.2.1
  filter_upwards [ae_of_ae_map hS.aemeasurable ha, P203.ae_infinite_root_cells hF hU c,
    hlab] with h hs hi hl b
  refine ((hs b).image (P203.activeCellEnumeration_injective hi).injOn).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  have hact := P203.activeCellEnumeration_active hi n
  exact ⟨hact, (P203.layerSign_iff (hl.2.2.2 _ hact)).1 hn⟩

/-- The both-sign clause of `P801.BoundaryComparison`. -/
theorem bothSigns_of (hF : S43.U6_1a) (hS : S43.U6_1a_signs) : BothSigns := by
  intro U hU c
  filter_upwards [P38.ae_all_node_properties hF.1 (measurable_rootBothSigns hF.1)
    (fun V hV b => ae_rootBothSigns hF hV (hS V (Or.inl hV) b)) hU c] with h hh s hs σ hσ
  have hs' := (P38.s43_activeNode U c h s).1 hs
  have hb := hh s hs' (decide (σ = 1))
  refine hb.mono fun i hi => ?_
  constructor
  · exact (P38.s43_activeNode U c h (i :: s)).2 ⟨hs', hi.1⟩
  · simp only [P38.s43_nodeState]
    refine hi.2.trans ?_
    rcases hσ with rfl | rfl <;> norm_num

end CriticalFK.P1019
