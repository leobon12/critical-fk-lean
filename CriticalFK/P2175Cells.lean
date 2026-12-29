import CriticalFK.P2175Core

/-! P2175: places of the cells, mesh, joint clause, cells, labels and small whole cells of the copy, for both kinds
(proofs of `P1641Joint` and `P1641Cells`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2175
open I01 P557 P1641

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem cons_ae (hx : Core x) : ∀ᵐ e ∂lawOf x, Cons e :=
  ae_rebuilt hx cons_um (.of_forall fun ω => cons_record ω)

theorem rebuilt_mesh (hx : Core x) : S12.L7_2_mesh_exact (primaryExperiment (rebuilt x).primary) := by
  have h : ∀ᵐ e ∂lawOf x, ∀ n : ℕ, ∃ A : Finset S12.Address, ∀ a, a ∉ A → (∃ v, e.2.1.1 a = .inr v) →
      SmallB (1 / ((n : ℝ) + 1)) (e.2.1.2.2 a) := by
    refine ae_rebuilt' hx (Measurable.forall fun n => Measurable.exists fun A => Measurable.forall fun a =>
      measurable_const.imp ((exists_node a).imp (smallB_measurable _ (places_measurable a)))) ?_
    filter_upwards [hx.mesh] with ω h n
    obtain ⟨A,hA⟩ := h _ (Nat.one_div_pos_of_nat (n := n))
    exact ⟨A,fun a ha hv => smallB_of (hA a ⟨ha,hv⟩)⟩
  filter_upwards [h, cons_ae hx] with e h hc ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨A,hA⟩ := h n
  refine ⟨A,fun a ha => small_of hn ?_⟩
  rw [show (primaryExperiment (rebuilt x).primary).cell e a = cellOf (e.2.1.2.2 a) from rfl, hc a]
  exact hA a ha.1 ha.2

theorem map_restrict {B : Type*} [MeasurableSpace B] (hx : Core x) {S : Set Rec} (hS : MeasurableSet S)
    {g : Rec → B} (hg : Measurable g) : ((lawOf x).restrict S).map g =
      (x.primary.law.restrict (record x ⁻¹' S)).map (g ∘ record x) := by
  have hΦ := record_aemeasurable hx
  ext s hs
  have hn : NullMeasurableSet (record x ⁻¹' S) x.primary.law := hΦ.nullMeasurableSet_preimage hS
  rw [Measure.map_apply hg hs, Measure.restrict_apply (hg hs), lawOf,
    Measure.map_apply_of_aemeasurable hΦ ((hg hs).inter hS),
    Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable (hΦ.mono_measure Measure.restrict_le_self)) hs,
    Measure.restrict_apply₀' hn]
  rfl

theorem rebuilt_joint (hx : Core x) : S12.L7_2_joint_repaired (primaryExperiment (rebuilt x).primary) := by
  obtain ⟨⟨-,-,-,-,h5⟩,-,-,-,h9⟩ := hx.joint
  have hT := finiteTree_measurable x.primary.scale (lawOf x)
  have hr (j : ℕ) : Measurable ((primaryExperiment (rebuilt x).primary).finiteRead j) := measurable_pi_iff.2 fun n => by
    simp only [P661.finite_read]
    exact (P661.timeRead_measurable _).comp ((measurable_pi_apply _).comp (hT j))
  have ha (j : ℕ) : Measurable fun ω a => S12.scaledTriangleArea (primaryExperiment (rebuilt x).primary) j ω a :=
    measurable_pi_iff.2 fun a => by
      simp only [P661.finite_area]
      exact P661.areaRead_measurable.comp ((measurable_pi_apply a).comp (hT j))
  have hA : Measurable (primaryExperiment (rebuilt x).primary).area := measurable_pi_iff.2 area_measurable
  have hR : Measurable (primaryExperiment (rebuilt x).primary).limitRead := measurable_snd.snd
  refine ⟨⟨hT,tree_measurable,ha,hA,fun k => ?_⟩,hr,hR,survival_measurable _ _,h9⟩
  have hf (j : ℕ) : Measurable (jointRead (rebuilt x).primary k j) := ((h9 k).comp (hT j)).prodMk
    ((measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (ha j)).prodMk
      (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (hr j)))
  have hl : Measurable (limitJoint (rebuilt x).primary k) := ((h9 k).comp tree_measurable).prodMk
    ((measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp hA).prodMk
      (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp hR))
  have hS : MeasurableSet ((primaryExperiment (rebuilt x).primary).survival k) := survival_measurable _ _ k
  have e1 (j : ℕ) := map_restrict hx hS (hf j)
  have e2 := map_restrict hx hS hl
  intro f hfc hfb
  have h := h5 k f hfc hfb
  change Tendsto (fun j => ∫ v, f v ∂((lawOf x).restrict _).map (jointRead (rebuilt x).primary k j)) atTop
    (𝓝 (∫ v, f v ∂((lawOf x).restrict _).map (limitJoint (rebuilt x).primary k)))
  rw [e2, show limitJoint (rebuilt x).primary k ∘ record x = limitJoint x.primary k from funext (limitJoint_record k)]
  simp only [e1, survival_record, show ∀ j, jointRead (rebuilt x).primary k j ∘ record x = jointRead x.primary k j from
    fun j => funext (jointRead_record k j)]
  exact h

theorem cells_near (hx : Core x) : ∀ᵐ e ∂lawOf x, ∀ a ε, 0 < ε → ∀ᶠ j in atTop,
    ∀ z ∈ finitePrimaryCell (rebuilt x).primary e j a, ∃ w ∈ (limitOf e).cell a, dist z w < ε := by
  have h : ∀ᵐ e ∂lawOf x, ∀ a (n : ℕ), ∀ᶠ j in atTop,
      NearB (1 / ((n : ℝ) + 1)) (P591.placesOf (finitePrimaryCell (rebuilt x).primary e j a)) (e.2.1.2.2 a) := by
    refine ae_rebuilt' hx (Measurable.forall fun a => Measurable.forall fun n => eventually_measurable fun j =>
      nearB_measurable _ (finiteCell_places _ _ j a) (places_measurable a)) ?_
    filter_upwards [hx.cells] with ω h a n
    filter_upwards [h.1 a _ (Nat.one_div_pos_of_nat (n := n))] with j hj
    rw [show finitePrimaryCell (rebuilt x).primary (record x ω) j a = _ from finiteCell_record _ _ ω j a]
    exact nearB_of hj
  filter_upwards [h, cons_ae hx] with e h hc a ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [h a n] with j hj
  refine near_of hn ?_
  rw [show (limitOf e).cell a = cellOf (e.2.1.2.2 a) from rfl, hc a]
  exact hj

theorem rebuilt_fill (hx : Core x) : PrimaryCellsFill (rebuilt x).primary := by
  have h : ∀ᵐ e ∂lawOf x, ∀ i, (ballUnion i).Nonempty → ∃ a, (∃ v, e.2.1.1 a = .inr v) ∧
      (∃ k, (ballUnion i)ᶜ ⊆ ballUnion k ∧ ¬ e.2.1.2.2 a k = true) ∧
      0 < (limitOf e).perimeter a ∧ 0 < (limitOf e).area a ∧ (limitOf e).area a < ⊤ := by
    refine ae_rebuilt' hx (Measurable.forall fun i => measurable_const.imp (Measurable.exists fun a => (exists_node a).and
      ((Measurable.exists fun k => measurable_const.and (place_test (places_measurable a) k).not).and
        ((measurableSet_setOfPred.1 (measurableSet_lt measurable_const (perimeter_measurable a))).and
          ((measurableSet_setOfPred.1 (measurableSet_lt measurable_const (area_measurable a))).and
            (measurableSet_setOfPred.1 (measurableSet_lt (area_measurable a) measurable_const))))))) ?_
    filter_upwards [hx.fill] with ω h i hi
    obtain ⟨a,h1,h2,h3⟩ := h _ (P591.ballUnion_open i) hi
    refine ⟨a,h1,?_,by simpa only [perimeter_record, area_record] using h3⟩
    obtain ⟨k,hk,hk'⟩ := P591.exists_ballUnion (P591.ballUnion_open i).isClosed_compl.isCompact
      (isClosed_closure (s := (x.primary.limit ω).cell a)).isOpen_compl (compl_subset_compl.2 h2)
    refine ⟨k,hk,fun h4 => ?_⟩
    obtain ⟨z,hz,hz'⟩ := mem_placesOf.1 (show P591.placesOf ((x.primary.limit ω).cell a) k = true from h4)
    exact hk' hz' (subset_closure hz)
  filter_upwards [h] with e h U hU hU'
  obtain ⟨z,hz⟩ := hU'
  obtain ⟨i,hi,hi'⟩ := exists_small z hU hz
  obtain ⟨a,h1,⟨k,hk,hk'⟩,h3⟩ := h i ⟨z,hi⟩
  refine ⟨a,h1,?_,h3⟩
  change closure (cellOf (e.2.1.2.2 a)) ⊆ U
  rw [(cellOf_isClosed _).closure_eq]
  refine Subset.trans (fun w hw => ?_) hi'
  by_contra hn
  exact hk' (hw k (hk hn))

theorem rebuilt_labels (hx : Core x) : PrimaryLabels (rebuilt x).primary := by
  have hsm (a : S12.Address) : Measurable fun e : Rec => (limitOf e).sources (Encodable.encode a) :=
    (measurable_pi_apply (Encodable.encode a)).comp sources_measurable
  have h : ∀ᵐ e ∂lawOf x, ∀ a,
      Tendsto (fun j => finitePrimarySource (e.1 j).1 a) atTop (𝓝 ((limitOf e).sources (Encodable.encode a))) ∧
      (∀ i, Tendsto (fun j => finitePrimaryTarget (e.1 j).1 a i) atTop (𝓝 ((limitOf e).targets a i))) ∧
      ((∀ v, e.2.1.1 a = .inr v → v.1 = Encodable.encode a) ∧
        ((a = [] ∨ (limitOf e).positive a = true) → 0 < (limitOf e).perimeter a →
          Sum.elim (fun _ : Unit => (limitOf e).sources (Encodable.encode a)) (fun v : S12.PrimaryNode => v.2.2.2.1) (e.2.1.1 a) =
            (limitOf e).sources (Encodable.encode a))) ∧
      Tendsto (fun j => finitePrimary (e.1 j).1 (x.primary.scale j) (pairAreaUnit (x.primary.scale j)) a) atTop (𝓝 (e.2.1.1 a)) := by
    have hel (a : S12.Address) : Measurable fun e : Rec =>
        Sum.elim (fun _ : Unit => (limitOf e).sources (Encodable.encode a)) (fun v : S12.PrimaryNode => v.2.2.2.1) (e.2.1.1 a) := by
      have h1 := node_read (φ := fun v : S12.PrimaryNode => v.2.2.2.1) (by fun_prop) 0 a
      have h2 : Measurable fun e : Rec => if ∃ v, e.2.1.1 a = .inr v then
          Sum.elim (fun _ : Unit => (0 : ℝ)) (fun v : S12.PrimaryNode => v.2.2.2.1) (e.2.1.1 a) else
            (limitOf e).sources (Encodable.encode a) := Measurable.ite (measurableSet_setOfPred.2 (exists_node a)) h1 (hsm a)
      convert h2 using 2 with e
      cases e.2.1.1 a <;> simp
    refine ae_rebuilt' hx (Measurable.forall fun a =>
      (real_tendsto_measurable (fun j => (source_measurable a).comp (finite_measurable j)) (hsm a)).and
      ((Measurable.forall fun i => real_tendsto_measurable (fun j => (target_measurable a i).comp (finite_measurable j))
        (targets_measurable a i)).and
      (((forall_node (measurableSet_setOfPred.1 (measurableSet_eq_fun measurable_fst measurable_const)) a).and
        ((measurable_const.or (measurableSet_setOfPred.1 (measurableSet_eq_fun (positive_measurable a) measurable_const))).imp
          ((measurableSet_setOfPred.1 (measurableSet_lt measurable_const (perimeter_measurable a))).imp
            (measurableSet_setOfPred.1 (measurableSet_eq_fun (hel a) (hsm a)))))).and
      (node_tendsto_measurable x.primary.scale a)))) ?_
    filter_upwards [hx.labels, sources_record hx, targets_record hx] with ω h h1 h2 a
    rw [h1 a]
    simp only [h2]
    refine ⟨(h a).1,(h a).2.1,⟨fun v hv => ((h a).2.2.1 v hv).1,fun hf hp => ?_⟩,(h a).2.2.2⟩
    change Sum.elim _ _ ((x.primary.limit ω).tree a) = _
    cases hv : (x.primary.limit ω).tree a with
    | inl u => rfl
    | inr v => exact ((h a).2.2.1 v hv).2 (fresh_record ((fresh_iff _ a).2 hf)) (by rwa [← perimeter_record])
  filter_upwards [h] with e h a
  refine ⟨(h a).1,(h a).2.1,fun v hv => ⟨(h a).2.2.1.1 v hv,fun hf hp => ?_⟩,(h a).2.2.2⟩
  have h1 := (h a).2.2.1.2 ((fresh_iff e a).1 hf) hp
  rw [show e.2.1.1 a = .inr v from hv] at h1
  exact h1

end CriticalFK.P2175
