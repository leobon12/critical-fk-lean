import CriticalFK.P1641Joint

/-! P1641: cells, labels and small whole cells of the copy. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1641
open I01 P557

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem eventually_measurable {X : Type*} [MeasurableSpace X] {p : ℕ → X → Prop} (h : ∀ j, Measurable (p j)) :
    Measurable fun x => ∀ᶠ j in atTop, p j x := by
  simp only [eventually_atTop]
  exact Measurable.exists fun N => Measurable.forall fun j => measurable_const.imp (h j)

theorem finiteCell_record (P : ℕ → ℝ) (ν : Measure Rec) (ω : Ω) (j : ℕ) (a : S12.Address) :
    finitePrimaryCell (copy P ν).primary (record x ω) j a = finitePrimaryCell x.primary ω j a := by
  rw [finiteCell_cellAt, finiteCell_cellAt]
  change place (stageOf x j ω) '' _ = _
  rw [place_stageOf]; rfl

theorem cells_near (hx : IsRawChartExtraction x) : ∀ᵐ e ∂lawOf x, ∀ a ε, 0 < ε → ∀ᶠ j in atTop,
    ∀ z ∈ finitePrimaryCell (rebuilt x).primary e j a, ∃ w ∈ (limitOf e).cell a, dist z w < ε := by
  have h : ∀ᵐ e ∂lawOf x, ∀ a (n : ℕ), ∀ᶠ j in atTop,
      NearB (1 / ((n : ℝ) + 1)) (P591.placesOf (finitePrimaryCell (rebuilt x).primary e j a)) (e.2.1.2.2 a) := by
    refine ae_rebuilt' hx (Measurable.forall fun a => Measurable.forall fun n => eventually_measurable fun j =>
      nearB_measurable _ (finiteCell_places _ _ j a) (places_measurable a)) ?_
    filter_upwards [hx.1.1.1.2.2.2.2.2.2.1] with ω h a n
    filter_upwards [h.1 a _ (Nat.one_div_pos_of_nat (n := n))] with j hj
    rw [show finitePrimaryCell (rebuilt x).primary (record x ω) j a = _ from finiteCell_record _ _ ω j a]
    exact nearB_of hj
  filter_upwards [h, cons_ae hx] with e h hc a ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [h a n] with j hj
  refine near_of hn ?_
  rw [show (limitOf e).cell a = cellOf (e.2.1.2.2 a) from rfl, hc a]
  exact hj

theorem rebuilt_fill (hx : IsRawChartExtraction x) : PrimaryCellsFill (rebuilt x).primary := by
  have h : ∀ᵐ e ∂lawOf x, ∀ i, (ballUnion i).Nonempty → ∃ a, (∃ v, e.2.1.1 a = .inr v) ∧
      (∃ k, (ballUnion i)ᶜ ⊆ ballUnion k ∧ ¬ e.2.1.2.2 a k = true) ∧
      0 < (limitOf e).perimeter a ∧ 0 < (limitOf e).area a ∧ (limitOf e).area a < ⊤ := by
    refine ae_rebuilt' hx (Measurable.forall fun i => measurable_const.imp (Measurable.exists fun a => (exists_node a).and
      ((Measurable.exists fun k => measurable_const.and (place_test (places_measurable a) k).not).and
        ((measurableSet_setOfPred.1 (measurableSet_lt measurable_const (perimeter_measurable a))).and
          ((measurableSet_setOfPred.1 (measurableSet_lt measurable_const (area_measurable a))).and
            (measurableSet_setOfPred.1 (measurableSet_lt (area_measurable a) measurable_const))))))) ?_
    filter_upwards [hx.1.1.1.2.2.2.2.2.2.2.2.2.1] with ω h i hi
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

theorem node_tendsto_measurable (P : ℕ → ℝ) (a : S12.Address) : Measurable fun e : Rec =>
    Tendsto (fun j => finitePrimary (e.1 j).1 (P j) (pairAreaUnit (P j)) a) atTop (𝓝 (e.2.1.1 a)) := by
  have := P661.borel_node.1
  have := P661.borel_node.2
  have hB : BorelSpace (Unit ⊕ S12.PrimaryNode) := inferInstance
  let _ : MetricSpace (Unit ⊕ S12.PrimaryNode) := TopologicalSpace.metrizableSpaceMetric _
  simp only [tendsto_iff_dist_tendsto_zero (α := Unit ⊕ S12.PrimaryNode)]
  exact measurableSet_setOfPred.1 (measurableSet_tendsto (𝓝 (0 : ℝ)) fun j =>
    ((P505.finitePrimary_measurable (P j) (pairAreaUnit (P j)) a).comp (finite_measurable j)).dist
      ((measurable_pi_apply a).comp tree_measurable))

theorem real_tendsto_measurable {f : ℕ → Rec → ℝ} {g : Rec → ℝ} (hf : ∀ j, Measurable (f j)) (hg : Measurable g) :
    Measurable fun e => Tendsto (fun j => f j e) atTop (𝓝 (g e)) := by
  rw [show (fun e => Tendsto (fun j => f j e) atTop (𝓝 (g e))) = fun e => Tendsto (fun j => dist (f j e) (g e)) atTop (𝓝 0) from
    funext fun e => propext tendsto_iff_dist_tendsto_zero]
  exact measurableSet_setOfPred.1 (measurableSet_tendsto (𝓝 (0 : ℝ)) fun j => (hf j).dist hg)

theorem rebuilt_labels (hx : IsRawChartExtraction x) : PrimaryLabels (rebuilt x).primary := by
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
    filter_upwards [hx.1.1.1.2.2.2.2.2.2.2.1, sources_record hx, targets_record hx] with ω h h1 h2 a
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

end CriticalFK.P1641
