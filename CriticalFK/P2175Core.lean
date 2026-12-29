import CriticalFK.P1641Main
import CriticalFK.P1651Point
import CriticalFK.P534Placed

/-! P2175: the clauses which surfaces of random size and of exact size have in common (`Core`). P1641 proves for random sizes that the record
of an extraction (in the standard Borel space `P1641.Rec`) is an extraction again. The proofs read the common clauses only; here are the coding
clause and the encoding clause for both kinds (proofs of `P1641Tree`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2175
open I01 P557 P1641

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- The common clauses of `IsRawChartExtraction` and `IsUnitChartExtraction`. -/
structure Core (x : RawSurfaceData Ω) : Prop where
  scale : Tendsto x.primary.scale atTop atTop
  fin : ∀ j, Measurable (x.primary.finite j)
  code : S12.D7_1 (primaryExperiment x.primary)
  enc : S12.L7_2_encoding_repaired (primaryExperiment x.primary)
  mesh : S12.L7_2_mesh_exact (primaryExperiment x.primary)
  joint : S12.L7_2_joint_repaired (primaryExperiment x.primary)
  cells : PrimaryCellComparison x.primary
  labels : PrimaryLabels x.primary
  expl : ExplorationMesh x.primary
  fill : PrimaryCellsFill x.primary
  req : PrimaryRequests x.primary
  obs : PrimaryObservationCauchy x.primary
  mos : HasMosaicLimits x.primary
  sphere : Measurable x.sphere
  height : Measurable x.height
  sphere_ac : x.primary.law.map x.sphere ≪ S09.sphereMarkedLaw
  spatial : ∀ᵐ ω ∂x.primary.law, x.SpatialComparison ω
  charts : HasMeasurableCharts x.primary
  neutral : IsNeutralEmbedding x
  input : AEMeasurable (surfaceInput x) x.primary.law

theorem core_of {κ : SurfaceKind} (hx : IsSurface κ x) : Core x := by
  have hi := (P589.SurfaceInputMeasurable_of κ Ω x hx).2
  cases κ with
  | free =>
    obtain ⟨⟨⟨⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩,b⟩,c1,c2,c3,-,c5⟩,d1,d2,-⟩ := hx
    refine ⟨a1,fun j => (a2 j).2.1,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,b,c1,c2,?_,c5,d1,d2,hi⟩
    have h1 : pairContinuumClass.map Prod.fst ≪ S09.sphereMarkedLaw :=
      Measure.quasiMeasurePreserving_fst.absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
    have h2 := (c3.map measurable_fst).trans h1
    rwa [Measure.map_map measurable_fst (c1.prodMk c2)] at h2
  | unit n =>
    obtain ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩,b,c1,c2,-,c3,-,c5,d1,d2,-⟩ := hx
    refine ⟨?_,fun j => (a2 j).1,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,b,c1,c2,
      c3.trans Measure.restrict_le_self.absolutelyContinuous,c5,d1,d2,hi⟩
    rw [a1]
    exact P534.unitScale_tendsto.comp a0

theorem record_aemeasurable (hx : Core x) : AEMeasurable (record x) x.primary.law := by
  have h1 : Measurable fun ω => fun j => stageOf x j ω := measurable_pi_iff.2 fun j =>
    (hx.fin j).prodMk ((hx.charts j).1.prodMk (hx.charts j).2)
  exact h1.aemeasurable.prodMk (hx.input.prodMk hx.joint.2.2.1.aemeasurable)

theorem prob (hx : Core x) : IsProbabilityMeasure x.primary.law := hx.code.1

theorem lawOf_prob (hx : Core x) : IsProbabilityMeasure (lawOf x) := by
  have := prob hx
  exact (Measure.isProbabilityMeasure_map_iff (record_aemeasurable hx)).2 this

theorem ae_rebuilt (hx : Core x) {P : Rec → Prop} (hP : LQGMetric.UMeasurableSet {v | P v})
    (h : ∀ᵐ ω ∂x.primary.law, P (record x ω)) : ∀ᵐ e ∂lawOf x, P e := by
  have := prob hx
  exact transfer (record_aemeasurable hx) hP h

theorem ae_rebuilt' (hx : Core x) {P : Rec → Prop} (hP : Measurable P)
    (h : ∀ᵐ ω ∂x.primary.law, P (record x ω)) : ∀ᵐ e ∂lawOf x, P e :=
  ae_rebuilt hx (.of_measurableSet (measurableSet_setOfPred.2 hP)) h

theorem sources_record (hx : Core x) : ∀ᵐ ω ∂x.primary.law, ∀ a : S12.Address,
    (limitOf (record x ω)).sources (Encodable.encode a) = (x.primary.limit ω).sources (Encodable.encode a) := by
  filter_upwards [hx.labels] with ω h a
  change limsup (fun j => finitePrimarySource (x.primary.finite j ω) (addressAt (Encodable.encode a))) atTop = _
  rw [addressAt_encode]
  exact (h a).1.limsup_eq

theorem targets_record (hx : Core x) : ∀ᵐ ω ∂x.primary.law, ∀ a i,
    (limitOf (record x ω)).targets a i = (x.primary.limit ω).targets a i := by
  filter_upwards [hx.labels] with ω h a i
  exact ((h a).2.1 i).limsup_eq

theorem rebuilt_D7_1 (hx : Core x) : S12.D7_1 (primaryExperiment (rebuilt x).primary) := by
  obtain ⟨-,h2,h3,-,h5,h6⟩ := hx.code
  have hp := lawOf_prob hx
  refine ⟨hp,tree_measurable,?_,fun _ _ => ⟨tree_measurable,rfl⟩,?_,?_⟩
  · refine ae_rebuilt' hx (P := fun e => (∃ root, e.2.1.1 [] = .inr root) ∧ 0 < (limitOf e).perimeter [] ∧
      ∀ a node, e.2.1.1 a = .inr node → node.1 = Encodable.encode a ∧ node.2.2.2.2.2.1 = (limitOf e).area a) ?_ ?_
    · refine (exists_node []).and ((measurableSet_setOfPred.1 (measurableSet_lt measurable_const (perimeter_measurable []))).and
        (Measurable.forall fun a => ?_))
      have e : (fun e : Rec => ∀ node, e.2.1.1 a = .inr node → node.1 = Encodable.encode a ∧
          node.2.2.2.2.2.1 = (limitOf e).area a) = fun e => ∀ node, e.2.1.1 a = .inr node → node.1 = Encodable.encode a := by
        funext e
        refine propext (forall_congr' fun v => imp_congr_right fun hv => ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩)
        rw [area_eq]
        change _ = Sum.elim _ _ (e.2.1.1 a)
        rw [hv]; rfl
      rw [e]
      exact forall_node (measurableSet_setOfPred.1 (measurableSet_eq_fun measurable_fst measurable_const)) a
    · filter_upwards [h3] with ω h
      refine ⟨h.1,by rw [perimeter_record]; exact h.2.1,fun a v hv => ?_⟩
      rw [area_record]
      exact h.2.2 a v hv
  · refine (ae_rebuilt' hx (P := fun e => S12.PrefixClosed e.2.1.1) ?_ (h5.mono fun ω h => h.1)).mono fun e h => ⟨h,fun a => rfl⟩
    exact Measurable.forall fun a => Measurable.forall fun j => (exists_node (a ++ [j])).imp (exists_node a)
  · intro a A hA hf B hB
    obtain ⟨V,hV,rfl⟩ := hA
    have hm : Measurable (P599.pastRead (rebuilt x).primary a) := by
      have := past_le x.primary.scale (lawOf x) a
      rw [primaryPast, ← measurable_iff_comap_le] at this
      exact this
    -- the past of the copy is a function of the past of x
    let g : (ℕ → Unit ⊕ S12.PrimaryNode) × ℝ × Bool × Option (ℝ × ℝ) →
        (ℕ → Unit ⊕ S12.PrimaryNode) × ℝ × Bool × Option (ℝ × ℝ) := fun t => (t.1,t.2.1,t.2.2.1,some (0,1))
    have hg : Measurable g := measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk measurable_const))
    have hr (ω : Ω) : P599.pastRead (rebuilt x).primary a (record x ω) = g (P599.pastRead x.primary a ω) := by
      refine Prod.ext rfl (Prod.ext (perimeter_record ω a) (Prod.ext (positive_record ω a) rfl))
    let A : Set Rec := P599.pastRead (rebuilt x).primary a ⁻¹' V
    let A' : Set Ω := P599.pastRead x.primary a ⁻¹' (g ⁻¹' V)
    have hAA : record x ⁻¹' A = A' := by
      ext ω
      change P599.pastRead (rebuilt x).primary a (record x ω) ∈ V ↔ _
      rw [hr]; rfl
    have hfr : ∀ ω ∈ A', S12.FreshBirth (primaryExperiment x.primary) ω a ∧ 0 < (primaryExperiment x.primary).perimeter ω a :=
      fun ω hω => by
        rw [← hAA] at hω
        have h := hf _ hω
        exact ⟨fresh_record h.1,h.2.trans_eq (perimeter_record ω a)⟩
    have hval := h6 a A' ⟨_,hg hV,rfl⟩ hfr B hB
    have hsrc : A ∩ {e | ∃ u ∈ B, (primaryExperiment (rebuilt x).primary).source e a = some u} =
        A ∩ {e | (limitOf e).sources (Encodable.encode a) ∈ B} := by
      ext e
      refine and_congr_right fun he => ?_
      have h7 := hf e he
      have h8 : (primaryExperiment (rebuilt x).primary).source e a = some ((limitOf e).sources (Encodable.encode a)) := by
        change (if (limitOf e).fresh a then S12.sourceFraction _ _ _ else none) = _
        exact (ite_eq_left h7.1).trans (ite_eq_left h7.2)
      change (∃ u ∈ B, (primaryExperiment (rebuilt x).primary).source e a = some u) ↔ _
      rw [h8]; simp
    have hsrc' : A' ∩ {ω | ∃ u ∈ B, (primaryExperiment x.primary).source ω a = some u} =
        A' ∩ {ω | (x.primary.limit ω).sources (Encodable.encode a) ∈ B} := by
      ext ω
      refine and_congr_right fun he => ?_
      have h7 := hfr ω he
      have h8 : (primaryExperiment x.primary).source ω a = some ((x.primary.limit ω).sources (Encodable.encode a)) := by
        change (if (x.primary.limit ω).fresh a then S12.sourceFraction _ _ _ else none) = _
        exact (ite_eq_left h7.1).trans (ite_eq_left h7.2)
      change (∃ u ∈ B, (primaryExperiment x.primary).source ω a = some u) ↔ _
      rw [h8]; simp
    have hΦ := record_aemeasurable hx
    change lawOf x (A ∩ _) = lawOf x A * _
    have hS : MeasurableSet {e : Rec | (limitOf e).sources (Encodable.encode a) ∈ B} :=
      ((measurable_pi_apply (Encodable.encode a)).comp sources_measurable) hB
    rw [hsrc, lawOf, Measure.map_apply_of_aemeasurable hΦ ((hm hV).inter hS),
      Measure.map_apply_of_aemeasurable hΦ (hm hV), hAA]
    change _ = x.primary.law A' * _ at hval
    rw [← hval, hsrc', preimage_inter, hAA]
    refine measure_congr ?_
    filter_upwards [sources_record hx] with ω h
    refine propext (and_congr_right fun _ => ?_)
    change (limitOf (record x ω)).sources (Encodable.encode a) ∈ B ↔ _
    rw [h a]; rfl

theorem rebuilt_encoding (hx : Core x) :
    S12.L7_2_encoding_repaired (primaryExperiment (rebuilt x).primary) := by
  refine ⟨?_,fun _ _ _ _ => GMCTilings.stepPath 1 fun _ => 0,measurable_const,Eventually.of_forall fun _ _ _ _ _ => rfl⟩
  have h : ∀ᵐ e ∂lawOf x, ∀ a, (∃ v, e.2.1.1 a = .inr v) → (a = [] ∨ (limitOf e).positive a = true) →
      0 < (limitOf e).perimeter a → (∀ n, (limitOf e).targets a n ∈ Ioo (0 : ℝ) 1) ∧
        ∀ u v : ℚ, 0 ≤ (u : ℝ) → (u : ℝ) < v → (v : ℝ) ≤ 1 → ∃ n, (limitOf e).targets a n ∈ Ioo (u : ℝ) v := by
    have ht : ∀ a n (u v : ℝ), Measurable fun e : Rec => (limitOf e).targets a n ∈ Ioo u v := fun a n u v =>
      measurableSet_setOfPred.1 (targets_measurable a n measurableSet_Ioo)
    refine ae_rebuilt' hx (Measurable.forall fun a => (exists_node a).imp ((measurable_const.or
      (measurableSet_setOfPred.1 (measurableSet_eq_fun (positive_measurable a) measurable_const))).imp
        ((measurableSet_setOfPred.1 (measurableSet_lt measurable_const (perimeter_measurable a))).imp
          ((Measurable.forall fun n => ht a n 0 1).and (Measurable.forall fun u => Measurable.forall fun v =>
            measurable_const.imp (measurable_const.imp (measurable_const.imp (Measurable.exists fun n => ht a n u v)))))))) ?_
    filter_upwards [hx.enc.1, targets_record hx] with ω h1 h2 a hn hf hpos
    have ha : a ∈ S12.activeCallers (primaryExperiment x.primary) ω :=
      ⟨hn,fresh_record ((fresh_iff _ a).2 hf),by rw [perimeter_record] at hpos; exact hpos⟩
    simp only [h2]
    exact ⟨fun n => (h1.1.1 a ha n).2,fun u v hu huv hv => h1.1.2 a ha u v hu huv hv⟩
  filter_upwards [h] with e h
  have h' : ∀ a ∈ S12.activeCallers (primaryExperiment (rebuilt x).primary) e, _ := fun a ha =>
    h a ha.1 ((fresh_iff e a).1 ha.2.1) ha.2.2
  refine ⟨⟨fun a ha n => ⟨mem_univ _,(h' a ha).1 n⟩,fun a ha u v hu huv hv => ?_⟩,fun a _ => ?_⟩
  · obtain ⟨u',h1,h2⟩ := exists_rat_btwn huv
    obtain ⟨v',h3,h4⟩ := exists_rat_btwn h2
    obtain ⟨n,hn⟩ := (h' a ha).2 u' v' (hu.trans h1.le) h3 (h4.le.trans hv)
    exact ⟨n,h1.trans hn.1,hn.2.trans h4⟩
  · change volume (Ioo (0 : ℝ) 1 \ univ) = 0
    simp


end CriticalFK.P2175
