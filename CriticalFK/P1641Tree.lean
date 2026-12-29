import CriticalFK.P1641Hits
import CriticalFK.P661Survival
import CriticalFK.P599Pull

/-! P1641: coordinates of the rebuilt extraction which are functions of the tree and of the finite labels; the coding
clause D7.1 and the encoding clause of the copy. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1641
open I01 P557

theorem tree_measurable : Measurable fun e : Rec => e.2.1.1 := measurable_snd.fst.fst

theorem node_read {B : Type*} [MeasurableSpace B] {φ : S12.PrimaryNode → B} (hφ : Measurable φ) (b : B) (a : S12.Address) :
    Measurable fun e : Rec => Sum.elim (fun _ : Unit => b) φ (e.2.1.1 a) :=
  (measurable_const.sumElim hφ).comp ((measurable_pi_apply a).comp tree_measurable)

/-- For the node at a, if there is one. -/
theorem forall_node {q : S12.PrimaryNode → Prop} (hq : Measurable q) (a : S12.Address) :
    Measurable fun e : Rec => ∀ v, e.2.1.1 a = .inr v → q v := by
  convert node_read hq True a using 2 with e
  cases e.2.1.1 a <;> simp

theorem exists_node (a : S12.Address) : Measurable fun e : Rec => ∃ v, e.2.1.1 a = .inr v := by
  convert node_read (φ := fun _ => True) measurable_const False a using 2 with e
  cases e.2.1.1 a <;> simp

theorem perimeter_eq (z : PrimaryLimit) (a : S12.Address) : z.perimeter a =
    Sum.elim (fun _ : Unit => 0) (fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1 0 0 + v.2.2.2.2.2.2.1 0 1) (z.tree a) := by
  unfold PrimaryLimit.perimeter PrimaryLimit.node
  cases z.tree a <;> rfl

theorem area_eq (z : PrimaryLimit) (a : S12.Address) : z.area a =
    Sum.elim (fun _ : Unit => 0) (fun v : S12.PrimaryNode => v.2.2.2.2.2.1) (z.tree a) := by
  unfold PrimaryLimit.area PrimaryLimit.node
  cases z.tree a <;> rfl

theorem positive_eq (z : PrimaryLimit) (a : S12.Address) : z.positive a =
    Sum.elim (fun _ : Unit => false) (fun v : S12.PrimaryNode => v.2.1) (z.tree a) := by
  unfold PrimaryLimit.positive PrimaryLimit.node
  cases z.tree a <;> rfl

theorem perimeter_measurable (a : S12.Address) : Measurable fun e : Rec => (limitOf e).perimeter a := by
  simp only [perimeter_eq]
  have h : Measurable fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1 := by fun_prop
  exact node_read (((P661.coord_measurable 0 0).comp h).add ((P661.coord_measurable 0 1).comp h)) 0 a

theorem area_measurable (a : S12.Address) : Measurable fun e : Rec => (limitOf e).area a := by
  simp only [area_eq]
  exact node_read (by fun_prop) 0 a

theorem positive_measurable (a : S12.Address) : Measurable fun e : Rec => (limitOf e).positive a := by
  simp only [positive_eq]
  exact node_read (by fun_prop) false a

/-! Labels of the finite maps. -/

theorem seeds_measurable : Measurable fun z : PalmSample => z.2.1.2 :=
  P191.measurable_sigma_out _ fun _ => measurable_fst.snd

theorem label_measurable {f : Seeds → S12.Address → ℝ} (hf : ∀ k, Measurable fun u => f u k) {g : PalmSample → S12.Address}
    (hg : Measurable g) : Measurable fun z : PalmSample => f z.2.1.2 (g z) := by
  have : MeasurableSingletonClass S12.Address := ⟨fun _ => trivial⟩
  exact P505.measurable_varying (f := fun (z : PalmSample) k => f z.2.1.2 k) (fun k => (hf k).comp seeds_measurable) hg

theorem source_measurable (a : S12.Address) : Measurable fun z => finitePrimarySource z a :=
  label_measurable (f := sourceSeed) (fun _ => measurable_pi_apply _) (P1157.two_callers a [] fun _ M
    (o : Option (FanCaller (ST1.representative M))) _ => (((o.map fun c => c.disk.key).getD (2 :: a)) : S12.Address))

theorem target_measurable (a : S12.Address) (i : ℕ) : Measurable fun z => finitePrimaryTarget z a i :=
  label_measurable (f := fun u k => targetSeed u k i) (fun _ => measurable_pi_apply _) (P1157.two_callers a [] fun _ M
    (o : Option (FanCaller (ST1.representative M))) _ => (((o.map (·.poolKey)).getD (2 :: a)) : S12.Address))

theorem finite_measurable (j : ℕ) : Measurable fun e : Rec => (e.1 j).1 := (stage_measurable j).fst

theorem sources_measurable : Measurable fun e : Rec => (limitOf e).sources :=
  measurable_pi_iff.2 fun _ => Measurable.limsup fun j => (source_measurable _).comp (finite_measurable j)

theorem targets_measurable (a : S12.Address) (i : ℕ) : Measurable fun e : Rec => (limitOf e).targets a i :=
  Measurable.limsup fun j => (target_measurable a i).comp (finite_measurable j)

theorem addressAt_encode (a : S12.Address) : addressAt (Encodable.encode a) = a := by simp [addressAt]

/-! Freshness of the copy. -/

theorem fresh_iff (e : Rec) (a : S12.Address) : (limitOf e).fresh a ↔ a = [] ∨ (limitOf e).positive a = true := by
  have h : S11.inheritedTargets id ((limitOf e).inherited a) ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨(1/2 : ℝ), show id (0:ℝ) < id (1/2) ∧ id (1/2) < id (1:ℝ) from ⟨by norm_num,by norm_num⟩⟩
  unfold PrimaryLimit.fresh
  simp only [h, or_false]

theorem past_le (P : ℕ → ℝ) (ν : Measure Rec) (a : S12.Address) :
    primaryPast (copy P ν).primary a ≤ (inferInstance : MeasurableSpace Rec) := by
  rw [primaryPast, ← measurable_iff_comap_le]
  refine Measurable.prodMk (measurable_pi_iff.2 fun j => ?_)
    ((perimeter_measurable a).prodMk ((positive_measurable a).prodMk measurable_const))
  by_cases h : j < a.length
  · simp only [h, ite_true]
    exact (measurable_pi_apply _).comp tree_measurable
  · simp only [h, ite_false]
    exact measurable_const

section
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- The law of the record. -/
def lawOf (x : RawSurfaceData Ω) : Measure Rec := x.primary.law.map (record x)
/-- The extraction on the record space. -/
def rebuilt (x : RawSurfaceData Ω) : RawSurfaceData Rec := copy x.primary.scale (lawOf x)

theorem prob (hx : IsRawChartExtraction x) : IsProbabilityMeasure x.primary.law := hx.1.1.1.2.2.1.1

theorem lawOf_prob (hx : IsRawChartExtraction x) : IsProbabilityMeasure (lawOf x) := by
  have := prob hx
  exact (Measure.isProbabilityMeasure_map_iff (record_aemeasurable hx)).2 this

theorem ae_rebuilt (hx : IsRawChartExtraction x) {P : Rec → Prop} (hP : LQGMetric.UMeasurableSet {v | P v})
    (h : ∀ᵐ ω ∂x.primary.law, P (record x ω)) : ∀ᵐ e ∂lawOf x, P e := by
  have := prob hx
  exact transfer (record_aemeasurable hx) hP h

theorem ae_rebuilt' (hx : IsRawChartExtraction x) {P : Rec → Prop} (hP : Measurable P)
    (h : ∀ᵐ ω ∂x.primary.law, P (record x ω)) : ∀ᵐ e ∂lawOf x, P e :=
  ae_rebuilt hx (.of_measurableSet (measurableSet_setOfPred.2 hP)) h

theorem perimeter_record (ω : Ω) (a : S12.Address) : (limitOf (record x ω)).perimeter a = (x.primary.limit ω).perimeter a := by
  rw [perimeter_eq, perimeter_eq]; rfl
theorem positive_record (ω : Ω) (a : S12.Address) : (limitOf (record x ω)).positive a = (x.primary.limit ω).positive a := by
  rw [positive_eq, positive_eq]; rfl
theorem area_record (ω : Ω) (a : S12.Address) : (limitOf (record x ω)).area a = (x.primary.limit ω).area a := by
  rw [area_eq, area_eq]; rfl

theorem fresh_record {ω : Ω} {a : S12.Address} (h : (limitOf (record x ω)).fresh a) : (x.primary.limit ω).fresh a := by
  rcases (fresh_iff _ a).1 h with h | h
  · exact .inl h
  · exact .inr (.inl (by rw [← positive_record]; exact h))

theorem sources_record (hx : IsRawChartExtraction x) : ∀ᵐ ω ∂x.primary.law, ∀ a : S12.Address,
    (limitOf (record x ω)).sources (Encodable.encode a) = (x.primary.limit ω).sources (Encodable.encode a) := by
  filter_upwards [hx.1.1.1.2.2.2.2.2.2.2.1] with ω h a
  change limsup (fun j => finitePrimarySource (x.primary.finite j ω) (addressAt (Encodable.encode a))) atTop = _
  rw [addressAt_encode]
  exact (h a).1.limsup_eq

theorem targets_record (hx : IsRawChartExtraction x) : ∀ᵐ ω ∂x.primary.law, ∀ a i,
    (limitOf (record x ω)).targets a i = (x.primary.limit ω).targets a i := by
  filter_upwards [hx.1.1.1.2.2.2.2.2.2.2.1] with ω h a i
  exact ((h a).2.1 i).limsup_eq

theorem rebuilt_D7_1 (hx : IsRawChartExtraction x) : S12.D7_1 (primaryExperiment (rebuilt x).primary) := by
  obtain ⟨-,h2,h3,-,h5,h6⟩ := hx.1.1.1.2.2.1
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

theorem rebuilt_encoding (hx : IsRawChartExtraction x) :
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
    filter_upwards [hx.1.1.1.2.2.2.1.1, targets_record hx] with ω h1 h2 a hn hf hpos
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

end
end CriticalFK.P1641
