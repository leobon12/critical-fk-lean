import CriticalFK.P590Tight
import CriticalFK.P968

/-! P590: the stable limits of `P968` for both kinds of extractions (same proofs, `Hyp` in the place of the
free extraction). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical unitInterval BoundedContinuousFunction
namespace CriticalFK.P590
open I01 P968

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders}

/-- Every chart is realized from some size on, or never again. -/
def Settles (p : PrimaryData Ω) : Prop := ∀ c bound, ∀ᵐ z ∂p.law.prod mosaicMarkLaw,
  (∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound j) ∨ (∀ᶠ j in atTop, z ∉ finiteChartEvent p c bound j)

theorem event_null (hp : Hyp p) (c : FiniteChartCode) (bound j : ℕ) :
    NullMeasurableSet (finiteChartEvent p c bound j) (p.law.prod mosaicMarkLaw) :=
  (P1115.event_measurable p c bound j (hp.meas j)).nullMeasurableSet

theorem listEvent_null (hp : Hyp p)
    (c : FiniteChartCode) (l : List ℕ) (j : ℕ) :
    NullMeasurableSet (listEvent p c l j) (p.law.prod seedsLaw) := by
  have : IsProbabilityMeasure p.law := hp.prob
  exact (event_null hp c l.sum j).preimage (withList_quasi p.law l)

theorem localJoint_measurable (hp : Hyp p) (hF : F.Borel) (i : FiniteChartCode × List ℕ) (j : ℕ) :
    Measurable (localJoint p F i j) :=
  Measurable.ite (measurableSet_toMeasurable _ _)
    ((joint_measurable hp hF i.1 j).comp (withList_measurable i.2)) measurable_const

theorem localJoint_tight (ht : ∀ c bound, IsTightMeasureSet (range (finiteChartJoint p F c bound)))
    (hp : Hyp p) (hF : F.Borel) (i : FiniteChartCode × List ℕ) :
    IsTightMeasureSet (range fun j => (p.law.prod seedsLaw).map (localJoint p F i j)) := by
  have : IsProbabilityMeasure p.law := hp.prob
  obtain ⟨c, l⟩ := i
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, hb⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (ht c l.sum)) ε hε
  refine ⟨insert (Classical.arbitrary (BlockJoint c)) K, hK.insert _, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hKm := hK.isClosed.measurableSet
  have hJ := joint_measurable hp hF c j
  refine le_trans ?_ (hb _ ⟨j, rfl⟩)
  change (p.law.prod seedsLaw).map (localJoint p F (c, l) j) _ ≤
    ((p.law.prod mosaicMarkLaw).restrict (finiteChartEvent p c l.sum j)).map
      (finiteJointAt p F c j) Kᶜ
  rw [Measure.map_apply (localJoint_measurable hp hF (c, l) j)
    (hK.insert _).isClosed.measurableSet.compl, Measure.map_apply hJ hKm.compl,
    Measure.restrict_apply (hJ hKm.compl)]
  have hsub : localJoint p F (c, l) j ⁻¹' (insert (Classical.arbitrary (BlockJoint c)) K)ᶜ ⊆
      eventVersion p c l j ∩ withList l ⁻¹' (finiteJointAt p F c j ⁻¹' Kᶜ) := by
    intro y hy
    by_cases h : y ∈ eventVersion p c l j
    · refine ⟨h, fun hk => hy (Or.inr ?_)⟩
      simpa only [localJoint, h, ite_true] using hk
    · exact absurd (Or.inl (by simp only [localJoint, h, ite_false])) hy
  refine (measure_mono hsub).trans ?_
  have hn := listEvent_null hp c l j
  have hae : (eventVersion p c l j ∩ withList l ⁻¹' (finiteJointAt p F c j ⁻¹' Kᶜ) : Set _)
      =ᵐ[p.law.prod seedsLaw] (listEvent p c l j ∩ withList l ⁻¹' (finiteJointAt p F c j ⁻¹' Kᶜ) :
        Set _) := hn.toMeasurable_ae_eq.inter (ae_eq_refl _)
  rw [measure_congr hae, inter_comm (finiteJointAt p F c j ⁻¹' Kᶜ)]
  have hS : NullMeasurableSet (finiteChartEvent p c l.sum j ∩ finiteJointAt p F c j ⁻¹' Kᶜ)
      (p.law.prod mosaicMarkLaw) := (event_null hp c l.sum j).inter (hJ hKm.compl).nullMeasurableSet
  have hle : (p.law.prod seedsLaw).map (withList l) ≤ p.law.prod mosaicMarkLaw := by
    rw [withList_law]; exact Measure.restrict_le_self
  calc (p.law.prod seedsLaw) (withList l ⁻¹' (finiteChartEvent p c l.sum j ∩
        finiteJointAt p F c j ⁻¹' Kᶜ))
      = (p.law.prod seedsLaw).map (withList l) (finiteChartEvent p c l.sum j ∩
        finiteJointAt p F c j ⁻¹' Kᶜ) :=
        (Measure.map_apply₀ (withList_measurable l).aemeasurable
          (hS.mono_ac hle.absolutelyContinuous)).symm
    _ ≤ _ := hle _

/-- One subsequence and one kernel for every chart and every rank list. -/
theorem local_limits (ht : ∀ c bound, IsTightMeasureSet (range (finiteChartJoint p F c bound)))
    (hp : Hyp p) (hF : F.Borel) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ i : FiniteChartCode × List ℕ,
      ∃ K : (Ω × Seeds) × I → BlockJoint i.1, Measurable K ∧
        StableTo (p.law.prod seedsLaw) (fun j => localJoint p F i (r j)) K := by
  have : IsProbabilityMeasure p.law := hp.prob
  exact stable_diagonal (fun i => localJoint p F i) (localJoint_measurable hp hF)
    (localJoint_tight ht hp hF)

theorem settled_null (hp : Hyp p)
    (r : ℕ → ℕ) (c : FiniteChartCode) (bound : ℕ) :
    NullMeasurableSet (settled p r c bound) (p.law.prod mosaicMarkLaw) := by
  have e : settled p r c bound = ⋃ N : ℕ, ⋂ j : ℕ, ⋂ _ : N ≤ j, finiteChartEvent p c bound (r j) := by
    ext z; simp [settled, eventually_atTop]
  rw [e]
  exact NullMeasurableSet.iUnion fun N => NullMeasurableSet.iInter fun j =>
    NullMeasurableSet.iInter fun _ => event_null hp c bound (r j)

/-- Convergence for one chart and one rank list, with the true tree in the limit. -/
theorem list_limit (hcode : Settles p) (hp : Hyp p) (hF : F.Borel) {r : ℕ → ℕ} (hr : StrictMono r)
    (c : FiniteChartCode) (bound : ℕ) {l : List ℕ} (hl : ∀ i ∈ l, i ≤ bound)
    {K : (Ω × Seeds) × I → BlockJoint c} (hK : Measurable K)
    (hst : StableTo (p.law.prod seedsLaw) (fun j => localJoint p F (c, l) (r j)) K)
    {H : Set (Ω × MosaicMarks)} (hH : MeasurableSet H) (f : BlockJoint c →ᵇ ℝ) :
    Tendsto (fun j => ∫ y in withList l ⁻¹' (finiteChartEvent p c bound (r j) ∩ H),
        f (finiteJointAt p F c (r j) (withList l y)) ∂(p.law.prod seedsLaw)) atTop
      (𝓝 (∫ w in Prod.fst ⁻¹' (withList l ⁻¹' (settled p r c bound ∩ H)),
        f ((p.limit w.1.1).tree, (K w).2) ∂((p.law.prod seedsLaw).prod (volume : Measure I)))) := by
  have : IsProbabilityMeasure p.law := hp.prob
  have hm (j) := localJoint_measurable hp hF (c, l) (r j)
  have hq := withList_quasi p.law l
  have hT := (settled_null hp r c bound).preimage hq
  have hver (j) : (eventVersion p c l j : Set _) =ᵐ[p.law.prod seedsLaw]
      (withList l ⁻¹' finiteChartEvent p c bound j : Set _) := by
    rw [listEvent_eq p c hl]; exact (listEvent_null hp c l j).toMeasurable_ae_eq
  have hall : ∀ᵐ y ∂(p.law.prod seedsLaw), ∀ j,
      (y ∈ eventVersion p c l j ↔ withList l y ∈ finiteChartEvent p c bound j) :=
    ae_all_iff.2 fun j => (hver j).mem_iff
  have hset : ∀ᵐ y ∂(p.law.prod seedsLaw), ∀ᶠ j in atTop,
      (y ∈ eventVersion p c l (r j) ↔ y ∈ withList l ⁻¹' settled p r c bound) := by
    filter_upwards [hall, hq.ae (hcode c bound)] with y hy hz
    rcases hz with hz | hz
    · have h1 := hr.tendsto_atTop.eventually hz
      filter_upwards [h1] with j hj
      exact iff_of_true ((hy (r j)).2 hj) h1
    · have h1 := hr.tendsto_atTop.eventually hz
      filter_upwards [h1] with j hj
      refine iff_of_false (fun h => hj ((hy (r j)).1 h)) fun h => ?_
      obtain ⟨k, hk, hk'⟩ := (Eventually.and h h1).exists
      exact hk' hk
  have hA : MeasurableSet (withList l ⁻¹' H) := withList_measurable l hH
  have hTm (j) : MeasurableSet (eventVersion p c l j) := measurableSet_toMeasurable _ _
  have h1 := hst.on_events hm (fun j => (hTm (r j)).nullMeasurableSet) hT hA.nullMeasurableSet hset f
  have htree : ∀ᵐ w ∂((p.law.prod seedsLaw).prod (volume : Measure I)),
      w.1 ∈ withList l ⁻¹' settled p r c bound → (K w).1 = (p.limit w.1.1).tree := by
    have hY : Measurable fun y : Ω × Seeds => (p.limit y.1).tree :=
      hp.tree.comp measurable_fst
    refine hst.coordinate hm hK (joint_fst_continuous c) hY hT ?_
    have hlab := (Measure.quasiMeasurePreserving_fst (μ := p.law) (ν := seedsLaw)).ae
      hp.labels
    filter_upwards [hset, hlab] with y hy hlim hyT
    have h2 : Tendsto (fun j => finitePrimary (p.finite j y.1) (p.scale j)
        (pairAreaUnit (p.scale j))) atTop (𝓝 (p.limit y.1).tree) :=
      tendsto_pi_nhds.2 fun a => (hlim a).2.2.2
    refine (h2.comp hr.tendsto_atTop).congr' ?_
    filter_upwards [hy] with j hj
    have h3 : y ∈ eventVersion p c l (r j) := hj.2 hyT
    simp only [localJoint, h3, ite_true, finiteJointAt, withList, Function.comp_apply]
  have e2 : ∫ w in Prod.fst ⁻¹' (withList l ⁻¹' settled p r c bound ∩ withList l ⁻¹' H),
      f (K w) ∂((p.law.prod seedsLaw).prod (volume : Measure I)) =
      ∫ w in Prod.fst ⁻¹' (withList l ⁻¹' (settled p r c bound ∩ H)),
        f ((p.limit w.1.1).tree, (K w).2) ∂((p.law.prod seedsLaw).prod (volume : Measure I)) := by
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff'₀ ((hT.inter hA.nullMeasurableSet).preimage
      Measure.quasiMeasurePreserving_fst)]
    filter_upwards [htree] with w hw hwT
    rw [← hw hwT.1]
  rw [e2] at h1
  refine h1.congr fun j => ?_
  have e3 : ∫ y in eventVersion p c l (r j) ∩ withList l ⁻¹' H,
      f (localJoint p F (c, l) (r j) y) ∂(p.law.prod seedsLaw) =
      ∫ y in eventVersion p c l (r j) ∩ withList l ⁻¹' H,
        f (finiteJointAt p F c (r j) (withList l y)) ∂(p.law.prod seedsLaw) := by
    refine setIntegral_congr_fun ((hTm (r j)).inter hA) fun y hy => ?_
    simp only [localJoint, hy.1, ite_true]
  rw [e3]
  exact setIntegral_congr_set ((hver (r j)).inter (ae_eq_refl _))

/-- Stable convergence on the extension, for one chart, one bound and one arbitrary event. -/
theorem lifted_limit (hcode : Settles p) (hp : Hyp p) (hF : F.Borel) {r : ℕ → ℕ} (hr : StrictMono r)
    {K : ∀ i : FiniteChartCode × List ℕ, (Ω × Seeds) × I → BlockJoint i.1}
    (hK : ∀ i, Measurable (K i))
    (hst : ∀ i, StableTo (p.law.prod seedsLaw) (fun j => localJoint p F i (r j)) (K i))
    (c : FiniteChartCode) (bound : ℕ) (A : Set (Ω × MosaicMarks)) :
    S03.WeakLimit
      (fun j => ((((p.law.prod seedsLaw).prod mosaicMarkLaw).restrict
        (below ⁻¹' finiteChartEvent p c bound (r j))).restrict (below ⁻¹' A)).map
          (fun w => finiteJointAt p F c (r j) (below w)))
      ((((p.law.prod seedsLaw).prod mosaicMarkLaw).restrict
        (below ⁻¹' settled p r c bound)).restrict (below ⁻¹' A) |>.map
          (fun w => ((p.limit w.1.1).tree, (fullLimit K c w).2))) := by
  have : IsProbabilityMeasure p.law := hp.prob
  let H := toMeasurable (p.law.prod mosaicMarkLaw) A
  have hH : MeasurableSet H := measurableSet_toMeasurable _ _
  have hfin {S : Set (Ω × MosaicMarks)} (hS : ∀ z ∈ S, z.2.2 ∈ box c bound) :
      IsFiniteMeasure (((p.law.prod seedsLaw).prod mosaicMarkLaw).restrict (below ⁻¹' S)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (show below ⁻¹' S ⊆ {w | w.2.2 ∈ box c bound} from
      fun w hw => hS _ hw)) (P968.box_finite (p.law.prod seedsLaw) (box c bound))
  have hf1 (j) := hfin (event_box (p := p) c bound (r j))
  have hf2 := hfin (settled_box (p := p) r c bound)
  refine ⟨fun j => inferInstance, inferInstance, fun f => ?_⟩
  have hJ (j) : Measurable fun w : (Ω × Seeds) × MosaicMarks => finiteJointAt p F c (r j) (below w) :=
    (joint_measurable hp hF c (r j)).comp below_measurable
  have hLim : Measurable fun w : (Ω × Seeds) × MosaicMarks =>
      (((p.limit w.1.1).tree, (fullLimit K c w).2) : BlockJoint c) :=
    (hp.tree.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp (fullLimit_measurable hK c))
  have hE (j) := event_null hp c bound (r j)
  have hE' := settled_null hp r c bound
  have hbq := below_quasi p.law
  have hfm := f.continuous.measurable
  have hC := f.norm_coe_le_norm
  have hright := integral_box (p.law.prod seedsLaw) (box c bound)
    ((hE'.inter hH.nullMeasurableSet).preimage hbq) (fun w hw => settled_box (p := p) r c bound (below w) hw.1)
    (h := fun w => f ((p.limit w.1.1).tree, (fullLimit K c w).2)) (hfm.comp hLim) (fun w => hC _)
  rw [integral_map hLim.aemeasurable hfm.aestronglyMeasurable, restrict_below p.law hE' A, hright]
  have hleft (j) : ∫ x, f x ∂((((p.law.prod seedsLaw).prod mosaicMarkLaw).restrict
        (below ⁻¹' finiteChartEvent p c bound (r j))).restrict (below ⁻¹' A)).map
          (fun w => finiteJointAt p F c (r j) (below w)) =
      ∑ l ∈ box c bound, ∫ y in withList l ⁻¹' (finiteChartEvent p c bound (r j) ∩ H),
        f (finiteJointAt p F c (r j) (withList l y)) ∂(p.law.prod seedsLaw) := by
    have hb := integral_box (p.law.prod seedsLaw) (box c bound)
      (((hE j).inter hH.nullMeasurableSet).preimage hbq) (fun w hw => event_box (p := p) c bound (r j) (below w) hw.1)
      (h := fun w => f (finiteJointAt p F c (r j) (below w))) (hfm.comp (hJ j)) (fun w => hC _)
    rw [integral_map (hJ j).aemeasurable hfm.aestronglyMeasurable, restrict_below p.law (hE j) A, hb]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hψ := (measurePreserving_fst (μ := p.law.prod seedsLaw) (ν := seedsLaw)).comp
      (shuffle p.law seedsLaw seedsLaw)
    exact setIntegral_preimage hψ
      (((hE j).inter hH.nullMeasurableSet).preimage (withList_quasi p.law l))
      (g := fun y => f (finiteJointAt p F c (r j) (withList l y)))
      (hfm.comp ((joint_measurable hp hF c (r j)).comp (withList_measurable l)))
  simp only [hleft]
  refine tendsto_finsetSum _ fun l hl => ?_
  have h1 := list_limit hcode hp hF hr c bound (mem_box.1 hl).2 (hK (c, l))
    (hst (c, l)) hH f
  have hθ := ((MeasurePreserving.id (p.law.prod seedsLaw)).prod uniform_preserving).comp
    (shuffle p.law seedsLaw seedsLaw)
  have h2 := setIntegral_preimage hθ
    (((hE'.inter hH.nullMeasurableSet).preimage (withList_quasi p.law l)).preimage
      Measure.quasiMeasurePreserving_fst)
    (g := fun w => f ((p.limit w.1.1).tree, (K (c, l) w).2))
    (hfm.comp ((hp.tree.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp (hK (c, l)))))
  rw [← h2] at h1
  exact h1

end CriticalFK.P590
