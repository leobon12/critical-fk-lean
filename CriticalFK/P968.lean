import CriticalFK.P968Sample
import CriticalFK.P551Plan

/-! The stable limits of the localized actual laws on the extension by one fresh tape. The
kernel is chosen for each chart and each rank list; the rank box of a fixed bound is finite.
An event read from the places of the limit cells may be nonmeasurable: it acts as its hull. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical unitInterval BoundedContinuousFunction
namespace CriticalFK.P968
open I01

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders}

/-- The event of a chart along the subsequence, from some size on. -/
def settled (p : PrimaryData Ω) (r : ℕ → ℕ) (c : FiniteChartCode) (bound : ℕ) :
    Set (Ω × MosaicMarks) :=
  {z | ∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound (r j)}

theorem settled_null (hmark : I01.ChartMarkingFinite) (hp : IsMarkedPrimaryExtraction p)
    (r : ℕ → ℕ) (c : FiniteChartCode) (bound : ℕ) :
    NullMeasurableSet (settled p r c bound) (p.law.prod mosaicMarkLaw) := by
  have e : settled p r c bound = ⋃ N : ℕ, ⋂ j : ℕ, ⋂ _ : N ≤ j, finiteChartEvent p c bound (r j) := by
    ext z; simp [settled, eventually_atTop]
  rw [e]
  exact NullMeasurableSet.iUnion fun N => NullMeasurableSet.iInter fun j =>
    NullMeasurableSet.iInter fun _ => (hmark Ω p hp c bound (r j)).1

def box (c : FiniteChartCode) (bound : ℕ) : Finset (List ℕ) :=
  (P551.rankBox_finite (mosaicRequests c.key.requests).length bound).toFinset

theorem mem_box {c : FiniteChartCode} {bound : ℕ} {l : List ℕ} :
    l ∈ box c bound ↔ l.length = (mosaicRequests c.key.requests).length ∧ ∀ i ∈ l, i ≤ bound := by
  simp [box, P551.rankBox]

theorem event_box (c : FiniteChartCode) (bound j : ℕ) :
    ∀ z ∈ finiteChartEvent p c bound j, z.2.2 ∈ box c bound :=
  fun _ hz => mem_box.2 ⟨hz.1.1.1, hz.1.2⟩

theorem settled_box (r : ℕ → ℕ) (c : FiniteChartCode) (bound : ℕ) :
    ∀ z ∈ settled p r c bound, z.2.2 ∈ box c bound := by
  intro z hz
  obtain ⟨j, hj⟩ := Eventually.exists hz
  exact event_box c bound (r j) z hj

/-- The kernels for all rank lists together, driven by the fresh tape. -/
def fullLimit (K : ∀ i : FiniteChartCode × List ℕ, (Ω × Seeds) × I → BlockJoint i.1)
    (c : FiniteChartCode) (w : (Ω × Seeds) × MosaicMarks) : BlockJoint c :=
  K (c, w.2.2) ((w.1.1, w.2.1), uniformOf w.1.2)

theorem fullLimit_measurable {K : ∀ i : FiniteChartCode × List ℕ, (Ω × Seeds) × I → BlockJoint i.1}
    (hK : ∀ i, Measurable (K i)) (c : FiniteChartCode) : Measurable (fullLimit K c) := by
  let q : List ℕ × ((Ω × Seeds) × I) → BlockJoint c := fun z => K (c, z.1) z.2
  have h : Measurable q := measurable_from_prod_countable_right fun l => hK (c, l)
  have h1 : Measurable fun w : (Ω × Seeds) × MosaicMarks =>
      (w.2.2, ((w.1.1, w.2.1), uniformOf w.1.2)) :=
    (measurable_snd.comp measurable_snd).prodMk
      (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        (uniformOf_measurable.comp (measurable_snd.comp measurable_fst)))
  exact h.comp h1

/-- Convergence for one chart and one rank list, with the true tree in the limit. -/
theorem list_limit (hcode : I01.ChartCodeStabilizes) (hread : I01.BlockReadoutBorel)
    (hcut : I01.ChartCutBorel) (hmark : I01.ChartMarkingFinite)
    (hp : IsMarkedPrimaryExtraction p) (hF : F.Borel) {r : ℕ → ℕ} (hr : StrictMono r)
    (c : FiniteChartCode) (bound : ℕ) {l : List ℕ} (hl : ∀ i ∈ l, i ≤ bound)
    {K : (Ω × Seeds) × I → BlockJoint c} (hK : Measurable K)
    (hst : StableTo (p.law.prod seedsLaw) (fun j => localJoint p F (c, l) (r j)) K)
    {H : Set (Ω × MosaicMarks)} (hH : MeasurableSet H) (f : BlockJoint c →ᵇ ℝ) :
    Tendsto (fun j => ∫ y in withList l ⁻¹' (finiteChartEvent p c bound (r j) ∩ H),
        f (finiteJointAt p F c (r j) (withList l y)) ∂(p.law.prod seedsLaw)) atTop
      (𝓝 (∫ w in Prod.fst ⁻¹' (withList l ⁻¹' (settled p r c bound ∩ H)),
        f ((p.limit w.1.1).tree, (K w).2) ∂((p.law.prod seedsLaw).prod (volume : Measure I)))) := by
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have hm (j) := localJoint_measurable hread hcut hp hF (c, l) (r j)
  have hq := withList_quasi p.law l
  have hT := (settled_null hmark hp r c bound).preimage hq
  have hver (j) : (eventVersion p c l j : Set _) =ᵐ[p.law.prod seedsLaw]
      (withList l ⁻¹' finiteChartEvent p c bound j : Set _) := by
    rw [listEvent_eq p c hl]; exact (listEvent_null hmark hp c l j).toMeasurable_ae_eq
  have hall : ∀ᵐ y ∂(p.law.prod seedsLaw), ∀ j,
      (y ∈ eventVersion p c l j ↔ withList l y ∈ finiteChartEvent p c bound j) :=
    ae_all_iff.2 fun j => (hver j).mem_iff
  have hset : ∀ᵐ y ∂(p.law.prod seedsLaw), ∀ᶠ j in atTop,
      (y ∈ eventVersion p c l (r j) ↔ y ∈ withList l ⁻¹' settled p r c bound) := by
    filter_upwards [hall, hq.ae (hcode Ω p (Or.inl hp.1) hp.2 c bound)] with y hy hz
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
      hp.1.2.2.1.2.1.comp measurable_fst
    refine hst.coordinate hm hK (joint_fst_continuous c) hY hT ?_
    have hlab := (Measure.quasiMeasurePreserving_fst (μ := p.law) (ν := seedsLaw)).ae
      hp.1.2.2.2.2.2.2.2.1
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
theorem lifted_limit (hcode : I01.ChartCodeStabilizes) (hread : I01.BlockReadoutBorel)
    (hcut : I01.ChartCutBorel) (hmark : I01.ChartMarkingFinite)
    (hp : IsMarkedPrimaryExtraction p) (hF : F.Borel) {r : ℕ → ℕ} (hr : StrictMono r)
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
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  let H := toMeasurable (p.law.prod mosaicMarkLaw) A
  have hH : MeasurableSet H := measurableSet_toMeasurable _ _
  have hfin {S : Set (Ω × MosaicMarks)} (hS : ∀ z ∈ S, z.2.2 ∈ box c bound) :
      IsFiniteMeasure (((p.law.prod seedsLaw).prod mosaicMarkLaw).restrict (below ⁻¹' S)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (show below ⁻¹' S ⊆ {w | w.2.2 ∈ box c bound} from
      fun w hw => hS _ hw)) (box_finite (p.law.prod seedsLaw) (box c bound))
  have hf1 (j) := hfin (event_box (p := p) c bound (r j))
  have hf2 := hfin (settled_box (p := p) r c bound)
  refine ⟨fun j => inferInstance, inferInstance, fun f => ?_⟩
  have hJ (j) : Measurable fun w : (Ω × Seeds) × MosaicMarks => finiteJointAt p F c (r j) (below w) :=
    (joint_measurable hread hcut hp hF c (r j)).comp below_measurable
  have hLim : Measurable fun w : (Ω × Seeds) × MosaicMarks =>
      (((p.limit w.1.1).tree, (fullLimit K c w).2) : BlockJoint c) :=
    (hp.1.2.2.1.2.1.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp (fullLimit_measurable hK c))
  have hE (j) := (hmark Ω p hp c bound (r j)).1
  have hE' := settled_null hmark hp r c bound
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
      (hfm.comp ((joint_measurable hread hcut hp hF c (r j)).comp (withList_measurable l)))
  simp only [hleft]
  refine tendsto_finsetSum _ fun l hl => ?_
  have h1 := list_limit hcode hread hcut hmark hp hF hr c bound (mem_box.1 hl).2 (hK (c, l))
    (hst (c, l)) hH f
  have hθ := ((MeasurePreserving.id (p.law.prod seedsLaw)).prod uniform_preserving).comp
    (shuffle p.law seedsLaw seedsLaw)
  have h2 := setIntegral_preimage hθ
    (((hE'.inter hH.nullMeasurableSet).preimage (withList_quasi p.law l)).preimage
      Measure.quasiMeasurePreserving_fst)
    (g := fun w => f ((p.limit w.1.1).tree, (K (c, l) w).2))
    (hfm.comp ((hp.1.2.2.1.2.1.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp (hK (c, l)))))
  rw [← h2] at h1
  exact h1

end

/-- **The stable limit of the localized actual laws exists on the extension by a tape.** -/
theorem Gap7_of : CriticalFK.P551.Gap7 := by
  intro hcode hcut hread hmark ht Ω _ x F hF hx
  have hp : IsMarkedPrimaryExtraction x.primary := hx.1.1
  have : IsProbabilityMeasure x.primary.law := hp.1.2.2.1.1
  obtain ⟨r, hr, h⟩ := local_limits hread hcut hmark ht hp hF
  choose K hK hst using h
  let L : BlockLimits (Ω × Seeds) := {
    reference := fun _ _ => 0
    actual := fun c b w => (fullLimit K c w).2.1 b
    cut := fun c w => (fullLimit K c w).2.2 }
  have hlim (c : FiniteChartCode) (bound : ℕ) (A : Set PrimaryReading) :=
    lifted_limit hcode hread hcut hmark hp hF hr hK hst c bound (primaryReading x.primary ⁻¹' A)
  refine ⟨r, L, hr, ?_, ?_, ?_⟩
  · exact fun c b => (measurable_pi_apply b).comp
      (measurable_fst.comp (measurable_snd.comp (fullLimit_measurable hK c)))
  · exact fun c => measurable_snd.comp (measurable_snd.comp (fullLimit_measurable hK c))
  · intro c bound
    have hsub {S : Set (Ω × MosaicMarks)} (hS : ∀ z ∈ S, z.2.2 ∈ box c bound) :
        IsFiniteMeasure (((x.primary.law.prod seedsLaw).prod mosaicMarkLaw).restrict
          (below ⁻¹' S)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono (show below ⁻¹' S ⊆ {w | w.2.2 ∈ box c bound} from
        fun w hw => hS _ hw)) (box_finite (x.primary.law.prod seedsLaw) (box c bound))
    refine ⟨(settled_null hmark hp r c bound).preimage (below_quasi x.primary.law),
      hsub (settled_box r c bound), fun j => hsub (event_box c bound (r j)), ?_, ?_⟩
    · have h1 := hlim c bound univ
      simp only [preimage_univ, Measure.restrict_univ] at h1
      exact h1
    · exact fun A _ => hlim c bound A

end CriticalFK.P968
