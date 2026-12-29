import CriticalFK.P226Tested
import CriticalFK.P226Engine
import IGBlueprint.Lib.N42_1Sampler
import IGBlueprint.Lib.N62_4RestartRead

/-!
# P226: the restarts at the hits of moving closed sets

The charts `φ a` depend on a random datum `a` which is independent of the field. `codes`: the Borel set of the stages, times and fields
at which the stage restarts in the carrier. `hitTime`: the first hit of the moving closed set, a Borel function of the datum and the stage.
`ae_param_tested`: almost surely the stage is tested for the sets `closure half ∩ φ a ⁻¹' F i`. `ae_param_ridden`: the path of the field in
the moving chart is ridden.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib
open TopologicalSpace (denseSeq denseRange_denseSeq)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier later)
open IGBlueprint.Lib.N59_1Fin (later_good)
open IGBlueprint.Lib.N62_4 (futureStage futureCode activeCode measurable_futureStage measurable_futureCode measurable_activeCode futureStage_gen futureCode_eq activeCode_eq)
open IGBlueprint.Lib.N42_1WordReads (rewordC rewordC_eq measurable_rewordC)
open IGBlueprint.Lib.N4_6Gen (Gen measurableSet_gen)
open QuantumZipper (Hbar)

variable {C : Set Sample} {X : Stage} {v : Word} {g : HField} {t : ℝ≥0}

/-- The stages, times and fields which restart in the carrier. -/
def codes (C : Set Sample) (v : Word) : Set ((Stage × ℝ≥0) × HField) :=
  {p | futureStage p.1.1 p.1.2 ∈ Gen ∧ (rewordC p.1.1 v p.1.2, (futureCode p.1.1 p.1.2, activeCode 4 p.1.1 p.2 p.1.2)) ∈ C}

theorem measurableSet_codes (hC : MeasurableSet C) (v : Word) : MeasurableSet (codes C v) :=
  ((measurable_futureStage.comp measurable_fst) measurableSet_gen).inter
    (((measurable_rewordC.comp (measurable_fst.prodMk measurable_const)).prodMk
      ((measurable_futureCode.comp measurable_fst).prodMk (measurable_activeCode 4))) hC)

theorem mem_codes_iff (hC : Carrier 4 C) (hX : Reg v X) (hl : X.life = ⊤) (h0 : 0 < t) : ((X, t), g) ∈ codes C v ↔ Re 4 C v X g t := by
  have htl : (t : ℝ≥0∞) < X.life := hl ▸ ENNReal.coe_lt_top
  have hη : (later X v t).η = StageLaw.ctrace (later X v t).toDrive := by
    show StageLaw.ctrace _ = StageLaw.ctrace _
    have hW : (N62_4.futureDrive X t).W = (later X v t).W := by
      show (fun u => StageLaw.reg X.W (t + u) - StageLaw.reg X.W t) = fun u => X.W (t + u) - X.W t
      rw [StageLaw.reg_eq hX.fr.1]
    simp only [StageLaw.ctrace, hW]
    rfl
  constructor
  · rintro ⟨hG, hm⟩
    have hm' : (rewordC X v t, (futureCode X t, activeCode 4 X g t)) ∈ C := hm
    rw [rewordC_eq hX.fr, activeCode_eq hX.fr.1 hX.zero] at hm'
    obtain ⟨a1, a2⟩ := later_good hX hG h0 htl (hC.2.1 _ hm').1
    rw [futureCode_eq hX.fr.1 a1.gb rfl rfl hη] at hm'
    exact ⟨a1, a2, hm'⟩
  · intro R
    refine ⟨futureStage_gen hX.fr.1 R.rst.gb rfl rfl hη, ?_⟩
    show (rewordC X v t, (futureCode X t, activeCode 4 X g t)) ∈ C
    rw [rewordC_eq hX.fr, activeCode_eq hX.fr.1 hX.zero, futureCode_eq hX.fr.1 R.rst.gb rfl rfl hη]
    exact R.mem

section Hit

variable {A : Type} [MeasurableSpace A] (ev : A → ℂ → Sph) (d : Sph → ℝ)

/-- The curve has hit the zero set of `d` before the time `q`. -/
def hitBy (q : ℝ≥0) : Set (A × Stage) := {p | ∀ n : ℕ, ∃ r : ℕ, d (ev p.1 (p.2.η (min (denseSeq ℝ≥0 r) q))) < 1 / (n + 1)}

def hitTime (p : A × Stage) : ℝ≥0∞ := ⨅ k : ℕ, if p ∈ hitBy ev d (denseSeq ℝ≥0 k) then (denseSeq ℝ≥0 k : ℝ≥0∞) else ⊤

variable {ev d}

theorem measurableSet_hitBy (hev : Measurable fun p : A × ℂ => ev p.1 p.2) (hd : Continuous d) (q : ℝ≥0) : MeasurableSet (hitBy ev d q) := by
  have h1 : hitBy ev d q = ⋂ n : ℕ, ⋃ r : ℕ, {p | d (ev p.1 (p.2.η (min (denseSeq ℝ≥0 r) q))) < 1 / (n + 1)} := by
    ext p; simp [hitBy]
  rw [h1]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun r => ?_
  have : BorelSpace Sph := ⟨rfl⟩
  exact measurableSet_lt (hd.measurable.comp (hev.comp (measurable_fst.prodMk ((PathMeasurable.measurable_eta_at _).comp measurable_snd)))) measurable_const

theorem measurable_hitTime (hev : Measurable fun p : A × ℂ => ev p.1 p.2) (hd : Continuous d) : Measurable (hitTime ev d) :=
  Measurable.iInf fun _ => Measurable.ite (measurableSet_hitBy hev hd _) measurable_const measurable_const

variable {a : A}

omit [MeasurableSpace A] in
theorem mem_hitBy (hd : ∀ x, 0 ≤ d x) (hc : Continuous fun s : ℝ≥0 => d (ev a (X.η s))) (q : ℝ≥0) :
    (a, X) ∈ hitBy ev d q ↔ ∃ s ≤ q, d (ev a (X.η s)) = 0 := by
  constructor
  · intro h
    obtain ⟨s, hs, hm⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := q)).exists_isMinOn ⟨0, le_rfl, zero_le⟩ hc.continuousOn
    refine ⟨s, hs.2, le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (hd _)⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨r, hr⟩ := h n
    have h1 : d (ev a (X.η s)) ≤ d (ev a (X.η (min (denseSeq ℝ≥0 r) q))) := hm ⟨zero_le, min_le_right _ _⟩
    rw [zero_add]
    exact (h1.trans_lt (lt_trans hr hn)).le
  · rintro ⟨s, hs, h⟩ n
    have h1 : IsOpen {r : ℝ≥0 | d (ev a (X.η (min r q))) < 1 / (n + 1)} :=
      isOpen_lt (hc.comp (continuous_id.min continuous_const)) continuous_const
    obtain ⟨_, h2, r, rfl⟩ := (denseRange_denseSeq ℝ≥0).inter_open_nonempty _ h1 ⟨s, by
      show d (ev a (X.η (min s q))) < _
      rw [min_eq_left hs, h]; positivity⟩
    exact ⟨r, h2⟩

omit [MeasurableSpace A] in
/-- The Borel hitting time is the first hit. -/
theorem hitTime_eq (hd : ∀ x, 0 ≤ d x) (hc : Continuous fun s : ℝ≥0 => d (ev a (X.η s))) (h1 : d (ev a (X.η t)) = 0)
    (h2 : ∀ r < t, d (ev a (X.η r)) ≠ 0) : hitTime ev d (a, X) = t := by
  have hm : ∀ q : ℝ≥0, (a, X) ∈ hitBy ev d q ↔ t ≤ q := fun q => by
    rw [mem_hitBy hd hc]
    exact ⟨fun ⟨s, hs, h⟩ => (not_lt.1 fun hn => h2 s hn h).trans hs, fun h => ⟨t, h, h1⟩⟩
  apply le_antisymm
  · refine le_of_forall_gt fun c hc' => ?_
    obtain ⟨c', h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc'
    obtain ⟨_, h5, k, rfl⟩ := (denseRange_denseSeq ℝ≥0).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 (ENNReal.coe_lt_coe.1 h3))
    refine lt_of_le_of_lt (iInf_le _ k) ?_
    rw [ite_eq_left ((hm _).2 h5.1.le)]
    exact (ENNReal.coe_lt_coe.2 h5.2).trans h4
  · refine le_iInf fun k => ?_
    split_ifs with h
    · exact ENNReal.coe_le_coe.2 ((hm _).1 h)
    · exact le_top

omit [MeasurableSpace A] in
theorem first_hit (hd : ∀ x, 0 ≤ d x) (hc : Continuous fun s : ℝ≥0 => d (ev a (X.η s))) (h : hitTime ev d (a, X) ≠ ⊤) :
    ∃ t : ℝ≥0, d (ev a (X.η t)) = 0 ∧ ∀ r < t, d (ev a (X.η r)) ≠ 0 := by
  obtain ⟨q, hq⟩ : ∃ q, (a, X) ∈ hitBy ev d q := by
    by_contra hn
    push Not at hn
    exact h (iInf_eq_top.2 fun k => ite_eq_right (hn _))
  obtain ⟨s, hs, h1⟩ := (mem_hitBy hd hc q).1 hq
  have h2 : IsClosed {r : ℝ≥0 | d (ev a (X.η r)) = 0} := isClosed_eq hc continuous_const
  have h3 := h2.csInf_mem ⟨s, h1⟩ (OrderBot.bddBelow _)
  exact ⟨_, h3, fun r hr h4 => notMem_of_lt_csInf hr (OrderBot.bddBelow _) h4⟩

end Hit

/-- A closed set of the sphere is the zero set of a continuous function. -/
theorem exists_zero_fun {F : Set Sph} (hF : IsClosed F) : ∃ d : Sph → ℝ, Continuous d ∧ (∀ x, 0 ≤ d x) ∧ ∀ x, d x = 0 ↔ x ∈ F := by
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  let _ := TopologicalSpace.metrizableSpaceMetric Sph
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun x => by simp⟩
  · exact ⟨fun x => Metric.infDist x F, Metric.continuous_infDist_pt F, fun _ => Metric.infDist_nonneg, fun x => (hF.mem_iff_infDist_zero hne).symm⟩

section Main

variable {A : Type} [MeasurableSpace A] {φ : A → SphereMap} {ev : A → ℂ → Sph} {F : ℕ → Set Sph}

/-- **The moving tests.** -/
theorem ae_param_tested (μ : Measure A) [SFinite μ] (hC : Carrier 4 C) (hF : ∀ i, IsClosed (F i)) (hev : Measurable fun p : A × ℂ => ev p.1 p.2)
    (hφ : ∀ᵐ a ∂μ, ContinuousOn (φ a) (closure half) ∧ ∀ z ∈ Hbar, ev a z = φ a (pt z)) :
    ∀ᵐ p ∂μ.prod (coupled 4 wd), Tested 4 C wd p.2.1 p.2.2 fun i => closure half ∩ φ p.1 ⁻¹' F i := by
  have hk : ordinary (4 : ℝ) := by norm_num [ordinary]
  have hP : IsProbabilityMeasure (coupled 4 wd) := N2_3KK.isProbabilityMeasure_coupled hk.1 wd_ordered
  choose d d1 d2 d3 using fun i => exists_zero_fun (hF i)
  have base := ae_tested (E := fun _ => ∅) hk ordinaryWord_legal wd_marks hC fun _ => isClosed_empty
  -- the composed function is continuous along a tested stage
  have hcont : ∀ {a : A} {X : Stage} (i : ℕ), ContinuousOn (φ a) (closure half) → (∀ z ∈ Hbar, ev a z = φ a (pt z)) → Reg wd X → X.life = ⊤ →
      (Continuous fun s : ℝ≥0 => d i (ev a (X.η s))) ∧ ∀ s : ℝ≥0, d i (ev a (X.η s)) = 0 ↔ pt (X.η s) ∈ closure half ∩ φ a ⁻¹' F i := by
    intro a X i h1 h2 hX hl
    have h3 : ∀ s : ℝ≥0, X.η s ∈ Hbar := fun s => hX.gen.2.1 s (hl ▸ le_top)
    have h4 : (fun s : ℝ≥0 => d i (ev a (X.η s))) = fun s => d i (φ a (pt (X.η s))) := funext fun s => by rw [h2 _ (h3 s)]
    refine ⟨?_, fun s => ?_⟩
    · rw [h4]
      exact (d1 i).comp (h1.comp_continuous (OnePoint.continuous_coe.comp hX.cont) fun s => N27_4Fin.pt_bar (h3 s))
    · rw [h2 _ (h3 s), d3]
      exact ⟨fun h => ⟨N27_4Fin.pt_bar (h3 s), h⟩, fun h => h.2⟩
  let bad (i : ℕ) : Set (A × (Stage × HField)) := {p | hitTime ev (d i) (p.1, p.2.1) ≠ ⊤ ∧ 0 < (hitTime ev (d i) (p.1, p.2.1)).toNNReal ∧
    ((p.2.1, (hitTime ev (d i) (p.1, p.2.1)).toNNReal), p.2.2) ∉ codes C wd}
  have hbad : ∀ i, (μ.prod (coupled 4 wd)) (bad i) = 0 := fun i => by
    have hT : Measurable fun p : A × (Stage × HField) => hitTime ev (d i) (p.1, p.2.1) :=
      (measurable_hitTime hev (d1 i)).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hm : MeasurableSet (bad i) := ((hT (measurableSet_singleton ⊤)).compl).inter ((measurableSet_lt measurable_const hT.ennreal_toNNReal).inter
      ((((measurable_fst.comp measurable_snd).prodMk hT.ennreal_toNNReal).prodMk (measurable_snd.comp measurable_snd))
        (measurableSet_codes hC.1 wd)).compl)
    refine (Measure.measure_prod_null hm).2 ?_
    filter_upwards [hφ] with a ha
    have h1 := ae_tested (E := fun i => closure half ∩ φ a ⁻¹' F i) hk ordinaryWord_legal wd_marks hC
      fun i => ha.1.preimage_isClosed_of_isClosed isClosed_closure (hF i)
    refine measure_mono_null (fun p hp => ?_) (ae_iff.1 h1)
    rintro (T : Tested 4 C wd p.1 p.2 fun i => closure half ∩ φ a ⁻¹' F i)
    obtain ⟨b1, b2, b3⟩ := hp
    obtain ⟨c1, c2⟩ := hcont i ha.1 ha.2 T.reg T.life
    obtain ⟨t, e1, e2⟩ := first_hit (d2 i) c1 b1
    have e3 := hitTime_eq (d2 i) c1 e1 e2
    simp only [e3, ENNReal.toNNReal_coe] at b2 b3
    exact b3 ((mem_codes_iff hC T.reg T.life b2).2 (T.hit i t b2 ((c2 t).1 e1) fun r hr h => e2 r hr ((c2 r).2 h)))
  filter_upwards [ae_all_iff.2 fun i => compl_mem_ae_iff.2 (hbad i), Measure.quasiMeasurePreserving_snd.ae base, Measure.quasiMeasurePreserving_fst.ae hφ]
    with p h1 T ha
  refine ⟨T.reg, T.life, T.simple, T.self, T.leaves, T.land, fun i t ht0 ht hr => ?_⟩
  obtain ⟨c1, c2⟩ := hcont i ha.1 ha.2 T.reg T.life
  have e3 := hitTime_eq (d2 i) c1 ((c2 t).2 ht) fun r hr' h => hr r hr' ((c2 r).1 h)
  have h2 : p ∉ bad i := h1 i
  by_contra hn
  refine h2 ⟨by rw [e3]; exact ENNReal.coe_ne_top, by rw [e3]; exact ht0, ?_⟩
  rw [e3]
  exact fun h => hn ((mem_codes_iff hC T.reg T.life ht0).1 h)

theorem ridden_of {χ : SphereMap} {X : Stage} {g : HField} (T : Tested 4 C wd X g fun i => closure half ∩ χ ⁻¹' F i)
    (hc : ContinuousOn χ (closure half)) (hi : InjOn χ (closure half)) (hp : graphPath 4 wd g = X.path) :
    ∃ X κ, Ridden C χ X g F ((graphPath 4 wd g).map χ) κ := by
  obtain ⟨h1, κ, h2⟩ := exists_ride T.reg T.life hc hi (p := (graphPath 4 wd g).map χ) (by rw [hp])
  exact ⟨X, κ, by rw [hp], h1, h2, T⟩

/-- The path of the graph is the path of the stage. -/
theorem ae_graph_path : ∀ᵐ p ∂coupled 4 wd, graphPath 4 wd p.2 = p.1.path :=
  ae_of_ae_map (N4_1.aemeasurable_pathPair (by norm_num) wd_ordered) (N15_6.fieldGraph_graphPath (by norm_num) wd_ordered).2

theorem measurable_sample : Measurable fun h : HField => (sampleStage (4, wd, h), h) :=
  (N42_1Sampler.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id

theorem sample_law : (wd.field 4).map (fun h => (sampleStage (4, wd, h), h)) = coupled 4 wd :=
  N42_1Sampler.sampler_pair_law (by norm_num [ordinary]) (N5_2.ready_of_legal ordinaryWord_legal)

/-- **The path in the moving chart is ridden.** -/
theorem ae_param_ridden (μ : Measure A) [SFinite μ] (hC : Carrier 4 C) (hF : ∀ i, IsClosed (F i)) (hev : Measurable fun p : A × ℂ => ev p.1 p.2)
    (hφ : ∀ᵐ a ∂μ, (ContinuousOn (φ a) (closure half) ∧ ∀ z ∈ Hbar, ev a z = φ a (pt z)) ∧ InjOn (φ a) (closure half)) :
    ∀ᵐ p ∂μ.prod (wd.field 4), ∃ X κ, Ridden C (φ p.1) X p.2 F ((graphPath 4 wd p.2).map (φ p.1)) κ := by
  have : IsProbabilityMeasure (wd.field 4) := N7_1F.isProb_word 4 wd
  have : IsProbabilityMeasure (coupled 4 wd) := N2_3KK.isProbabilityMeasure_coupled (by norm_num) wd_ordered
  have h1 := ae_param_tested μ hC hF hev (hφ.mono fun a h => h.1)
  have h2 : ∀ᵐ p ∂μ.prod (coupled 4 wd), graphPath 4 wd p.2.2 = p.2.1.path := Measure.quasiMeasurePreserving_snd.ae ae_graph_path
  have e : (μ.prod (wd.field 4)).map (Prod.map id fun h => (sampleStage (4, wd, h), h)) = μ.prod (coupled 4 wd) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_sample, Measure.map_id, sample_law]
  rw [← e] at h1 h2
  have hm : AEMeasurable (Prod.map id fun h => (sampleStage (4, wd, h), h)) (μ.prod (wd.field 4)) :=
    (measurable_id.prodMap measurable_sample).aemeasurable
  filter_upwards [ae_of_ae_map hm h1, ae_of_ae_map hm h2, Measure.quasiMeasurePreserving_fst.ae hφ] with p h1 h2 h3
  exact ridden_of h1 h3.1.1 h3.2 h2

/-- **The path in a fixed chart is ridden.** -/
theorem ae_ridden {χ : SphereMap} (hC : Carrier 4 C) (hF : ∀ i, IsClosed (F i)) (hc : ContinuousOn χ (closure half)) (hi : InjOn χ (closure half)) :
    ∀ᵐ g ∂wd.field 4, ∃ X κ, Ridden C χ X g F ((graphPath 4 wd g).map χ) κ := by
  have h1 := ae_tested (E := fun i => closure half ∩ χ ⁻¹' F i) (by norm_num [ordinary]) ordinaryWord_legal wd_marks hC
      fun i => hc.preimage_isClosed_of_isClosed isClosed_closure (hF i)
  have h2 := ae_graph_path
  rw [← sample_law] at h1 h2
  filter_upwards [ae_of_ae_map measurable_sample.aemeasurable h1, ae_of_ae_map measurable_sample.aemeasurable h2] with g h1 h2
  exact ridden_of h1 hc hi h2

end Main

end CriticalFK.P226
