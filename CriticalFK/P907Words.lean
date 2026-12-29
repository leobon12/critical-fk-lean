import CriticalFK.P907Finite
import CriticalFK.P907Limit
import CriticalFK.P483Uniform

/-! P907: the words of all finite fans and the limit path over one space, with the SAME row of numbers: `P483.mixed`, the start being a
function of the row. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P907
open S48 P658 P798 F14

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

abbrev Base := I × (S07.CornerPath × P166.Seeds)

theorem numbers_row : numbersLaw = rowLaw.map nums := (P348.infinitePi_head_tail I01.seedLaw).symm

theorem exists_words [StandardBorelSpace Z] (h : IsFan Φ) {k : ℕ → ℕ} {w : ℕ → Window} (hA : Approaches Φ k w)
    (hv : ∀ n, 2 ≤ k n ∧ P657.ValidWindow (k n) (w n)) (hW : ∀ n, WordGivenNumbers (k n) (w n)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ (μ : Measure Base) (V : Base → Row) (ω : ℕ → Base → List Step) (c : Base → S07.CornerPath),
      IsProbabilityMeasure μ ∧ Measurable V ∧ (∀ n, Measurable (ω n)) ∧ Measurable c ∧
      (∀ n, μ.map (fun y => (V y, ω n y)) =
        (fanLaw (k (m n))).map fun x => (row (rootNumbers x), (rootRecord (w (m n)) x).2.1)) ∧
      μ.map (fun y => (V y, c y)) = Φ.law.map (fun z => (Φ.marks z [], Φ.path z [])) ∧
      ∀ᵐ y ∂μ, S08.MarkedPreterminal (fun n => (k (m n) : ℝ)) (fun n => numberSplit (k (m n)) (w (m n)) (nums (V y)))
        (fun n => asSequence (ω n y)) (c y) := by
  have := P163.countable_step
  have := P163.countable_lengths
  have := h.2.2.2.1
  obtain ⟨f, hf, hfl⟩ := P488.exists_sampler rowLaw
  let b : ℕ → I → S08.SideLengths := fun n u => numberSplit (k n) (w n) (nums (f u))
  let z : I → ℝ × ℝ := fun u => begin (aimV Φ.start (f u))
  have hb (n : ℕ) : Measurable (b n) := (numberSplit_measurable _ _).comp (nums_measurable.comp hf)
  have hz : Measurable z := begin_measurable.comp ((aimV_measurable _).comp hf)
  have hc : ∀ᵐ u : I, P483.sys.Conv (fun n => (k n : ℝ)) (fun n => b n u) (z u) := by
    have h1 := goodRow_ae h
    rw [← hfl] at h1
    filter_upwards [ae_of_ae_map hf.aemeasurable h1] with u hu
    obtain ⟨t, ht⟩ := hu.first
    have h2 : aimV Φ.start (f u) = t := aimV_first ht
    obtain ⟨j, hj, -⟩ := id ht
    have h3 := hu.unit (j + 1)
    rw [show f u (j + 1) = t from hj] at h3
    obtain ⟨h4, h5⟩ := split_tendsto hA hu ht
    refine ⟨fun n => Nat.one_lt_cast.2 (hv n).1, tendsto_natCast_atTop_atTop.comp hA.1, ?_, ?_, ?_, ?_⟩
    · change 0 < aimV _ _; rw [h2]; exact h3.1
    · change 0 < 1 - aimV _ _; rw [h2]; exact sub_pos.2 h3.2
    · change Tendsto _ _ (𝓝 (aimV _ _)); rw [h2]; exact h4
    · change Tendsto _ _ (𝓝 (1 - aimV _ _)); rw [h2]; exact h5
  obtain ⟨m, hm, ω, hω, H, hmark⟩ := P483.mixed P483.sys P483.sys_approx hb hz hc
  have hws (n : ℕ) : Measurable fun y => stopWord (ω n y) := P483.measurable_stopWord.comp (hω n)
  have hV : Measurable fun y : Base => f y.1 := hf.comp measurable_fst
  have hker (n : ℕ) (u : I) (l : List Step) :
      P166.pairKernel P483.sys (z u) {q | stopWord (ω n (u, q)) = l} = wordMass l (b (m n) u) := by
    have h1 : Measurable fun q => ω n (u, q) := (hω n).comp measurable_prodMk_left
    have h2 : MeasurableSet {s | stopWord s = l} := P483.measurable_stopWord (measurableSet_singleton l)
    have h3 := congrArg (fun ρ => ρ {s | stopWord s = l}) (H n u)
    beta_reduce at h3
    rw [Measure.map_apply h1 h2] at h3
    exact h3
  refine ⟨m, hm, P483.mixLaw P483.sys z hz, fun y => f y.1, fun n y => stopWord (ω n y), fun y => y.2.1, inferInstance, hV, hws,
    measurable_snd.fst, fun n => ?_, ?_, ?_⟩
  · refine ext_slices fun A hA' l => ?_
    have hr : Measurable fun x => (row (rootNumbers x), (rootRecord (w (m n)) x).2.1) :=
      (row_measurable.comp P657.rootNumbers_measurable).prodMk (P798.rootRecord_measurable _).snd.fst
    have hS : MeasurableSet (A ×ˢ ({l} : Set (List Step))) := hA'.prod (measurableSet_singleton l)
    have hG : Measurable fun v : Row => wordMass l (numberSplit (k (m n)) (w (m n)) (nums v)) :=
      (Measurable.of_discrete (f := wordMass l)).comp ((numberSplit_measurable _ _).comp nums_measurable)
    have hG' : Measurable fun v : Numbers => wordMass l (numberSplit (k (m n)) (w (m n)) v) :=
      (Measurable.of_discrete (f := wordMass l)).comp (numberSplit_measurable _ _)
    have hy : Measurable fun y : Base => (f y.1, stopWord (ω n y)) := hV.prodMk (hws n)
    rw [Measure.map_apply hr hS, Measure.map_apply hy hS]
    have e1 := finite_law (hv (m n)).1 (hv (m n)).2 (hW (m n)) (row_measurable hA') l
    refine Eq.trans ?_ (Eq.trans e1.symm rfl)
    rw [numbers_row, setLIntegral_map (row_measurable hA') hG' nums_measurable]
    have e2 : nums ⁻¹' (row ⁻¹' A) = A := by ext v; simp only [mem_preimage, row_nums]
    rw [e2, ← hfl, setLIntegral_map hA' hG hf, ← lintegral_indicator (hf hA'), P483.mixLaw, Measure.compProd_apply (hy hS)]
    refine lintegral_congr fun u => ?_
    by_cases hu : f u ∈ A
    · rw [indicator_of_mem (show u ∈ f ⁻¹' A from hu), ← hker n u l]
      change P166.pairKernel P483.sys (z u) _ = _
      congr 1; ext q; simp [hu]
    · rw [indicator_of_notMem (show u ∉ f ⁻¹' A from hu)]
      change P166.pairKernel P483.sys (z u) _ = _
      refine measure_mono_null (t := ∅) (fun q hq => hu hq.1) measure_empty
  · have hy : Measurable fun y : Base => (f y.1, y.2.1) := hV.prodMk measurable_snd.fst
    have hr : Measurable fun x => (Φ.marks x [], Φ.path x []) := (row_measurable' h).prodMk (h.1.2.2.1.comp (h.2.2.2.2.1 []))
    refine Measure.ext_prod fun {A} {E} hA' hE => ?_
    have hS := hA'.prod hE
    have hG : Measurable fun v : Row => P163.positiveCorner (begin (aimV Φ.start v)) E :=
      (Measure.measurable_coe hE).comp ((P163.measurable_positiveCorner corner_law).comp (begin_measurable.comp (aimV_measurable _)))
    rw [Measure.map_apply hr hS, Measure.map_apply hy hS]
    refine Eq.trans ?_ (limit_law h hA' hE).symm
    rw [← hfl, setLIntegral_map hA' hG hf, ← lintegral_indicator (hf hA'), P483.mixLaw, Measure.compProd_apply (hy hS)]
    refine lintegral_congr fun u => ?_
    by_cases hu : f u ∈ A
    · rw [indicator_of_mem (show u ∈ f ⁻¹' A from hu)]
      have := P163.positiveCorner_prob corner_law (z u)
      change ((P163.positiveCorner (z u)).prod P166.seedLaw) _ = P163.positiveCorner (z u) E
      have e : Prod.mk u ⁻¹' ((fun y : Base => (f y.1, y.2.1)) ⁻¹' A ×ˢ E) = E ×ˢ univ := by ext q; simp [hu]
      rw [e, Measure.prod_prod, measure_univ, mul_one]
    · rw [indicator_of_notMem (show u ∉ f ⁻¹' A from hu)]
      exact measure_mono_null (t := ∅) (fun q hq => hu hq.1) measure_empty
  · have hcar : ∀ n, ∀ᵐ y ∂P483.mixLaw P483.sys z hz, asSequence (stopWord (ω n y)) = ω n y := fun n => by
      have hseq : Measurable asSequence := .of_discrete
      have hset : MeasurableSet {q : S08.PeelingSequence | asSequence (stopWord q) = q} :=
        measurableSet_eq_fun (hseq.comp P483.measurable_stopWord) measurable_id
      refine Measure.ae_compProd_of_ae_ae ((hω n) hset) (.of_forall fun u => ?_)
      have h1 := P483.sequence_word (b (m n) u)
      rw [← P483.sys_kernel, ← H n u] at h1
      exact ae_of_ae_map ((hω n).comp measurable_prodMk_left).aemeasurable h1
    filter_upwards [hmark, ae_all_iff.2 hcar] with y hy h1
    have h2 := P483.sys_marked (fun n => Nat.one_lt_cast.2 (hv (m n)).1) hy
    simp only [h1]
    exact h2

end CriticalFK.P907
#print axioms CriticalFK.P907.exists_words
