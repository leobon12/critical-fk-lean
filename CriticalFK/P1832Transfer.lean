import CriticalFK.P1832Read
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.UrysohnsLemma

/-! P1832. A variable which is almost surely a Borel function of the limit history is settled (`settled_of_read`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1832
open I01 P704

section General
variable {O E : Type} [MeasurableSpace O] [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E]
  [BorelSpace E]

/-- A Borel set is approximated by a continuous test. -/
theorem test_near (ν : Measure E) [IsFiniteMeasure ν] {C : Set E} (hC : MeasurableSet C) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : E → ℝ, Continuous G ∧ (∀ v, 0 ≤ G v ∧ G v ≤ 1) ∧
      ν {v | C.indicator (fun _ => (1 : ℝ)) v ≠ G v} ≤ ENNReal.ofReal ε := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  have h2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  obtain ⟨K, hK, hKc, hK2⟩ := hC.exists_isClosed_sdiff_lt (μ := ν) (measure_ne_top _ _) h2
  obtain ⟨U, hU, hUo, -, hU2⟩ := hC.exists_isOpen_sdiff_lt (μ := ν) (measure_ne_top _ _) h2
  obtain ⟨g, h0, h1, hb⟩ := exists_continuous_zero_one_of_isClosed (s := Uᶜ) (t := K) hUo.isClosed_compl hKc
    (disjoint_left.2 fun v a b => a (hU (hK b)))
  refine ⟨g, g.continuous, fun v => hb v, ?_⟩
  have hs : {v | C.indicator (fun _ => (1 : ℝ)) v ≠ g v} ⊆ (C \ K) ∪ (U \ C) := by
    intro v hv
    by_contra hn
    simp only [mem_union, Set.mem_sdiff, not_or, not_and, not_not] at hn
    refine hv ?_
    by_cases c : v ∈ C
    · rw [indicator_of_mem c, h1 (hn.1 c)]; rfl
    · rw [indicator_of_notMem c, h0 fun u => c (hn.2 u)]; rfl
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add hK2.le hU2.le).trans ?_))
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

omit [TopologicalSpace.PseudoMetrizableSpace E] in
/-- Tests of the finite data are near the test of the limit, in probability. -/
theorem test_limit (μ : Measure O) [IsFiniteMeasure μ] {f : ℕ → O → E} {F : O → E} (hf : ∀ j, AEMeasurable (f j) μ)
    (h : SubLimit μ f F) {G : E → ℝ} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => μ {o | ε < |G (F o) - G (f j o)|}) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun r hr => ?_
  obtain ⟨t, -, ht⟩ := strictMono_subseq_of_tendsto_atTop hr
  obtain ⟨s, -, hs⟩ := h (r ∘ t) ht
  refine ⟨t ∘ s, ?_⟩
  have hm (j : ℕ) : AEStronglyMeasurable (fun o => G (f j o)) μ := (hG.measurable.comp_aemeasurable (hf j)).aestronglyMeasurable
  have h1 := tendstoInMeasure_of_tendsto_ae (μ := μ) (f := fun j o => G (f (r (t (s j))) o)) (g := fun o => G (F o))
    (fun j => hm _) (hs.mono fun o ho => (hG.tendsto _).comp ho)
  have h2 := h1 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun j => measure_mono fun o ho => ?_
  simp only [mem_ofPred_eq, edist_dist, Real.dist_eq] at ho ⊢
  rw [abs_sub_comm] at ho
  exact ENNReal.ofReal_le_ofReal ho.le

end General

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem settled_of_read [IsProbabilityMeasure x.primary.law] {H : Ω × Pool → P1831.History}
    (hm : ∀ j, AEMeasurable (P1831.historyAt x j) (pooledLaw x)) (hH : AEMeasurable H (pooledLaw x))
    (h : SubLimit (pooledLaw x) (P1831.historyAt x) H) {E : Type} [MeasurableSpace E] {f : Ω → E} {φ : P1831.History → E}
    (hφ : Measurable φ) (he : ∀ᵐ p ∂pooledLaw x, f p.1 = φ (H p)) : P1831.Settled x f := by
  have hp : IsProbabilityMeasure (pooledLaw x) := by unfold pooledLaw; infer_instance
  intro B hB
  constructor
  · -- measurability: fix a typical pool
    have h1 : ∀ᵐ e ∂poolLaw, ∀ᵐ ω ∂x.primary.law, f ω = φ (H (ω,e)) := by
      rw [pooledLaw, ← Measure.prod_swap] at he
      exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable he)
    have h2 : ∀ᵐ e ∂poolLaw, AEMeasurable (fun ω => H (ω,e)) x.primary.law := by
      obtain ⟨H', hH', e1⟩ : ∃ H', Measurable H' ∧ ∀ᵐ p ∂pooledLaw x, H p = H' p := ⟨_, hH.measurable_mk, hH.ae_eq_mk⟩
      rw [pooledLaw, ← Measure.prod_swap] at e1
      filter_upwards [Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable e1)] with e a
      exact ⟨fun ω => H' (ω,e), hH'.comp measurable_prodMk_right, a⟩
    obtain ⟨e, a, b⟩ := (h1.and h2).exists
    have c : AEMeasurable f x.primary.law := (hφ.comp_aemeasurable b).congr (a.mono fun _ h => h.symm)
    exact c.nullMeasurable hB
  · refine P1831.BareSettledSet.settled fun ε hε => ?_
    have h2 := half_pos hε
    obtain ⟨G, hG, hb, hn⟩ := test_near ((pooledLaw x).map H) (hφ hB) h2
    refine ⟨G, ⟨hG, hb⟩, ?_⟩
    have ht := test_limit (pooledLaw x) hm h hG hε
    filter_upwards [ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 h2))] with j hj
    let N : Set P1831.History := {v | (φ ⁻¹' B).indicator (fun _ => (1 : ℝ)) v ≠ G v}
    have hN : pooledLaw x (H ⁻¹' N) ≤ ENNReal.ofReal (ε / 2) := by
      refine le_trans ?_ hn
      exact Measure.le_map_apply hH N
    have hz : pooledLaw x {p | f p.1 ≠ φ (H p)} = 0 := he
    have hs : {p : Ω × Pool | ε < |(f ⁻¹' B).indicator (fun _ => (1 : ℝ)) p.1 - G (P1831.historyAt x j p)|} ⊆
        ({p | f p.1 ≠ φ (H p)} ∪ H ⁻¹' N) ∪ {p | ε < |G (H p) - G (P1831.historyAt x j p)|} := by
      intro p hp
      by_contra hq
      simp only [N, mem_union, mem_ofPred_eq, mem_preimage, not_or, not_not] at hq hp
      obtain ⟨⟨q1, q2⟩, q3⟩ := hq
      refine q3 ?_
      rw [← q2]
      convert hp using 4
      simp only [indicator, mem_preimage, q1]
    refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add hz.le hN)) hj.le).trans ?_))
    rw [zero_add, ← ENNReal.ofReal_add h2.le h2.le, add_halves]

end CriticalFK.P1832
