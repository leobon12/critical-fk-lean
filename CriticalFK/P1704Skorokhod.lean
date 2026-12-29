import MoT.S33P1E
import Mathlib.Topology.Instances.CantorSet
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import CriticalFK.S09DefsComparison

/-! P1704: random points with prescribed laws, read from one uniform variable, which converge almost surely along every weakly
convergent sequence of laws (Skorokhod). The space is coded by the line; the code is continuous at almost every point of almost every
one of the given limit laws, so the quantile functions do the rest. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1704

/-- The uniform law on (0,1). -/
def unif : Measure ℝ := volume.restrict (Ioo 0 1)

instance unif_prob : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

theorem unif_mem : ∀ᵐ u ∂unif, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo

section code
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- A Borel code of X by reals which is continuous, with continuous inverse, at almost every point. -/
theorem exists_code [Nonempty X] (m : Measure X) [SFinite m] : ∃ φ : X → ℝ, Measurable φ ∧ Function.Injective φ ∧
    ∀ᵐ x ∂m, ContinuousAt φ x ∧ ∀ s : ℕ → X, Tendsto (fun j => φ (s j)) atTop (𝓝 (φ x)) → Tendsto s atTop (𝓝 x) := by
  let d := TopologicalSpace.denseSeq X
  have h0 : ∀ p : ℕ × ℕ, ∃ r ∈ Ioo (1 / ((p.2 : ℝ) + 1)) (2 / ((p.2 : ℝ) + 1)), m (frontier (Metric.ball (d p.1) r)) = 0 := fun p => by
    have := exists_null_frontier_thickening m {d p.1} (a := 1 / ((p.2 : ℝ) + 1)) (b := 2 / ((p.2 : ℝ) + 1))
      (by gcongr; norm_num)
    simpa only [Metric.thickening_singleton] using this
  choose r hr hm using h0
  let B : ℕ → Set X := fun n => Metric.ball (d n.unpair.1) (r n.unpair)
  have hB : ∀ x : X, ∀ ε > 0, ∃ n, x ∈ B n ∧ ∀ y ∈ B n, dist y x < ε := fun x ε hε => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 4 by positivity)
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x (ε := 1 / ((k : ℝ) + 1)) (by positivity)
    have h1 := hr (i,k)
    have h2 : B (Nat.pair i k) = Metric.ball (d i) (r (i,k)) := by simp only [B, Nat.unpair_pair]
    have h3 : (2 : ℝ) / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
    refine ⟨Nat.pair i k, ?_, fun y hy => ?_⟩
    · rw [h2]; exact lt_trans hi h1.1
    · rw [h2] at hy
      have h4 : dist y (d i) < r (i,k) := hy
      have h5 : dist x (d i) < 1 / ((k : ℝ) + 1) := hi
      have h6 := h1.2
      dsimp only at h6
      have := dist_triangle_right y x (d i)
      linarith
  let c : X → ℕ → Bool := fun x n => decide (x ∈ B n)
  have hc : Measurable c := measurable_pi_iff.2 fun n =>
    measurable_to_bool (by
      have : (fun x => c x n) ⁻¹' {true} = B n := by ext; simp [c]
      rw [this]; exact Metric.isOpen_ball.measurableSet)
  let e := cantorSetHomeomorphNatToBool.symm
  have he : Topology.IsEmbedding fun v : ℕ → Bool => ((e v : cantorSet) : ℝ) :=
    Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  refine ⟨fun x => e (c x), he.continuous.measurable.comp hc, he.injective.comp fun x y h => ?_, ?_⟩
  · by_contra hn
    obtain ⟨n, h1, h2⟩ := hB x (dist y x) (dist_pos.2 (Ne.symm hn))
    have h3 : y ∈ B n := by have := congrFun h n; simpa [c, h1] using this
    exact lt_irrefl _ (h2 y h3)
  · have h1 : ∀ᵐ x ∂m, ∀ n, x ∉ frontier (B n) := ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hm _)
    filter_upwards [h1] with x hx
    refine ⟨he.continuous.continuousAt.comp (tendsto_pi_nhds.2 fun n => ?_), fun s hs => ?_⟩
    · refine tendsto_nhds_of_eventually_eq ?_
      by_cases h : x ∈ B n
      · filter_upwards [Metric.isOpen_ball.mem_nhds h] with y hy
        exact decide_eq_decide.2 (iff_of_true hy h)
      · have h2 : x ∉ closure (B n) := fun h3 => hx n ⟨h3, fun h4 => h (interior_subset h4)⟩
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h2] with y hy
        exact decide_eq_decide.2 (iff_of_false (fun h3 => hy (subset_closure h3)) h)
    · have h2 : Tendsto (fun j => c (s j)) atTop (𝓝 (c x)) := he.isInducing.tendsto_nhds_iff.2 hs
      refine Metric.tendsto_atTop'.2 fun ε hε => ?_
      obtain ⟨n, h3, h4⟩ := hB x ε hε
      have h5 : ∀ᶠ j in atTop, c (s j) n ∈ ({c x n} : Set Bool) :=
        (tendsto_pi_nhds.1 h2 n) ((isOpen_discrete {c x n}).mem_nhds rfl)
      obtain ⟨N, hN⟩ := eventually_atTop.1 h5
      refine ⟨N, fun j hj => h4 _ ?_⟩
      have h6 : c (s j) n = c x n := hN j hj.le
      simpa [c, h3] using h6

end code

/-- Quantiles converge at almost every level, if the distribution functions converge outside the atoms. -/
theorem quant_tendsto {ν : ℕ → Measure ℝ} {μ : Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)] [IsProbabilityMeasure μ]
    (h : ∀ s, μ {s} = 0 → Tendsto (fun j => ν j (Iic s)) atTop (𝓝 (μ (Iic s)))) :
    ∀ᵐ u ∂unif, Tendsto (fun j => MoT.S33P1.quant (ν j) u) atTop (𝓝 (MoT.S33P1.quant μ u)) := by
  let q := MoT.S33P1.quant μ
  have hlt : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], ∀ z ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal z < ρ univ := fun ρ _ z hz => by
    rw [measure_univ]; exact ENNReal.ofReal_lt_one.2 hz.2
  have hmono : MonotoneOn q (Ioo 0 1) := fun z hz w hw hzw => MoT.S33P1.quant_mono hz.1 hzw (hlt μ w hw)
  have hcount := hmono.countable_not_continuousWithinAt
  have hd : ∀ a b : ℝ, a < b → ∃ s ∈ Ioo a b, μ {s} = 0 := fun a b hab => by
    have h1 : {s : ℝ | μ {s} ≠ 0}.Countable := by
      have := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun s : ℝ => ({s} : Set ℝ))
        (fun s => measurableSet_singleton s) (fun s t hst => disjoint_singleton.2 hst)
      simpa only [pos_iff_ne_zero] using this
    obtain ⟨s, hs, hs'⟩ := (h1.dense_compl ℝ).exists_between hab
    exact ⟨s, hs', not_not.1 hs⟩
  filter_upwards [unif_mem, ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hcount.measure_zero volume))] with u hu hu'
  have hcu : ContinuousAt q u := by
    have : ContinuousWithinAt q (Ioo 0 1) u := by
      by_contra hn; exact hu' ⟨hu, hn⟩
    exact this.continuousAt (isOpen_Ioo.mem_nhds hu)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨s, hs, h0⟩ := hd a (q u) ha
    have h1 : μ (Iic s) < ENNReal.ofReal u := not_le.1 fun h2 =>
      not_le.2 hs.2 ((MoT.S33P1.quant_le hu.1 (hlt μ u hu)).2 h2)
    filter_upwards [(h s h0).eventually (gt_mem_nhds h1)] with j hj
    exact hs.1.trans (not_le.1 fun h2 => not_le.2 hj ((MoT.S33P1.quant_le hu.1 (hlt (ν j) u hu)).1 h2))
  · have h1 : ∀ᶠ v in 𝓝 u, q v < b := hcu.eventually (gt_mem_nhds hb)
    obtain ⟨v, ⟨h2, h3⟩, h4⟩ := (((h1.and (isOpen_Ioo.mem_nhds hu)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi u ∈ 𝓝[>] u)).exists
    obtain ⟨t, ht, h0⟩ := hd (q v) b h2
    have h5 : ENNReal.ofReal u < μ (Iic t) := lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hu.1.trans h4)).2 h4)
      ((MoT.S33P1.quant_le h3.1 (hlt μ v h3)).1 ht.1.le)
    filter_upwards [(h t h0).eventually (lt_mem_nhds h5)] with j hj
    exact ((MoT.S33P1.quant_le hu.1 (hlt (ν j) u hu)).2 hj.le).trans_lt ht.2

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]

/-- **Points from one uniform variable.** T(ρ,u) has law ρ, is Borel in both, and is almost surely continuous along weak
convergence to μ(ω), for almost every ω. -/
theorem transport [Nonempty X] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → Measure X}
    (hμ : Measurable μ) (hp : ∀ ω, IsProbabilityMeasure (μ ω)) : ∃ T : Measure X → ℝ → X,
      (∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure X), Measurable ρ → (∀ a, IsProbabilityMeasure (ρ a)) →
        Measurable fun p : A × ℝ => T (ρ p.1) p.2) ∧
      (∀ ρ : Measure X, IsProbabilityMeasure ρ → unif.map (T ρ) = ρ) ∧
      ∀ᵐ ω ∂P, ∀ ρ : ℕ → Measure X, (∀ j, IsProbabilityMeasure (ρ j)) → S09.FiniteWeakly ρ (μ ω) →
        ∀ᵐ u ∂unif, Tendsto (fun j => T (ρ j) u) atTop (𝓝 (T (μ ω) u)) := by
  have hP : IsProbabilityMeasure (P.bind μ) := isProbabilityMeasure_bind hμ.aemeasurable (Eventually.of_forall hp)
  obtain ⟨φ, hφ, hinj, hae⟩ := exists_code (P.bind μ)
  have hemb : MeasurableEmbedding φ := hφ.measurableEmbedding hinj
  let ψ := hemb.invFun
  have hψ : Measurable ψ := hemb.measurable_invFun
  have hψφ : ∀ x, ψ (φ x) = x := hemb.leftInverse_invFun
  let q : Measure X → ℝ → ℝ := fun ρ u => if u ∈ Ioo (0 : ℝ) 1 then MoT.S33P1.quant (ρ.map φ) u else 0
  have hprob : ∀ ρ : Measure X, IsProbabilityMeasure ρ → IsProbabilityMeasure (ρ.map φ) := fun ρ h =>
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 h
  have hqm : ∀ (A : Type) [MeasurableSpace A] (ρ : A → Measure X), Measurable ρ → (∀ a, IsProbabilityMeasure (ρ a)) →
      Measurable fun p : A × ℝ => q (ρ p.1) p.2 := fun A _ ρ hρ hp => by
    refine measurable_of_Iic fun s => ?_
    have hu : MeasurableSet {p : A × ℝ | p.2 ∈ Ioo (0 : ℝ) 1} := measurable_snd measurableSet_Ioo
    have e : (fun p : A × ℝ => q (ρ p.1) p.2) ⁻¹' Iic s =
        ({p | p.2 ∈ Ioo (0 : ℝ) 1} ∩ {p | ENNReal.ofReal p.2 ≤ ρ p.1 (φ ⁻¹' Iic s)}) ∪
          ({p | p.2 ∈ Ioo (0 : ℝ) 1}ᶜ ∩ {_p | (0 : ℝ) ≤ s}) := by
      ext p
      by_cases h : p.2 ∈ Ioo (0 : ℝ) 1
      · have := hprob _ (hp p.1)
        have h1 : ENNReal.ofReal p.2 < ((ρ p.1).map φ) univ := by rw [measure_univ]; exact ENNReal.ofReal_lt_one.2 h.2
        simp only [q, mem_preimage, ite_eq_left h, mem_Iic, MoT.S33P1.quant_le h.1 h1, Measure.map_apply hφ measurableSet_Iic]
        simp [h.1, h.2]
      · simp only [q, mem_preimage, ite_eq_right h, mem_Iic]
        simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, h, not_false_eq_true, false_and, true_and, false_or]
    rw [e]
    exact (hu.inter (measurableSet_le measurable_snd.ennreal_ofReal
      ((Measure.measurable_coe (hφ measurableSet_Iic)).comp (hρ.comp measurable_fst)))).union (hu.compl.inter (MeasurableSet.const _))
  have hqu : ∀ ρ : Measure X, IsProbabilityMeasure ρ → Measurable (q ρ) ∧ unif.map (q ρ) = ρ.map φ := fun ρ hρ => by
    have := hprob _ hρ
    have h1 : Measurable (q ρ) := (hqm Unit (fun _ => ρ) measurable_const fun _ => hρ).comp (measurable_prodMk_left (x := ()))
    refine ⟨h1, ?_⟩
    have h2 := (MoT.S33P1.quant_map (ρ := ρ.map φ) (l := 1) (by simp)).2
    refine (Measure.map_congr ?_).trans h2
    filter_upwards [unif_mem] with u hu using ite_eq_left hu
  refine ⟨fun ρ u => ψ (q ρ u), fun A _ ρ hρ hp => hψ.comp (hqm A ρ hρ hp), fun ρ hρ => ?_, ?_⟩
  · have h1 := hqu ρ hρ
    have : unif.map (fun u => ψ (q ρ u)) = (unif.map (q ρ)).map ψ := (Measure.map_map hψ h1.1).symm
    rw [this, h1.2, Measure.map_map hψ hφ, show ψ ∘ φ = id from funext hψφ, Measure.map_id]
  have hgood : ∀ᵐ ω ∂P, ∀ᵐ x ∂μ ω, ContinuousAt φ x ∧ ∀ s : ℕ → X, Tendsto (fun j => φ (s j)) atTop (𝓝 (φ x)) →
      Tendsto s atTop (𝓝 x) := Measure.ae_ae_of_ae_bind hμ.aemeasurable hae
  filter_upwards [hgood] with ω hω ρ hρ hw
  have hpω := hp ω
  have := hprob _ hpω
  have := fun j => hprob _ (hρ j)
  -- distribution functions
  have hF : ∀ s, ((μ ω).map φ) {s} = 0 → Tendsto (fun j => ((ρ j).map φ) (Iic s)) atTop (𝓝 (((μ ω).map φ) (Iic s))) := fun s hs => by
    simp only [Measure.map_apply hφ measurableSet_Iic]
    let R : ℕ → ProbabilityMeasure X := fun j => ⟨ρ j, hρ j⟩
    let M : ProbabilityMeasure X := ⟨μ ω, hpω⟩
    have h1 : Tendsto R atTop (𝓝 M) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f =>
      hw.2.2 f f.continuous f.isBounded_range
    refine ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h1 ?_
    change (μ ω) (frontier (φ ⁻¹' Iic s)) = 0
    rw [Measure.map_apply hφ (measurableSet_singleton s)] at hs
    refine measure_mono_null (t := (φ ⁻¹' {s}) ∪ {x | ¬ ContinuousAt φ x}) (fun x hx => ?_)
      (measure_union_null hs (ae_iff.1 (hω.mono fun x hx => hx.1)))
    by_cases hc : ContinuousAt φ x
    · left
      by_contra hn
      rcases lt_or_gt_of_ne (show φ x ≠ s from hn) with h2 | h2
      · exact hx.2 (mem_interior_iff_mem_nhds.2 ((hc.eventually (gt_mem_nhds h2)).mono fun y hy => le_of_lt hy))
      · have h3 : ∀ᶠ y in 𝓝 x, y ∈ (φ ⁻¹' Iic s)ᶜ := (hc.eventually (lt_mem_nhds h2)).mono fun y hy => not_le.2 hy
        obtain ⟨y, h4, h5⟩ := mem_closure_iff_nhds.1 hx.1 _ h3
        exact h4 h5
    · exact Or.inr hc
  have hrange : ∀ ρ' : Measure X, IsProbabilityMeasure ρ' → ∀ {p : X → Prop}, (∀ᵐ x ∂ρ', p x) →
      ∀ᵐ u ∂unif, ∃ x, p x ∧ q ρ' u = φ x := fun ρ' h' p hx => by
    have h1 := hqu ρ' h'
    have h2 : ∀ᵐ v ∂unif.map (q ρ'), ∃ x, p x ∧ v = φ x := by
      rw [h1.2]
      exact hemb.ae_map_iff.2 (hx.mono fun x h => ⟨x, h, rfl⟩)
    exact ae_of_ae_map h1.1.aemeasurable h2
  filter_upwards [unif_mem, quant_tendsto hF, hrange _ hpω hω,
    ae_all_iff.2 fun j => hrange _ (hρ j) (p := fun _ => True) (Eventually.of_forall fun _ => trivial)] with u hu h1 h2 h3
  obtain ⟨x, h4, h5⟩ := h2
  choose y hy using h3
  have e1 : ψ (q (μ ω) u) = x := by rw [h5, hψφ]
  have e2 : ∀ j, ψ (q (ρ j) u) = y j := fun j => by rw [(hy j).2, hψφ]
  simp only [e1, e2]
  refine h4.2 y ?_
  rw [← h5]
  simp only [← fun j => (hy j).2]
  simpa only [q, ite_eq_left hu] using h1

end CriticalFK.P1704
#print axioms CriticalFK.P1704.transport
