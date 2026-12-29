import CriticalFK.P2119Swap
import CriticalFK.P2119Product
import CriticalFK.P1300Ratio

/-! P2119: at fixed marks, given the key and the entry data, the unexplored fillings are independent critical disks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P2119
open I01 P564
open P1191 (fillingLaw fillingsLaw fillingLaw_probability fillingsLaw_probability)
-- `P1191` and `P564` use the other (equal) instance on `Option ℕ`.
attribute [-instance] P165.instMeasurableSpaceOptionNat_criticalFK

theorem fillingLaw_some (n : ℕ) (D : S08.Filling) : fillingLaw (some n) {D} = if D.1 = n then atom D else 0 := by
  obtain ⟨k, D⟩ := D
  unfold fillingLaw
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  by_cases h : k = n
  · subst h
    have : Sigma.mk k ⁻¹' {(⟨k, D⟩ : S08.Filling)} = {D} := by ext E; simp
    rw [this, ite_eq_left rfl]
    have h1 := P81.lintegral_disk k S03.X (({D} : Set (S03.Disk k)).indicator 1)
    rw [lintegral_indicator_one (measurableSet_singleton _)] at h1
    change S03.boltzmannDisk k S03.X {D} = _
    rw [h1, tsum_eq_single D (fun E hE => by simp [hE])]
    simp [atom, S13.terminalAtomMass, ENNReal.div_eq_inv_mul]
  · have : Sigma.mk n ⁻¹' {(⟨k, D⟩ : S08.Filling)} = ∅ := by
      ext E
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact fun hh => h (congrArg Sigma.fst hh).symm
    rw [this, measure_empty, ite_eq_right h]

/-- The critical disks of the entries I as a kernel of the entry data. -/
def fillKernel (I : Finset ℕ) : Kernel Header (I → S08.Filling) where
  toFun h := fillingsLaw I h.2
  measurable' := by
    have h1 : Measurable fun o : I → Option ℕ => (Measure.pi fun i => fillingLaw (o i) : Measure (I → S08.Filling)) := measurable_of_countable _
    exact h1.comp (measurable_pi_iff.2 fun i => (measurable_pi_apply (i : ℕ)).comp measurable_snd)

instance (I : Finset ℕ) : IsMarkovKernel (fillKernel I) := ⟨fun h => fillingsLaw_probability I h.2⟩

theorem fillKernel_apply (I : Finset ℕ) (h : Header) (v : I → S08.Filling) : fillKernel I h {v} = ∏ i : I, fillingLaw (h.2 i) {v i} := by
  have := fun i : I => fillingLaw_probability (h.2 i)
  change (Measure.pi _) {v} = _
  exact Measure.pi_singleton _ _

/-! Entry data are determined by their cuts. -/
local instance topOption : TopologicalSpace (Option ℕ) := ⊥
local instance : DiscreteTopology (Option ℕ) := ⟨rfl⟩
local instance : BorelSpace (Option ℕ) := ⟨by
  refine le_antisymm (fun s _ => ?_) (fun s _ => (Set.to_countable s).measurableSet)
  exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)⟩
theorem good_header : Good Header := ((good_mode.pi.pi.prod good_mode.pi).prod (good_of (Option ℕ)).pi)

theorem cutMode_measurable (N : ℕ) : Measurable (cutMode N) := by
  have h1 : Measurable fun e : EntryMode => e.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have h2 : Measurable fun e : EntryMode => e.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  refine measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ((measurable_pi_iff.2 fun j => ?_).prodMk (measurable_pi_iff.2 fun j => ?_)))
  · split_ifs
    · exact (measurable_pi_apply j).comp h1
    · exact measurable_const
  · split_ifs
    · exact (measurable_pi_apply j).comp h2
    · exact measurable_const

theorem cutHeader_measurable (N : ℕ) : Measurable (cutHeader N) := by
  have h1 : Measurable fun h : Header => h.1.1 := measurable_fst.comp measurable_fst
  have h2 : Measurable fun h : Header => h.1.2 := measurable_snd.comp measurable_fst
  exact ((measurable_pi_iff.2 fun b => measurable_pi_iff.2 fun i => (cutMode_measurable N).comp
    ((measurable_pi_apply i).comp ((measurable_pi_apply b).comp h1))).prodMk
    (measurable_pi_iff.2 fun i => (cutMode_measurable N).comp ((measurable_pi_apply i).comp h2))).prodMk measurable_snd

theorem cutMode_tendsto (e : EntryMode) : Tendsto (fun N => cutMode N e) atTop (𝓝 e) := by
  refine tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_))
  · refine tendsto_pi_nhds.2 fun j => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with N hN
    simp [hN]
  · refine tendsto_pi_nhds.2 fun j => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j.unpair.1, eventually_gt_atTop j.unpair.2] with N h1 h2
    simp [h1, h2]

theorem cutHeader_tendsto (h : Header) : Tendsto (fun N => cutHeader N h) atTop (𝓝 h) :=
  ((tendsto_pi_nhds.2 fun b => tendsto_pi_nhds.2 fun i => cutMode_tendsto (h.1.1 b i)).prodMk_nhds
    (tendsto_pi_nhds.2 fun i => cutMode_tendsto (h.1.2 i))).prodMk_nhds tendsto_const_nhds

theorem header_ext {μ ν : Measure Header} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ N, μ.map (cutHeader N) = ν.map (cutHeader N)) : μ = ν := by
  obtain ⟨_, _, _⟩ := good_header
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Header
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hl : ∀ (ρ : Measure Header) [IsFiniteMeasure ρ], Tendsto (fun N => ∫ x, f x ∂ρ.map (cutHeader N)) atTop (𝓝 (∫ x, f x ∂ρ)) := by
    intro ρ _
    have e : ∀ N, ∫ x, f x ∂ρ.map (cutHeader N) = ∫ x, f (cutHeader N x) ∂ρ := fun N =>
      integral_map (cutHeader_measurable N).aemeasurable f.continuous.measurable.aestronglyMeasurable
    simp only [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun N => (f.continuous.measurable.comp (cutHeader_measurable N)).aestronglyMeasurable)
      (integrable_const _) (fun N => .of_forall fun x => f.norm_coe_le_norm _) (.of_forall fun x => ?_)
    exact (f.continuous.tendsto x).comp (cutHeader_tendsto x)
  have h1 := hl μ
  simp only [h] at h1
  exact tendsto_nhds_unique h1 (hl ν)

/-! The law at fixed marks. -/
section
variable (h1 : CellLaw) (h2 : ReadSame) (h3 : Surgery) {c : FiniteChartCode} (hc : c.Separable) (hs : Shut c) {P : ℝ} (hP : 1 < P)
    (m : MosaicMarks) (k : RawChartKey c) (hE : MeasurableSet {x | c.Realized x P m ∧ rawChartKey c x P m = k})
    (hH : Measurable (header c P m)) (hF : Measurable (fill c P m)) (I : Finset ℕ)
include h1 h2 h3 hc hs hP hE hH hF

theorem event_product (N : ℕ) (o : I → Option ℕ) {B : Set Header} (hBm : MeasurableSet B) (hB : ∀ h ∈ B, ∀ i : I, h.2 i = o i) (v : I → S08.Filling) :
    pairLaw P (event c P m N k B I v) =
      pairLaw P {x | (c.Realized x P m ∧ rawChartKey c x P m = k) ∧ cutHeader N (header c P m x) ∈ B} * ∏ i, fillingLaw (o i) {v i} := by
  have hpr := fun i : I => fillingLaw_probability (o i)
  have hsum : ∑' v' : I → S08.Filling, ∏ i, fillingLaw (o i) {v' i} = 1 := by
    have : IsProbabilityMeasure (Measure.pi fun i : I => fillingLaw (o i)) := inferInstance
    have e := measure_univ (μ := Measure.pi fun i : I => fillingLaw (o i))
    rw [← Measure.tsum_indicator_apply_singleton _ _ .univ] at e
    simpa [Measure.pi_singleton] using e
  have key := product_of_exchange (A := fun v => pairLaw P (event c P m N k B I v)) (w := fun i D => fillingLaw (o i) {D}) hsum ?_ v
  · rw [key]
    congr 1
    have hm : ∀ v, MeasurableSet (event c P m N k B I v) := fun v => by
      have : event c P m N k B I v = ({x | c.Realized x P m ∧ rawChartKey c x P m = k} ∩ (fun x => cutHeader N (header c P m x)) ⁻¹' B) ∩
          (fun x => fun i : I => fill c P m x i) ⁻¹' {v} := by
        ext x
        simp only [event, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, funext_iff]
        tauto
      rw [this]
      exact (hE.inter ((cutHeader_measurable N).comp hH hBm)).inter
        ((measurable_pi_iff.2 fun i : I => (measurable_pi_apply (i : ℕ)).comp hF) (measurableSet_singleton v))
    rw [← measure_iUnion ?_ hm]
    · congr 1
      ext x
      simp only [event, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨_, a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨fun i => fill c P m x i, a, b, fun _ => rfl⟩⟩
    · intro v v' hv
      refine disjoint_left.2 fun x x1 x2 => hv (funext fun i => ?_)
      rw [← x1.2.2 i, x2.2.2 i]
  · intro v i G
    cases ho : o i with
    | none =>
      by_cases hG : G = ⟨0, S03.pointDisk⟩
      · by_cases hv : v i = ⟨0, S03.pointDisk⟩
        · have : ∀ J : DecidableEq I, @Function.update I (fun _ => S08.Filling) J v i G = v := fun J => by
            rw [hG, ← hv]; exact Function.update_eq_self i v
          rw [this, hG, hv]
        · have : event c P m N k B I v = ∅ := by
            refine eq_empty_of_forall_notMem fun x hx => hv ?_
            have e : (header c P m x).2 i = none := (hB (cutHeader N (header c P m x)) hx.2.1 i).trans ho
            have e : nuisanceEntry c x P m i = none := Option.map_eq_none_iff.1 e
            rw [← hx.2.2 i, fill, e]; rfl
          simp [this]
      · have : fillingLaw none {G} = 0 := by simp [fillingLaw, Ne.symm hG]
        simp [this]
    | some n =>
      rw [fillingLaw_some, fillingLaw_some]
      by_cases hG : G.1 = n
      · by_cases hv : (v i).1 = n
        · rw [ite_eq_left hG, ite_eq_left hv]
          convert swap_le h1 h2 h3 hc hs hP m N k B I v i n (fun h hh => (hB h hh i).trans ho) G hG
        · have : event c P m N k B I v = ∅ := by
            refine eq_empty_of_forall_notMem fun x hx => hv ?_
            rw [← hx.2.2 i]
            exact fill_size ((hB (cutHeader N (header c P m x)) hx.2.1 i).trans ho)
          simp [this]
      · simp [hG]

theorem fixed_measure : ((pairLaw P).restrict {x | c.Realized x P m ∧ rawChartKey c x P m = k}).map (fun x => (header c P m x, fun i : I => fill c P m x i)) =
    (((pairLaw P).restrict {x | c.Realized x P m ∧ rawChartKey c x P m = k}).map (header c P m)) ⊗ₘ fillKernel I := by
  have hprob : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P505.ring_law (by linarith)
  set E := {x | c.Realized x P m ∧ rawChartKey c x P m = k}
  set ν := (pairLaw P).restrict E
  have hF' : Measurable fun x => fun i : I => fill c P m x i := measurable_pi_iff.2 fun i : I => (measurable_pi_apply (i : ℕ)).comp hF
  have hK : ∀ v, Measurable fun h => fillKernel I h {v} := fun v => (fillKernel I).measurable_coe (measurableSet_singleton v)
  -- one value of the fillings
  have key : ∀ v : I → S08.Filling, (ν.restrict ((fun x => fun i : I => fill c P m x i) ⁻¹' {v})).map (header c P m) =
      (ν.map (header c P m)).withDensity fun h => fillKernel I h {v} := by
    intro v
    have hfin : IsFiniteMeasure ((ν.map (header c P m)).withDensity fun h => fillKernel I h {v}) := by
      refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top (ν.map (header c P m)) univ) ?_)
      calc _ ≤ ∫⁻ _, 1 ∂ν.map (header c P m) := lintegral_mono fun h => prob_le_one
        _ = _ := by simp
    refine header_ext fun N => Measure.ext fun B hB => ?_
    have hcut := cutHeader_measurable N
    rw [Measure.map_apply hcut hB, Measure.map_apply hcut hB, Measure.map_apply hH (hcut hB), withDensity_apply _ (hcut hB),
      Measure.restrict_apply (hH (hcut hB)), Measure.restrict_apply ((hH (hcut hB)).inter (hF' (measurableSet_singleton v))),
      setLIntegral_map (hcut hB) (hK v) hH]
    -- split by the perimeters
    let R : Header → I → Option ℕ := fun h i => h.2 i
    have hR : Measurable R := measurable_pi_iff.2 fun i => (measurable_pi_apply (i : ℕ)).comp measurable_snd
    let Bo : (I → Option ℕ) → Set Header := fun o => B ∩ R ⁻¹' {o}
    have hBo : ∀ o, MeasurableSet (Bo o) := fun o => hB.inter (hR (measurableSet_singleton o))
    have hd : Pairwise (Function.onFun Disjoint fun o => header c P m ⁻¹' (cutHeader N ⁻¹' Bo o)) := by
      intro o o' h
      exact disjoint_left.2 fun x x1 x2 => h (x1.2.symm.trans x2.2)
    have hU : header c P m ⁻¹' (cutHeader N ⁻¹' B) = ⋃ o, header c P m ⁻¹' (cutHeader N ⁻¹' Bo o) := by
      ext x
      simp only [mem_iUnion, mem_preimage, Bo, mem_inter_iff, mem_singleton_iff, exists_and_left, exists_eq', and_true]
    have hEv : ∀ o, header c P m ⁻¹' (cutHeader N ⁻¹' Bo o) ∩ (fun x => fun i : I => fill c P m x i) ⁻¹' {v} ∩ E = event c P m N k (Bo o) I v := by
      intro o
      ext x
      simp only [event, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, funext_iff, E]
      tauto
    rw [hU, lintegral_iUnion (fun o => hH (hcut (hBo o))) hd]
    have e : (⋃ o, header c P m ⁻¹' (cutHeader N ⁻¹' Bo o)) ∩ (fun x => fun i : I => fill c P m x i) ⁻¹' {v} ∩ E =
        ⋃ o, event c P m N k (Bo o) I v := by
      rw [iUnion_inter, iUnion_inter]; exact iUnion_congr hEv
    rw [e, measure_iUnion]
    · refine tsum_congr fun o => ?_
      rw [event_product h1 h2 h3 hc hs hP m k hE hH hF I N o (hBo o) (fun h hh i => congrFun hh.2 i) v]
      rw [setLIntegral_congr_fun (g := fun _ => ∏ i : I, fillingLaw (o i) {v i}) (hH (hcut (hBo o))) (fun x hx => by
        dsimp only
        rw [fillKernel_apply]
        refine Finset.prod_congr rfl fun i _ => ?_
        have : (header c P m x).2 i = o i := congrFun hx.2 i
        rw [this])]
      rw [setLIntegral_const, mul_comm, Measure.restrict_apply (hH (hcut (hBo o)))]
      congr 2
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, E]
      tauto
    · intro o o' h
      exact disjoint_left.2 fun x x1 x2 => h (x1.2.1.2.symm.trans x2.2.1.2)
    · intro o
      rw [← hEv o]
      exact ((hH (hcut (hBo o))).inter (hF' (measurableSet_singleton v))).inter hE
  refine Measure.ext_prod fun {A V} hA hV => ?_
  have hp := hH.prodMk hF'
  rw [Measure.map_apply hp (hA.prod hV), Measure.compProd_apply_prod hA hV]
  have e2 : ∀ h, fillKernel I h V = ∑' v : V, fillKernel I h {v.1} := fun h => by
    rw [← measure_biUnion (to_countable V) (fun a _ b _ hab => disjoint_singleton.2 hab) (fun _ _ => measurableSet_singleton _), biUnion_of_singleton]
  simp only [e2]
  rw [lintegral_tsum fun v : V => (hK v.1).aemeasurable]
  have e3 : (fun x => (header c P m x, fun i : I => fill c P m x i)) ⁻¹' A ×ˢ V =
      ⋃ v : V, header c P m ⁻¹' A ∩ (fun x => fun i : I => fill c P m x i) ⁻¹' {v.1} := by
    ext x; simp
  rw [e3, measure_iUnion]
  · refine tsum_congr fun v => ?_
    have := congrArg (fun ρ : Measure Header => ρ A) (key v.1)
    rwa [Measure.map_apply hH hA, Measure.restrict_apply (hH hA), withDensity_apply _ hA] at this
  · intro v v' h
    exact disjoint_left.2 fun x x1 x2 => h (Subtype.ext (x1.2.symm.trans x2.2))
  · exact fun v => (hH hA).inter (hF' (measurableSet_singleton _))

/-- Bounded tests. -/
theorem fixed_law {Ψ : Header × (I → S08.Filling) → ℝ} (hΨ : Measurable Ψ) {b : ℝ} (hb : ∀ e, |Ψ e| ≤ b) :
    ∫ x in {x | c.Realized x P m ∧ rawChartKey c x P m = k}, Ψ (header c P m x, fun i : I => fill c P m x i) ∂pairLaw P =
      ∫ x in {x | c.Realized x P m ∧ rawChartKey c x P m = k}, ∫ d, Ψ (header c P m x, d) ∂fillingsLaw I (header c P m x).2 ∂pairLaw P := by
  have hprob : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P505.ring_law (by linarith)
  have hF' : Measurable fun x => fun i : I => fill c P m x i := measurable_pi_iff.2 fun i : I => (measurable_pi_apply (i : ℕ)).comp hF
  have e := fixed_measure h1 h2 h3 hc hs hP m k hE hH hF I
  have e1 := integral_map (μ := (pairLaw P).restrict {x | c.Realized x P m ∧ rawChartKey c x P m = k}) (hH.prodMk hF').aemeasurable
    (hΨ.aestronglyMeasurable (μ := _))
  rw [← e1, e, Measure.integral_compProd]
  · rw [integral_map hH.aemeasurable]
    · rfl
    · exact (hΨ.stronglyMeasurable.integral_kernel_prod_right' (κ := fillKernel I)).aestronglyMeasurable
  · exact .of_bound hΨ.aestronglyMeasurable b (.of_forall hb)

end
end CriticalFK.P2119
