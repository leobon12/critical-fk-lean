import CriticalFK.P31HalfUniform

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma halfTruncation_window (μ : Measure ℝ) {ν : Measure JumpSpace}
    (hfin : ∀ (n : ℕ) (t : ℝ≥0),
      ∫⁻ z in Iic t ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν ≠ ⊤)
    (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    halfTruncation μ ν n t - halfTruncation μ ν n s =
      (∫⁻ z in Ioc s t ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν).toReal -
        ((t - s : ℝ≥0) : ℝ) * ∑ k ∈ Finset.range n, bandMean μ (shell k) := by
  have h : ∫⁻ z in Iic t ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν =
      (∫⁻ z in Iic s ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν) +
        ∫⁻ z in Ioc s t ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν := by
    rw [← Iic_union_Ioc_eq_Iic hst, union_prod,
      lintegral_union (measurableSet_Ioc.prod measurableSet_Ioi)]
    exact Disjoint.set_prod_left (Iic_disjoint_Ioc le_rfl) _ _
  have h1 := hfin n t
  rw [h, ENNReal.add_ne_top] at h1
  unfold halfTruncation
  rw [h, ENNReal.toReal_add h1.1 h1.2, NNReal.coe_sub hst]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Measure JumpSpace} {κ r : ℝ}

theorem half_indep (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod (halfMeasure κ r)) P)
    (hm : Measurable N) (hκ : 0 ≤ κ) (hr0 : 0 < r) (hr2 : r < 2) :
    HasIndepIncrements (fun t ω => halfLimit (halfMeasure κ r) (N ω) t) P := by
  intro k t ht
  let S : Fin k → Set JumpSpace := fun i => Ioc (t i.castSucc) (t i.succ) ×ˢ univ
  have hSm : ∀ i, MeasurableSet (S i) := fun i => measurableSet_Ioc.prod .univ
  have hd : Pairwise (Function.onFun Disjoint S) := by
    have key : ∀ i j : Fin k, i < j → Disjoint (S i) (S j) := fun i j hij => by
      refine disjoint_left.mpr fun x hi hj => ?_
      have h1 : t i.succ ≤ t j.castSucc := ht (Fin.succ_le_castSucc_iff.mpr hij)
      exact (hi.1.2.trans h1).not_gt hj.1.1
    intro i j hij
    rcases hij.lt_or_gt with h | h
    exacts [key i j h, (key j i h).symm]
  have hi := MoT.POIA.iIndepFun_restrict hN hm.aemeasurable hSm hd
  let g : Fin k → Measure JumpSpace → ℝ := fun i ν => limUnder atTop fun n =>
    (∫⁻ z in univ ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν).toReal -
      ((t i.succ - t i.castSucc : ℝ≥0) : ℝ) *
        ∑ j ∈ Finset.range n, bandMean (halfMeasure κ r) (shell j)
  have hgm : ∀ i, Measurable (g i) := fun i =>
    (StronglyMeasurable.limUnder fun n =>
      (((MoT.Pf.S27_F1.measurable_setLInt (.prod .univ measurableSet_Ioi)).ennreal_toReal).sub_const _).stronglyMeasurable).measurable
  refine (hi.comp g hgm).congr fun i => ?_
  filter_upwards [half_uniform hN hm hκ hr0 hr2, half_good_ae hN hm hκ hr0]
    with ω hu hfin
  have h1 : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_lt_succ (i := i)).le
  have ha := (hu (t i.succ)).tendsto_at (mem_Iic.mpr le_rfl)
  have hb := (hu (t i.castSucc)).tendsto_at (mem_Iic.mpr le_rfl)
  have h2 : ∀ n, (∫⁻ z in univ ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2
      ∂(N ω).restrict (S i)) =
      ∫⁻ z in Ioc (t i.castSucc) (t i.succ) ×ˢ Ioi (cutoff n),
        ENNReal.ofReal z.2 ∂N ω := by
    intro n
    rw [Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Ioi)]
    simp only [S, prod_inter_prod, univ_inter, inter_univ]
  change g i ((N ω).restrict (S i)) = _
  exact ((ha.sub hb).congr fun n => by rw [h2, halfTruncation_window _ hfin.1 n h1]).limUnder_eq

lemma poisson_time_shift {μ : Measure ℝ} [SigmaFinite μ]
    (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod μ) P) (s : ℝ≥0) :
    MoT.Lev.IsPoisson (fun ω => MoT.Pf.S27_F1.shiftM s (N ω))
      (MoT.Lev.leb.prod μ) P := by
  have h := MoT.POIA.isPoisson_map (MoT.POIA.isPoisson_restrict hN
    (measurableSet_Ioi.prod .univ : MeasurableSet (Ioi s ×ˢ (univ : Set ℝ))))
      (MoT.Pf.S27_F1.measurable_shift_point s)
  have he : ((MoT.Lev.leb.prod μ).restrict (Ioi s ×ˢ univ)).map
      (fun q => (q.1 - s, q.2)) = MoT.Lev.leb.prod μ := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    change ((MoT.Lev.leb.restrict (Ioi s)).prod μ).map (Prod.map (fun v => v - s) id) = _
    have hs : Measurable fun v : ℝ≥0 => v - s := measurable_id.sub_const s
    exact (Measure.map_prod_map _ _ hs measurable_id).symm.trans
      (by rw [MoT.Pf.S27_F1.leb_shift, Measure.map_id])
  rwa [he] at h

theorem half_stat (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod (halfMeasure κ r)) P)
    (hm : Measurable N) (hκ : 0 ≤ κ) (hr0 : 0 < r) (hr2 : r < 2)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IdentDistrib (fun ω => halfLimit (halfMeasure κ r) (N ω) t -
      halfLimit (halfMeasure κ r) (N ω) s)
      (fun ω => halfLimit (halfMeasure κ r) (N ω) (t - s)) P P := by
  have h := poisson_time_shift hN s
  have hm' := (MoT.Pf.S27_F1.measurable_shiftM s).comp hm
  have hi := (MoT.POIA.identDistrib h hN hm'.aemeasurable hm.aemeasurable).comp
    (measurable_halfLimit (halfMeasure κ r) (t - s))
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq ?_ ?_).symm hi
  · exact ((measurable_halfLimit _ _).comp hm').aemeasurable
  filter_upwards [half_uniform hN hm hκ hr0 hr2, half_good_ae hN hm hκ hr0]
    with ω hu hfin
  have ha := (hu t).tendsto_at (mem_Iic.mpr le_rfl)
  have hb := (hu s).tendsto_at (mem_Iic.mpr le_rfl)
  change halfLimit (halfMeasure κ r) (MoT.Pf.S27_F1.shiftM s (N ω)) (t - s) = _
  refine ((ha.sub hb).congr fun n => ?_).limUnder_eq
  rw [halfTruncation_window _ hfin.1 n hst]
  unfold halfTruncation
  have hs := MoT.Pf.S27_F1.setLInt_shiftM s (t - s) n (N ω)
  change (∫⁻ z in Iic (t - s) ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2
    ∂MoT.Pf.S27_F1.shiftM s (N ω)) = _ at hs
  rw [hs, add_tsub_cancel_of_le hst]
  rfl

theorem half_zero (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod (halfMeasure κ r)) P)
    (hm : Measurable N) (hκ : 0 ≤ κ) (hr0 : 0 < r) (hr2 : r < 2) :
    ∀ᵐ ω ∂P, halfLimit (halfMeasure κ r) (N ω) 0 = 0 := by
  filter_upwards [half_uniform hN hm hκ hr0 hr2, half_poisson_zero_time hN hm]
    with ω hu hzero
  have hz : ∀ n, halfTruncation (halfMeasure κ r) (N ω) n 0 = 0 := by
    intro n
    have h0 : N ω (Iic 0 ×ˢ Ioi (cutoff n)) = 0 :=
      measure_mono_null (prod_mono (by simp) (subset_univ _)) hzero
    simp [halfTruncation, Measure.restrict_eq_zero.mpr h0]
  exact tendsto_nhds_unique ((hu 0).tendsto_at (mem_Iic.mpr le_rfl))
    (by simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

theorem half_levy (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod (halfMeasure κ r)) P)
    (hm : Measurable N) (hκ : 0 ≤ κ) (hr0 : 0 < r) (hr2 : r < 2) :
    MoT.Lev.IsLevy (fun t ω => halfLimit (halfMeasure κ r) (N ω) t) P where
  meas t := ((measurable_halfLimit _ t).comp hm).aemeasurable
  zero := half_zero hN hm hκ hr0 hr2
  indep := half_indep hN hm hκ hr0 hr2
  stat _ _ hst := half_stat hN hm hκ hr0 hr2 hst
  cadlag := half_cadlag hN hm hκ hr0 hr2

end CriticalFK.P31
