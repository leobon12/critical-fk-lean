import CriticalFK.P158Pay
import CriticalFK.P149CornerLaw
import CriticalFK.P156Uniform
import CriticalFK.S10Checks
import IGBlueprint.Lib.N25_2

/-! The mean of the exponential of minus the total area of the children is at most that
of the node itself. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P158
open S07 P156

variable {c s : ℝ} {Q : Measure (RecursiveInput × ST3.LoopCollection)}

/-- The total area is unchanged under conformal changes. -/
theorem ar_inv {d d' : S05.D} {f : ℂ → ℂ} (h' : S05.DiskDataSupported d'.1)
    (hc : ContinuousOn f (Metric.closedBall 0 1))
    (he : (d.1.2.1 : Measure ℂ) = (d'.1.2.1 : Measure ℂ).map f) : ar d = ar d' := by
  have hr : (d'.1.2.1 : Measure ℂ).restrict (Metric.closedBall 0 1) = d'.1.2.1 :=
    Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 h'.1 |>.mono fun x hx => by
      simpa using hx)
  have hf : AEMeasurable f (d'.1.2.1 : Measure ℂ) := by
    rw [← hr]; exact hc.aemeasurable Metric.isClosed_closedBall.measurableSet
  unfold ar Measure.real
  rw [he, Measure.map_apply_of_aemeasurable hf .univ, preimage_univ]

theorem inv_of (g : ℝ → ℝ≥0∞) : S05.RootInvariant 2 fun d : S05.D => g (ar d) :=
  fun _ _ _ _ h' _ hc _ he _ => congrArg g (ar_inv h' hc he)

/-- The test function. -/
def tst (d : S05.D) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-ar d))

lemma meas_tst : Measurable tst := (Real.measurable_exp.comp meas_ar.neg).ennreal_ofReal
lemma tst_le (d : S05.D) : tst d ≤ 1 := by
  rw [tst, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by linarith [ar_nonneg d]))

lemma mpar : Measurable fun b : CriticalBranch => b.parent.disk := by
  have hB : Measurable (fun b : CriticalBranch => (b.parent, b.exploration)) := comap_measurable _
  have hC : Measurable (fun c : S05.Component S05.D => (c.disk, c.chart, c.source, c.target,
    c.prime, c.boundary)) := comap_measurable _
  exact (hC.comp hB.fst).fst

lemma nd_aem (hT : TreeMarkedLaw s Q c) (a : List ℕ) : AEMeasurable (nd c a) (Q.restrict (Lb c a)) :=
  mpar.comp_aemeasurable (aem_branch hT a)

lemma length_aem (hT : TreeMarkedLaw s Q c) (a : List ℕ) :
    AEMeasurable (fun w => nodeLength s c w a) (Q.restrict (Lb c a)) := by
  induction a using List.reverseRecOn with
  | nil => exact aemeasurable_const
  | append_singleton a k _ =>
    simp only [nodeLength_snoc]
    refine ((measurable_jumpSize k).comp_aemeasurable (aem_pth hT a)).mono_measure ?_
    rw [Lb_snoc]
    exact Measure.restrict_mono inter_subset_right le_rfl

lemma len_pos (hs : 0 < s) (a : List ℕ) {w : RecursiveInput × ST3.LoopCollection}
    (hw : w ∈ Lb c a) : 0 < nodeLength s c w a := by
  induction a using List.reverseRecOn with
  | nil => exact hs
  | append_singleton a k _ =>
    rw [Lb_snoc] at hw
    rw [nodeLength_snoc, jumpSize_lj]; exact abs_pos.2 hw.1

lemma snoc_restrict (hT : TreeMarkedLaw s Q c) (a : List ℕ) (k : ℕ) :
    (Q.restrict (Lb c a)).restrict (pth c a ⁻¹' {v | lj k v ≠ 0}) = Q.restrict (Lb c (a ++ [k])) := by
  rw [Measure.restrict_restrict₀ ((aem_pth hT a).nullMeasurable (measurableSet_lj k)), Lb_snoc]; rfl

/-- The law of the disk of one node. -/
theorem node_law (hs : 0 < s) (hT : TreeMarkedLaw s Q c) (h0 : Q.map Prod.fst = recursiveInputLaw s c) (a : List ℕ)
    {f : S05.D → ℝ≥0∞} (mf : Measurable f) (hf : S05.RootInvariant 2 f) (hf1 : ∀ d, f d ≤ 1) :
    ∫⁻ w, f (nd c a w) ∂Q.restrict (Lb c a) =
      ∫⁻ w, ∫⁻ d, f d ∂S05.K 2 (nodeLength s c w a) ∂Q.restrict (Lb c a) := by
  induction a using List.reverseRecOn with
  | nil =>
    have : IsProbabilityMeasure (IGBlueprint.gffLaw IGBlueprint.dWin (fun _ => c)) :=
      IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw
        (LQGMetric.zbAdmissible_of_isBounded S10.round_isJordanWindow.2)
        (continuousOn_const.locallyIntegrableOn IGBlueprint.dWin.isOpen.measurableSet)
    have hu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    have ht : IsProbabilityMeasure freshTreeUniforms := by unfold freshTreeUniforms; infer_instance
    have hk : IsProbabilityMeasure (S05.K 2 s) := by
      refine (Measure.isProbabilityMeasure_map_iff (measurable_fst (β := ℂ)).aemeasurable).1 ?_
      rw [K_fst hs]; exact P101.disk_prob (Or.inr rfl) s
    have : IsProbabilityMeasure (recursiveInputLaw s c) := by unfold recursiveInputLaw; infer_instance
    have hr : (recursiveInputLaw s c).map Prod.fst = S05.K 2 s := by
      unfold recursiveInputLaw; exact Measure.map_fst_prod.trans (by simp)
    have hq : Q univ = 1 := by
      have := congrArg (fun m : Measure RecursiveInput => m univ) h0
      simpa [Measure.map_apply measurable_fst .univ] using this
    rw [Lb_nil, Measure.restrict_univ]
    change ∫⁻ w, f w.1.1 ∂Q = ∫⁻ w, ∫⁻ d, f d ∂S05.K 2 s ∂Q
    have mf' : Measurable fun x : RecursiveInput => f x.1 := mf.comp measurable_fst
    rw [lintegral_const, hq, mul_one, ← hr, lintegral_map mf measurable_fst, ← h0,
      lintegral_map mf' measurable_fst]
  | append_singleton a k _ =>
    have h := cyl hT a {k} (measurableSet_lj k) (fun v hv i hi => by
      rw [Finset.mem_singleton.1 hi]; exact hv) mf hf hf1
    rw [snoc_restrict hT] at h
    simpa only [Finset.prod_singleton, nodeLength_snoc] using h

theorem node_laplace (hs : 0 < s) (hT : TreeMarkedLaw s Q c) (h0 : Q.map Prod.fst = recursiveInputLaw s c)
    (a : List ℕ) : ∫⁻ w, tst (nd c a w) ∂Q.restrict (Lb c a) =
      ∫⁻ w, ENNReal.ofReal (phi (nodeLength s c w a ^ 2)) ∂Q.restrict (Lb c a) := by
  rw [node_law hs hT h0 a meas_tst (inv_of fun x => ENNReal.ofReal (Real.exp (-x))) tst_le]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem₀ (nodes_ok hT a).1] with w hw
  exact K_laplace (len_pos hs a hw)

theorem no_atom (hs : 0 < s) (hT : TreeMarkedLaw s Q c) (h0 : Q.map Prod.fst = recursiveInputLaw s c)
    (a : List ℕ) (x : ℝ) : ∀ᵐ w ∂Q.restrict (Lb c a), ar (nd c a w) ≠ x := by
  have mg : Measurable fun y : ℝ => if y = x then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_singleton x) measurable_const measurable_const
  have mf : Measurable fun d : S05.D => if ar d = x then (1 : ℝ≥0∞) else 0 := mg.comp meas_ar
  have h := node_law hs hT h0 a mf (inv_of fun y => if y = x then 1 else 0) fun d => by
    split_ifs <;> simp
  have h2 : ∫⁻ w, ∫⁻ d, (if ar d = x then (1 : ℝ≥0∞) else 0) ∂S05.K 2 (nodeLength s c w a)
      ∂Q.restrict (Lb c a) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem₀ (nodes_ok hT a).1] with w hw
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [K_atom (len_pos hs a hw) x] with d hd
    exact ite_eq_right hd
  have hm : AEMeasurable (fun w => if ar (nd c a w) = x then (1 : ℝ≥0∞) else 0) (Q.restrict (Lb c a)) :=
    mf.comp_aemeasurable (nd_aem hT a)
  filter_upwards [(lintegral_eq_zero_iff' hm).1 (h.trans h2)] with w hw he
  have : (if ar (nd c a w) = x then (1 : ℝ≥0∞) else 0) = 0 := hw
  rw [ite_eq_left he] at this
  exact one_ne_zero this

/-! ### All children -/

/-- The product of the tests over the first `n` labels. -/
def Cn (c : ℝ) (a : List ℕ) (n : ℕ) (w : RecursiveInput × ST3.LoopCollection) : ℝ≥0∞ :=
  ∏ k ∈ Finset.range n, if lj k (pth c a w) ≠ 0 then tst (nd c (a ++ [k]) w) else 1

/-- The same with means. -/
def Rn (n : ℕ) (v : CornerPath) : ℝ≥0∞ := ∏ k ∈ Finset.range n, ENNReal.ofReal (phi (jumpSize v k ^ 2))

lemma mphi : Measurable fun x : ℝ => phi (x ^ 2) := by
  have h : Continuous fun x : ℝ => phi (x ^ 2) :=
    phi_cont.comp_continuous (by fun_prop) fun x => sq_nonneg x
  exact h.measurable

lemma meas_Rn (n : ℕ) : Measurable (Rn n) :=
  Finset.measurable_prod _ fun k _ => (mphi.comp (measurable_jumpSize k)).ennreal_ofReal

lemma anti_prod {g : ℕ → ℝ≥0∞} (hg : ∀ k, g k ≤ 1) : Antitone fun n => ∏ k ∈ Finset.range n, g k :=
  antitone_nat_of_succ_le fun n => by
    rw [Finset.prod_range_succ]; exact mul_le_of_le_one_right' (hg n)

lemma Rn_anti (v : CornerPath) : Antitone fun n => Rn n v :=
  anti_prod fun k => by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (phi_le_one (sq_nonneg _))

/-- The labels below `n` which are jumps. -/
def Bs (n : ℕ) (S : Finset ℕ) : Set CornerPath := {v | (Finset.range n).filter (fun k => lj k v ≠ 0) = S}

lemma meas_Bs (n : ℕ) (S : Finset ℕ) : MeasurableSet (Bs n S) := by
  have e : Bs n S = ⋂ k, {v | (k < n ∧ lj k v ≠ 0) ↔ k ∈ S} := by
    ext v; simp only [Bs, mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_range, mem_iInter]
  rw [e]
  refine .iInter fun k => ?_
  by_cases hk : k ∈ S <;> by_cases hn : k < n <;> simp only [hk, hn, true_and, false_and, iff_true,
    iff_false]
  · exact measurableSet_lj k
  · exact .const _
  · exact (measurableSet_lj k).compl
  · exact .const _

theorem children_mean (hT : TreeMarkedLaw s Q c) (a : List ℕ) (n : ℕ) :
    ∫⁻ w, Cn c a n w ∂Q.restrict (Lb c a) = ∫⁻ w, Rn n (pth c a w) ∂Q.restrict (Lb c a) := by
  have hU : ⋃ S, pth c a ⁻¹' Bs n S = univ := eq_univ_of_forall fun w => mem_iUnion.2 ⟨_, rfl⟩
  have hN : ∀ S, NullMeasurableSet (pth c a ⁻¹' Bs n S) (Q.restrict (Lb c a)) := fun S =>
    (aem_pth hT a).nullMeasurable (meas_Bs n S)
  have hd : Pairwise (Function.onFun (AEDisjoint (Q.restrict (Lb c a))) fun S => pth c a ⁻¹' Bs n S) :=
    fun S S' h => (disjoint_left.2 fun w h1 h2 => h (h1.symm.trans h2)).aedisjoint
  have key : ∀ f : RecursiveInput × ST3.LoopCollection → ℝ≥0∞, ∫⁻ w, f w ∂Q.restrict (Lb c a) =
      ∑' S, ∫⁻ w in pth c a ⁻¹' Bs n S, f w ∂Q.restrict (Lb c a) := fun f => by
    rw [← lintegral_iUnion₀ hN hd, hU, Measure.restrict_univ]
  rw [key, key]
  refine tsum_congr fun S => ?_
  have hB : ∀ v ∈ Bs n S, ∀ k ∈ S, lj k v ≠ 0 := fun v hv k hk => by
    rw [← (hv : _ = S)] at hk; exact (Finset.mem_filter.1 hk).2
  have h := cyl hT a S (meas_Bs n S) hB meas_tst (inv_of fun x => ENNReal.ofReal (Real.exp (-x))) tst_le
  refine Eq.trans (lintegral_congr_ae ?_) (h.trans (lintegral_congr_ae ?_))
  · filter_upwards [ae_restrict_mem₀ (hN S)] with w hw
    have hw' : (Finset.range n).filter (fun k => lj k (pth c a w) ≠ 0) = S := hw
    rw [Cn, ← hw', Finset.prod_filter]
  · filter_upwards [ae_restrict_mem₀ (hN S)] with w hw
    have hw' : (Finset.range n).filter (fun k => lj k (pth c a w) ≠ 0) = S := hw
    rw [Rn, ← hw', Finset.prod_filter]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : lj k (pth c a w) ≠ 0
    · rw [ite_eq_left hk]
      exact K_laplace (by rw [jumpSize_lj]; exact abs_pos.2 hk)
    · rw [ite_eq_right hk, jumpSize_lj, not_not.1 hk]; simp [phi_zero]

/-- **The corner inequality at one node.** -/
theorem corner_node (hs : 0 < s) (hT : TreeMarkedLaw s Q c) [IsProbabilityMeasure Q] (a : List ℕ) :
    ⨅ n, ∫⁻ w, Rn n (pth c a w) ∂Q.restrict (Lb c a) ≤
      ∫⁻ w, ENNReal.ofReal (phi (nodeLength s c w a ^ 2)) ∂Q.restrict (Lb c a) := by
  have h1 : L5_1 := P149.L5_1_of
  have hX := aem_pth hT a
  have mP : Measurable Pj := Measurable.iInf fun n => meas_Rn n
  have hR : ∀ n, AEMeasurable (fun w => Rn n (pth c a w)) (Q.restrict (Lb c a)) := fun n =>
    (meas_Rn n).comp_aemeasurable hX
  rw [← lintegral_iInf' hR (.of_forall fun w => Rn_anti _) (by simp [Rn])]
  change ∫⁻ w, Pj (pth c a w) ∂Q.restrict (Lb c a) ≤ _
  rw [← lintegral_map' mP.aemeasurable hX]
  change ∫⁻ v, _ ∂(Q.restrict (Lb c a)).map (fun w => branchPath (jumpBranch c w a)) ≤ _
  rw [(hT a _ (Lb_past c a) (nodes_ok hT a).2).2.2.1]
  refine (Measure.lintegral_bind ((measurable_uniform h1).comp_aemeasurable (length_aem hT a))
    mP.aemeasurable).trans_le (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem₀ (nodes_ok hT a).1] with w hw
  have hl := len_pos hs a hw
  change ∫⁻ v, Pj v ∂uniformSplitLaw (nodeLength s c w a) ≤ _
  rw [uniform_lint h1 _ mP]
  have hb : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), ∫⁻ v, Pj v ∂cornerLaw
      (nodeLength s c w a * u, nodeLength s c w a * (1 - u)) ≤
      ENNReal.ofReal (phi (nodeLength s c w a ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hz := split_mem hl hu
    have h := corner_ineq h1.1 hz (h1.2 _ hz).1 (h1.2 _ hz).2.1
    refine h.trans_eq ?_
    rw [pr]; congr 3; ring
  refine (lintegral_mono_ae hb).trans ?_
  simp

/-- **The key inequality.** -/
theorem key_ineq (hs : 0 < s) (hT : TreeMarkedLaw s Q c) (h0 : Q.map Prod.fst = recursiveInputLaw s c)
    [IsProbabilityMeasure Q] (a : List ℕ) :
    ⨅ n, ∫⁻ w, Cn c a n w ∂Q.restrict (Lb c a) ≤ ∫⁻ w, tst (nd c a w) ∂Q.restrict (Lb c a) := by
  simp only [children_mean hT a]
  exact (corner_node hs hT a).trans_eq (node_laplace hs hT h0 a).symm

lemma aem_Cn (hT : TreeMarkedLaw s Q c) (a : List ℕ) (n : ℕ) :
    AEMeasurable (Cn c a n) (Q.restrict (Lb c a)) := by
  unfold Cn
  refine Finset.aemeasurable_fun_prod _ fun k _ => ?_
  have hA : NullMeasurableSet (pth c a ⁻¹' {v | lj k v ≠ 0}) (Q.restrict (Lb c a)) :=
    (aem_pth hT a).nullMeasurable (measurableSet_lj k)
  rw [← Measure.restrict_univ (μ := Q.restrict (Lb c a)), ← union_compl_self (pth c a ⁻¹' {v | lj k v ≠ 0}),
    aemeasurable_union_iff]
  constructor
  · refine AEMeasurable.congr (f := fun w => tst (nd c (a ++ [k]) w)) ?_ ?_
    · rw [snoc_restrict hT]; exact meas_tst.comp_aemeasurable (nd_aem hT _)
    · filter_upwards [ae_restrict_mem₀ hA] with w hw
      exact (ite_eq_left hw).symm
  · refine AEMeasurable.congr (f := fun _ => 1) aemeasurable_const ?_
    filter_upwards [ae_restrict_mem₀ hA.compl] with w hw
    exact (ite_eq_right hw).symm

/-- **Equality**, once the areas of the children do not exceed that of the node. -/
theorem key_eq (hs : 0 < s) (hT : TreeMarkedLaw s Q c) (h0 : Q.map Prod.fst = recursiveInputLaw s c)
    [IsProbabilityMeasure Q] (a : List ℕ)
    (hle : ∀ᵐ w ∂Q.restrict (Lb c a), ∀ n, tst (nd c a w) ≤ Cn c a n w) :
    ∀ᵐ w ∂Q.restrict (Lb c a), tst (nd c a w) = ⨅ n, Cn c a n w := by
  have hf : ∫⁻ w, tst (nd c a w) ∂Q.restrict (Lb c a) ≠ ∞ := by
    refine ((lintegral_mono fun w => tst_le _).trans_lt ?_).ne
    simp
  refine ae_eq_of_ae_le_of_lintegral_le (hle.mono fun w h => le_iInf h) hf
    (AEMeasurable.iInf fun n => aem_Cn hT a n) ?_
  exact (le_iInf fun n => lintegral_mono fun w => iInf_le _ n).trans (key_ineq hs hT h0 a)

end CriticalFK.P158
