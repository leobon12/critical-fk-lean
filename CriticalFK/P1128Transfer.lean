import CriticalFK.P1128Scalar
import CriticalFK.P1074Plan

/-! P1128: transfer of the scalar law to a sample with the full Gibbs law. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical
namespace CriticalFK.P1128
open S10 P801 P1074

/-- `nodeGap` as a function of the field and of any hierarchy. -/
def treeGap (U : Window) (s : Address) (E : Set (Window × ℝ)) (φ : Test U)
    (p : Fld U × Hierarchy) : ℂ :=
  if p.2.active s ∧ p.2.state s ∈ E ∧ tsupport φ ⊆ points (p.2.state s).1
    then gap φ (p.2.state s) p.1 else 0

theorem treeGap_disk (U : Window) (s : Address) (E : Set (Window × ℝ)) (φ : Test U)
    (c : ℝ) (h : Fld U) :
    treeGap U s E φ (h, diskHierarchy U c h) = nodeGap U s E φ c h := by
  have hs : (diskHierarchy U c h).state s = P38.nodeState U c h s := by
    rw [← P38.s43_nodeState]; rfl
  have ha : (diskHierarchy U c h).active s ↔ P38.ActiveNode U c h s := by
    rw [← P38.s43_activeNode]
    exact decide_eq_true_iff
  unfold treeGap nodeGap
  rw [hs]
  exact if_congr (and_congr_left' ha) rfl rfl

theorem measurable_state (s : Address) : Measurable fun T : Hierarchy => T.state s :=
  (measurable_pi_apply s).comp measurable_fst

theorem measurable_flag (s : Address) : Measurable fun T : Hierarchy => T.2.2 s :=
  (measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)

theorem gap_smul {U : Window} (φ : Test U) (t : ℝ) (p : Window × ℝ) (h : Fld U) :
    gap (t • φ) p h = cis (t * h φ) -
      charGaussian (t * (p.2 * ∫ z, φ z)) (t ^ 2 * greenCov (points p.1) φ φ) := by
  have h1 : ((t • φ : Test U) : ℂ → ℝ) = fun z => t * φ z := by
    funext z; rfl
  have h2 : greenCov (points p.1) (t • φ : Test U) (t • φ : Test U) =
      t ^ 2 * greenCov (points p.1) φ φ := by
    rw [h1]; exact Lib.N29_7.Limit.zeroGFFTestCov_smul_any _ _ _
  unfold gap
  rw [h2, h1, map_smul, smul_eq_mul, integral_const_mul]
  congr 2
  ring

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {c : ℝ}
  {h : Ω → Fld U} {T : Ω → Hierarchy}

theorem ae_state_le (hF : S43.U6_1a) (hT : HasFullGibbsLaw P U c h T) (s : Address) :
    ∀ᵐ ω ∂P, nodeWindow (T ω) s ≤ U := by
  have hd : Measurable fun k : Fld U => (k, diskHierarchy U c k) :=
    measurable_id.prodMk (measurable_diskHierarchy hF U c)
  have hS : MeasurableSet {p : Fld U × Hierarchy | (p.2.state s).1 ≤ U} :=
    ((measurable_state s).comp measurable_snd).fst (Lib.N25_1.measurableSet_le_window U)
  have hl : ∀ᵐ p ∂P.map (fun ω => (h ω, T ω)), (p.2.state s).1 ≤ U := by
    rw [show P.map (fun ω => (h ω, T ω)) = fullGibbsLaw U c from hT.2.2]
    refine (ae_map_iff hd.aemeasurable hS).2 (ae_of_all _ fun k => ?_)
    show (S43.nodeState U c k s).1 ≤ U
    rw [P38.s43_nodeState]
    exact P38.node_domain_subset_root U c k s
  exact (ae_map_iff (hT.1.prodMk hT.2.1).aemeasurable hS).1 hl

theorem integral_treeGap (hF : S43.U6_1a) (hU : S43.BoundedDisk U)
    (hT : HasFullGibbsLaw P U c h T) (s : Address) {E : Set (Window × ℝ)}
    (hE : MeasurableSet E) (φ : Test U) :
    ∫ ω, treeGap U s E φ (h ω, T ω) ∂P = 0 := by
  have hd : Measurable fun k : Fld U => (k, diskHierarchy U c k) :=
    measurable_id.prodMk (measurable_diskHierarchy hF U c)
  have hj : Measurable fun ω => (h ω, T ω) := hT.1.prodMk hT.2.1
  have hs : Measurable fun p : Fld U × Hierarchy => p.2.state s :=
    (measurable_state s).comp measurable_snd
  have hle : ∀ᵐ p ∂P.map (fun ω => (h ω, T ω)), (p.2.state s).1 ≤ U :=
    (ae_map_iff hj.aemeasurable (hs.fst (Lib.N25_1.measurableSet_le_window U))).2
      (ae_state_le hF hT s)
  have hm := (((measurable_flag s).comp measurable_snd : Measurable
    fun p : Fld U × Hierarchy => p.2.2.2 s) (measurableSet_singleton true)).inter
      ((hs hE).inter (hs.fst (measurableSet_support hU.2 φ)))
  have hg : AEStronglyMeasurable (treeGap U s E φ) (P.map (fun ω => (h ω, T ω))) :=
    (AEStronglyMeasurable.indicator
      (aestronglyMeasurable_gap _ φ hs measurable_fst hle) hm).congr
      (ae_of_all _ fun p => indicator_ite _ _ _ Iff.rfl)
  have hl : P.map (fun ω => (h ω, T ω)) = fullGibbsLaw U c := hT.2.2
  rw [← integral_map hj.aemeasurable hg]
  rw [hl] at hg ⊢
  unfold fullGibbsLaw at hg ⊢
  rw [integral_map hd.aemeasurable hg]
  simp only [treeGap_disk]
  exact integral_nodeGap hF.1 hE s U hU c φ

end

/-- **The scalar law of the field in an addressed cell**, given window and height. -/
theorem Gap1_of : CriticalFK.P1074.Gap1 := by
  intro hF Ω _ P _ U hU c h T hT s φ
  have hUa := P202.admissible_of_dirichlet (Or.inl hU)
  have hst : Measurable fun ω => (T ω).state s := (measurable_state s).comp hT.2.1
  have hle := ae_state_le hF hT s
  have hrec : stateRecord T s ≤ (inferInstance : MeasurableSpace Ω) :=
    Measurable.comap_le (hst.prodMk ((measurable_flag s).comp hT.2.1))
  have hw : ∀ᵐ W ∂P.map (fun ω => nodeWindow (T ω) s), W ≤ U :=
    (ae_map_iff hst.fst.aemeasurable (Lib.N25_1.measurableSet_le_window U)).2 hle
  have hv := Lib.N25_1.aemeasurable_greenCov_window hw φ
  have hq : ∀ᵐ ω ∂P, hv.mk _ (nodeWindow (T ω) s) =
      greenCov (points (nodeWindow (T ω) s)) φ φ :=
    (ae_of_ae_map hst.fst.aemeasurable hv.ae_eq_mk).mono fun ω hω => hω.symm
  have hq0 : ∀ᵐ ω ∂P, 0 ≤ hv.mk _ (nodeWindow (T ω) s) := by
    filter_upwards [hq, hle] with ω h1 h2
    rw [h1]
    exact Lib.N26_1Fin.greenCov_nonneg hUa h2 φ
  have hqm : Measurable[stateRecord T s] fun ω => hv.mk _ (nodeWindow (T ω) s) :=
    (hv.measurable_mk.comp (measurable_fst.comp measurable_fst)).comp
      (comap_measurable fun ω => ((T ω).state s, (T ω).2.2 s))
  refine ⟨fun ω => hv.mk _ (nodeWindow (T ω) s), hqm, ?_, ?_⟩
  · filter_upwards [hq, hq0] with ω h1 h2 _ using ⟨h1, h2⟩
  rintro _ ⟨B, hB, rfl⟩ hBA t
  set E := (fun ω => ((T ω).state s, (T ω).2.2 s)) ⁻¹' B with hEdef
  have hEm : MeasurableSet E := hrec _ ⟨B, hB, rfl⟩
  have hB1 : MeasurableSet ({p : Window × ℝ | (p, true) ∈ B} ∩
      {p | tsupport φ ⊆ points p.1}) :=
    ((measurable_id.prodMk measurable_const) hB).inter
      (measurable_fst (measurableSet_support hU.2 φ))
  have h0 := integral_treeGap hF hU hT s hB1 (t • φ)
  have hsub : tsupport ((t • φ : Test U) : ℂ → ℝ) ⊆ tsupport φ :=
    closure_mono (Function.support_const_smul_subset t φ)
  have hind : (fun ω => treeGap U s ({p : Window × ℝ | (p, true) ∈ B} ∩
      {p | tsupport φ ⊆ points p.1}) (t • φ) (h ω, T ω)) =
      E.indicator fun ω => gap (t • φ) ((T ω).state s) (h ω) := by
    funext ω
    have hiff : ω ∈ E ↔ (T ω).active s ∧ (T ω).state s ∈ ({p : Window × ℝ | (p, true) ∈ B} ∩
        {p | tsupport φ ⊆ points p.1}) ∧
        tsupport ((t • φ : Test U) : ℂ → ℝ) ⊆ points ((T ω).state s).1 := by
      refine ⟨fun hω => ?_, fun hω => ?_⟩
      · have hA := hBA hω
        have ht : (T ω).2.2 s = true := hA.1
        have hb : ((T ω).state s, (T ω).2.2 s) ∈ B := hω
        rw [ht] at hb
        exact ⟨hA.1, ⟨hb, hA.2⟩, hsub.trans hA.2⟩
      · have ht : (T ω).2.2 s = true := hω.1
        show ((T ω).state s, (T ω).2.2 s) ∈ B
        rw [ht]
        exact hω.2.1.1
    unfold treeGap
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      exact ite_eq_left (hiff.1 hω)
    · rw [indicator_of_notMem hω]
      exact ite_eq_right fun hh => hω (hiff.2 hh)
  rw [hind, integral_indicator hEm] at h0
  have hi1 : Integrable (fun ω => cis (t * h ω φ)) (P.restrict E) :=
    Integrable.of_bound (Lib.N27_1Fin.cis_cont.measurable.comp
      (((measurable_distOn_apply φ).comp hT.1).const_mul t)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (Lib.N27_1Fin.norm_cis_one _).le)
  have hi2 : Integrable (fun ω => charGaussian (t * (nodeHeight (T ω) s * ∫ z, φ z))
      (t ^ 2 * hv.mk _ (nodeWindow (T ω) s))) (P.restrict E) :=
    Integrable.of_bound (continuous_charGaussian.measurable.comp
      (((hst.snd.mul_const _).const_mul t).prodMk
        ((hv.measurable_mk.comp hst.fst).const_mul (t ^ 2)))).aestronglyMeasurable 1
      (ae_restrict_of_ae (hq0.mono fun ω hω =>
        P202.norm_charGaussian_le _ (mul_nonneg (sq_nonneg t) hω)))
  refine sub_eq_zero.1 ?_
  rw [← integral_sub hi1 hi2, ← h0]
  refine integral_congr_ae (ae_restrict_of_ae (hq.mono fun ω hω => ?_))
  simp only [gap_smul, hω]
  rfl

end CriticalFK.P1128
