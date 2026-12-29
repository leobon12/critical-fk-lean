import CriticalFK.P158Cuts
import CriticalFK.P158Mass

/-! Almost surely the children of every node have the whole area of the node. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P158
open S01 S05 S07 P156

variable {c s : ℝ} {Q : Measure (RecursiveInput × ST3.LoopCollection)}

theorem nice_ae (hs : 0 < s) (hT : TreeMarkedLaw s Q c) (h0 : Q.map Prod.fst = recursiveInputLaw s c) :
    ∀ᵐ w ∂Q, Nice s c w := by
  have h1 := all_ok hT
  have h2 : ∀ᵐ w ∂Q, ∀ a, w ∈ Lb c a → ar (jumpBranch c w a).parent.disk ≠ jk :=
    ae_all_iff.2 fun a => (ae_restrict_iff'₀ (nodes_ok hT a).1).1 (no_atom hs hT h0 a jk)
  have h3 : ∀ᵐ x ∂recursiveInputLaw s c, Fine x.1.1 := by
    have hu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    have ht : IsProbabilityMeasure freshTreeUniforms := by unfold freshTreeUniforms; infer_instance
    have hg : IsProbabilityMeasure (gffLaw dWin (fun _ => c)) :=
      IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw
        (LQGMetric.zbAdmissible_of_isBounded S10.round_isJordanWindow.2)
        (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet)
    unfold recursiveInputLaw
    exact Measure.quasiMeasurePreserving_fst.ae (K_fine hs)
  rw [← h0] at h3
  filter_upwards [h1, h2, ae_of_ae_map measurable_fst.aemeasurable h3] with w a1 a2 a3
  exact ⟨a1, a3, a2⟩

/-- The finite products, by the areas. -/
theorem Cn_ge {w : RecursiveInput × ST3.LoopCollection} (hw : Nice s c w) {a : List ℕ} {v : Node}
    {st : LaunchState} (ha : w ∈ Lb c a)
    (hv : jumpNode c w a = some v) (hst : treeStates c w.1 v = some st) {U : ℕ → Set ℂ}
    (hU : Cuts st.branch U) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-(am st.branch.parent.disk).real (Wh st.branch U))) ≤ Cn c a n w := by
  have h := children_area hw ha hv hst hU ((Finset.range n).filter fun k => lj k (pth c a w) ≠ 0)
    fun k hk => (Finset.mem_filter.1 hk).2
  rw [Cn, ← Finset.prod_filter]
  simp only [tst, nd]
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => (Real.exp_pos _).le, ← Real.exp_sum,
    Finset.sum_neg_distrib]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg h))

/-- **Nothing of the area is lost.** -/
theorem full_ae (hs : 0 < s) (hT : TreeMarkedLaw s Q c) (h0 : Q.map Prod.fst = recursiveInputLaw s c)
    [IsProbabilityMeasure Q] :
    ∀ᵐ w ∂Q, Nice s c w ∧ ∀ v st, treeStates c w.1 v = some st → Fine st.branch.parent.disk.1 ∧
      ∃ U, Cuts st.branch U ∧ am st.branch.parent.disk (Wh st.branch U)ᶜ = 0 := by
  have hn := nice_ae hs hT h0
  have hle : ∀ a, ∀ᵐ w ∂Q.restrict (Lb c a), ∀ n, tst (nd c a w) ≤ Cn c a n w := by
    intro a
    filter_upwards [ae_restrict_mem₀ (nodes_ok hT a).1, ae_restrict_of_ae hn] with w ha hw n
    obtain ⟨v, st, h1, h2⟩ := state_of hw.alg ha
    have hb := (node_snoc hw.alg ha h1 h2).1
    have hF := node_fine hw a ha
    rw [hb] at hF
    obtain ⟨U, hU⟩ := node_cuts hw ha h1 h2 hF
    refine le_trans ?_ (Cn_ge hw ha h1 h2 hU n)
    unfold tst nd
    rw [hb]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (measureReal_mono (subset_univ _))))
  have he : ∀ᵐ w ∂Q, ∀ a, w ∈ Lb c a → tst (nd c a w) = ⨅ n, Cn c a n w :=
    ae_all_iff.2 fun a => (ae_restrict_iff'₀ (nodes_ok hT a).1).1 (key_eq hs hT h0 a (hle a))
  filter_upwards [hn, he] with w hw hE
  refine ⟨hw, fun v st h2 => ?_⟩
  obtain ⟨a, ha, h1⟩ := all_labels hw.alg v st h2
  have hb := (node_snoc hw.alg ha h1 h2).1
  have hF := node_fine hw a ha
  rw [hb] at hF
  obtain ⟨U, hU⟩ := node_cuts hw ha h1 h2 hF
  refine ⟨hF, U, hU, ?_⟩
  have h3 := (le_iInf fun n => Cn_ge hw ha h1 h2 hU n).trans_eq (hE a ha).symm
  unfold tst nd at h3
  rw [hb, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff] at h3
  have hm : MeasurableSet (Wh st.branch U) := by
    refine .biUnion (to_countable _) fun n hx => ?_
    obtain ⟨ch, hch⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨k1, k2, -⟩ := hU.1 n ch hch
    exact (chart_open k1 k2).measurableSet
  have h4 := measureReal_compl (μ := am st.branch.parent.disk) hm
  have h5 : (am st.branch.parent.disk).real (Wh st.branch U)ᶜ = 0 :=
    le_antisymm (by rw [h4]; exact sub_nonpos.2 h3) measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h5

end CriticalFK.P158
