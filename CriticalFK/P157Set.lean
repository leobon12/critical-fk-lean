import CriticalFK.P157Copy
import CriticalFK.P157Root
import CriticalFK.P157Labels

/-! P157: the bound of E4.1 at all nodes of one family of label lists (p. 66), by Chebyshev and
Borel–Cantelli. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P157
open S04 S06 S07 P156

variable {c s p : ℝ} {Q : Measure Smp}

lemma measurable_unit : Measurable fun x : S05.D => S05.unitField 2 x.1 :=
  (measurable_chg 2 P132.conf_lg).comp measurable_fst.fst

/-- The estimate at one node. -/
theorem node_set (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) (hw : S06.U4_7_whole) (hs : 0 < s) (hp : 0 < p) :
    ∃ C : ℝ, ∀ (c : ℝ) (Q : Measure Smp) [IsFiniteMeasure Q], TreeMarkedLaw s Q c → NodeField Q c →
      ∀ (m : ℕ) (a : List ℕ), a ≠ [] → ∀ t > 0, ∃ S : Set Smp, MeasurableSet S ∧
        Q.restrict (Ev c m a) S ≤ ENNReal.ofReal (t ^ (-(p / xi0))) * ENNReal.ofReal C * Mp s c p Q m a ∧
        ∀ᵐ w ∂Q.restrict (Ev c m a), w ∉ S → ImageBound 2 (dn c w a).1.1 boundaryCircle (ENNReal.ofReal t) := by
  have hx : 0 < xi0 := gamma0_spec.2.2.1
  obtain ⟨C, hC⟩ := copy_bound h1 h2 hw (M := p / xi0) (div_pos hp hx)
  refine ⟨C, fun c Q _ hT hF m a ha t ht => ?_⟩
  obtain ⟨a, k, rfl⟩ : ∃ a' k, a = a' ++ [k] := by
    rcases List.eq_nil_or_concat a with h | ⟨a', k, h⟩
    · exact absurd h ha
    · exact ⟨a', k, by rw [h, List.concat_eq_append]⟩
  set b := a ++ [k] with hb
  set μ := Q.restrict (Ev c m b) with hμ
  by_cases h0 : μ = 0
  · exact ⟨∅, MeasurableSet.empty, by simp, by rw [h0]; simp⟩
  have hu0 : μ univ ≠ 0 := fun h => h0 (Measure.measure_univ_eq_zero.1 h)
  have hu1 : μ univ ≠ ⊤ := measure_ne_top _ _
  have ad : AEMeasurable (fun w => dn c w b) μ := aem_disk hT m b
  have al : AEMeasurable (fun w => nodeLength s c w b) μ := ev_aem_length hT m b
  set P : Measure Smp := (μ univ)⁻¹ • μ with hP
  have iP : IsProbabilityMeasure P := ⟨by
    rw [hP, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hu0 hu1]⟩
  have hac : P ≪ μ := Measure.smul_absolutelyContinuous
  have e1 : ∀ᵐ w ∂P, dn c w b = ad.mk _ w := hac.ae_le ad.ae_eq_mk
  have e2 : ∀ᵐ w ∂P, nodeLength s c w b = al.mk _ w := hac.ae_le al.ae_eq_mk
  have Ld : LocGFF dWin (P.map fun w => S05.unitField 2 (ad.mk _ w).1) := by
    refine S03S2.loc_mono (hF b _ (Ev_past c m b) (ev_nodes hT m b).2) ?_
    have e3 : (fun w => S05.unitField 2 (jumpBranch c w b).parent.disk.1) =ᵐ[μ] fun w => S05.unitField 2 (ad.mk _ w).1 := by
      filter_upwards [ad.ae_eq_mk] with w hw
      rw [← hw]; rfl
    rw [Measure.map_congr e3]
    exact hac.map (measurable_unit.comp ad.measurable_mk)
  have hl : ∀ᵐ w ∂P, 0 < al.mk _ w := by
    filter_upwards [e2, hac.ae_le (ae_restrict_mem₀ (ev_nodes hT m b).1)] with w hw hw'
    rw [← hw]; exact ev_length_pos hs b hw'
  have hlaw : ∀ f : S05.D → ℝ≥0∞, Measurable f → S05.RootInvariant 2 f → (∀ x, f x ≤ 1) →
      ∫⁻ w, f (ad.mk _ w) ∂P = ∫⁻ w, ∫⁻ x, f x ∂S05.K 2 (al.mk _ w) ∂P := by
    intro f mf hf hf1
    have q1 : ∫⁻ w, f (ad.mk _ w) ∂P = ∫⁻ w, f (dn c w b) ∂P :=
      lintegral_congr_ae (e1.mono fun w hw => by dsimp only; rw [hw])
    have q2 : ∫⁻ w, ∫⁻ x, f x ∂S05.K 2 (al.mk _ w) ∂P = ∫⁻ w, ∫⁻ x, f x ∂S05.K 2 (nodeLength s c w b) ∂P :=
      lintegral_congr_ae (e2.mono fun w hw => by dsimp only; rw [hw])
    rw [q1, q2, hP, lintegral_smul_measure, lintegral_smul_measure]
    exact congrArg _ (child_law hT m a k mf hf hf1)
  obtain ⟨S, mS, bS, hS⟩ := hC Smp P _ _ ad.measurable_mk al.measurable_mk Ld hl hlaw t ht
  refine ⟨S, mS, ?_, ?_⟩
  · have q : ∫⁻ w, ENNReal.ofReal (al.mk _ w ^ (xi0 * (p / xi0))) ∂P = (μ univ)⁻¹ * Mp s c p Q m b := by
      rw [mul_div_cancel₀ _ hx.ne', lintegral_congr_ae (g := fun w => ENNReal.ofReal (nodeLength s c w b ^ p))
        (e2.mono fun w hw => by dsimp only; rw [hw]), hP, lintegral_smul_measure]
      rfl
    rw [q, hP, Measure.smul_apply, smul_eq_mul] at bS
    have := mul_le_mul_right bS (μ univ)
    rw [← mul_assoc, ENNReal.mul_inv_cancel hu0 hu1, one_mul] at this
    refine this.trans (le_of_eq ?_)
    rw [mul_left_comm, ← mul_assoc (μ univ), ENNReal.mul_inv_cancel hu0 hu1, one_mul]
  · have hac' : μ ≪ P := Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 hu1)
    filter_upwards [hac'.ae_le hS, ad.ae_eq_mk] with w hw hw' hn
    rw [hw']; exact hw hn

/-- **Borel–Cantelli** for a family of label lists with finite total mean power. -/
theorem family_bound (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) (hw : S06.U4_7_whole) (hs : 0 < s) (hp : 0 < p)
    [IsFiniteMeasure Q] (hT : TreeMarkedLaw s Q c) (hF : NodeField Q c) {ι : Type} [Countable ι] (m : ℕ)
    (g : ι → List ℕ) (hg : ∀ i, g i ≠ []) (hsum : ∑' i, Mp s c p Q m (g i) ≠ ⊤) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ w ∂Q, {i | w ∈ Ev c m (g i) ∧ ¬ ImageBound 2 (dn c w (g i)).1.1 boundaryCircle (ENNReal.ofReal t)}.Finite := by
  obtain ⟨C, hC⟩ := node_set h1 h2 hw hs hp
  choose S mS bS hS using fun i => hC c Q hT hF m (g i) (hg i) t ht
  have hfin : ∑' i, Q (S i ∩ Ev c m (g i)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' i, ENNReal.ofReal (t ^ (-(p / xi0))) * ENNReal.ofReal C * Mp s c p Q m (g i))
      ?_ (ENNReal.tsum_le_tsum fun i => ?_)
    · rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hsum
    · rw [← Measure.restrict_apply (mS i)]; exact bS i
  have hae : ∀ᵐ w ∂Q, ∀ i, w ∈ Ev c m (g i) → w ∉ S i →
      ImageBound 2 (dn c w (g i)).1.1 boundaryCircle (ENNReal.ofReal t) :=
    ae_all_iff.2 fun i => (ae_restrict_iff'₀ (ev_nodes hT m (g i)).1).1 (hS i)
  filter_upwards [ae_finite_setOfPred_mem hfin, hae] with w a b
  refine a.subset ?_
  rintro i ⟨h3, h4⟩
  exact ⟨by_contra fun h => h4 (b i h3 h), h3⟩

/-- One node: a small constant gives a small domain. -/
lemma dl_small {w : Smp} (hw : AllOk c w) (hp : RecursiveProxy c w) {a : List ℕ} {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (hI : InteriorMetric (points dWin) (unitProxy 2 w.1.1.1.1))
    (hlow : ENNReal.ofReal t < lowerCost (points dWin) (unitProxy 2 w.1.1.1.1) (ε / 2))
    (hT : ImageBound 2 (dn c w a).1.1 boundaryCircle (ENNReal.ofReal (t / 8))) :
    Metric.ediam (Dl c w a) < ENNReal.ofReal ε := by
  cases hn : jumpNode c w a with
  | none => simp only [Dl, hn, Metric.ediam_empty]; exact ENNReal.ofReal_pos.2 hε
  | some v =>
    obtain ⟨st, hst⟩ := node_state a v hn
    obtain ⟨n1, -, n3⟩ := into_ok hw v st hst
    have hD : dn c w a = st.branch.parent.disk := by unfold dn; rw [jumpBranch_some hn, treeBranch_some hst]
    rw [hD] at hT
    have hC : Conf st.intoAncestor dWin dWin := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [P131.points_dWin]
      exacts [n1.2.1, n1.2.2, n3]
    have key := small_domain hε ht hC n1.1 (hp v st hst) hI hlow hT
    have hv : Pre c w v := present_iff.2 ⟨st, hst⟩
    have hdom : Dom c w v = st.intoAncestor '' Metric.ball 0 1 := domain_some hst
    rw [Dl_some hn, Cl, ite_eq_left hv, hdom, nc_closure n1]
    exact key

end CriticalFK.P157
