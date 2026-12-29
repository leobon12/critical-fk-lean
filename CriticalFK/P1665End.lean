import CriticalFK.P1341Neutral
import CriticalFK.P1291Marks

/-! P1665: almost surely no limit path jumps at its end, and no neutral mark is the end of a limit path. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1665
open S48 S08 I01 S07 P1153 P1291

theorem end_jump {w : CornerPath} (hw : CornerRegular w) {L : ℝ} (hL : 0 ≤ L) {v : S12.PrimaryNode}
    (hp : path v = P661.limPath w L) (hl : life v = ENNReal.ofReal (L * w.1.toReal)) :
    G (path v) (life v).toNNReal = 0 := by
  rcases hL.eq_or_lt with rfl | hL
  · rw [hl, zero_mul, ENNReal.ofReal_zero, ENNReal.toNNReal_zero]; exact P1153.G_zero _
  have hζ : 0 < w.1.toReal := ENNReal.toReal_pos hw.1.ne' hw.2.1.ne
  set T : ℝ≥0 := (life v).toNNReal with hT
  have hTr : (T : ℝ) = L * w.1.toReal := by
    rw [hT, ENNReal.coe_toNNReal_eq_toReal, hl, ENNReal.toReal_ofReal (by positivity)]
  have hT0 : 0 < T := by rw [← NNReal.coe_pos, hTr]; positivity
  have hne : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT0⟩
  have key : ∀ η : ℝ, 0 < η → |G (path v) T| ≤ 4 * L * η := by
    intro η hη
    obtain ⟨δ, hδ, h⟩ := P661.end_small hw hη
    have h1 : ∀ u : ℝ≥0, (T : ℝ) - L * δ < u → |tot (path v) u| ≤ 2 * L * η := by
      intro u hu
      have h2 : w.1.toReal - δ < (Real.toNNReal L⁻¹ * u : ℝ≥0) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (inv_pos.2 hL).le, lt_inv_mul_iff₀ hL]
        rw [hTr] at hu; linarith
      obtain ⟨h3, h4⟩ := h _ h2
      have e : tot (path v) u = L * (w.2.val (Real.toNNReal L⁻¹ * u)).1 + L * (w.2.val (Real.toNNReal L⁻¹ * u)).2 := by
        unfold tot; rw [hp, P661.limPath_apply]; rfl
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hL]
      nlinarith [mul_le_mul_of_nonneg_left h3 hL.le, mul_le_mul_of_nonneg_left h4 hL.le]
    have h5 : |tot (path v) T| ≤ 2 * L * η := h1 T (by have := mul_pos hL hδ; linarith)
    have h6 : |Function.leftLim (tot (path v)) T| ≤ 2 * L * η := by
      refine le_of_tendsto (tot_left (path v) T).abs ?_
      have hc : ContinuousAt (fun u : ℝ≥0 => (u : ℝ)) T := NNReal.continuous_coe.continuousAt
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.eventually_const_lt
        (show (T : ℝ) - L * δ < T by have := mul_pos hL hδ; linarith))] with u hu using h1 u hu
    unfold G
    refine (abs_sub _ _).trans ?_
    linarith
  by_contra h0
  have h1 := abs_pos.2 h0
  have h2 := key (|G (path v) T| / (8 * L)) (by positivity)
  have h3 : 4 * L * (|G (path v) T| / (8 * L)) = |G (path v) T| / 2 := by field_simp; norm_num
  linarith

/-- What happens at the ends of the limit paths. -/
def Ends {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) : Prop :=
  ∀ a v, (p.limit ω).tree a = .inr v → G (path v) (life v).toNNReal = 0 ∧
    ∀ (lo hi : ℚ) k, lo < hi → mosaicTime m (.mark lo hi k) ≠ (life v).toReal

theorem ends_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : IsMarkedPrimaryExtraction p) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Ends p z.1 z.2 := by
  have pS : IsProbabilityMeasure seedsLaw := P657.seeds_probability
  have sM : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have pP : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have mp : Measurable fun ω => (p.limit ω).tree := hp.1.2.2.1.2.1
  have k1 := transfer h1 h3 (Q := fun v => G (path v) (life v).toNNReal = 0) (fun μ _ => by
    have e : {t : S12.PrimaryInput | ∀ a v, t a = .inr v → G (path v) (life v).toNNReal = 0} =
        ⋂ a, {t | ∀ v, t a = .inr v → G (path v) (life v).toNNReal = 0} := by
      ext t; simp only [mem_ofPred_eq, mem_iInter]
    rw [e]
    refine (MeasurableSet.iInter fun a => inr_measurable ?_ a).nullMeasurableSet
    exact (P1311.G_measurable.comp (P661.path_measurable.prodMk life_measurable.ennreal_toNNReal))
      (measurableSet_singleton (0 : ℝ)))
    (fun w hw _ L hL v e1 e2 => end_jump hw hL e1 e2) hp
  let g : Unit ⊕ S12.PrimaryNode → ℝ := Sum.elim (fun _ => 0) fun v => (life v).toReal
  have hg : Measurable g := measurable_const.sumElim life_measurable.ennreal_toReal
  have k2 : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∀ (a : S12.Address) (lo hi : ℚ) (k : ℕ), lo < hi →
      mosaicTime z.2 (.mark lo hi k) ≠ g ((p.limit z.1).tree a) := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun lo => ae_all_iff.2 fun hi => ae_all_iff.2 fun k => ?_
    by_cases hlt : lo < hi
    swap
    · exact Eventually.of_forall fun z h => absurd h hlt
    refine Filter.Eventually.mono (P662.ae_prod_of_ae_ae (p := fun z : Ω × MosaicMarks =>
      mosaicTime z.2 (.mark lo hi k) ≠ g ((p.limit z.1).tree a)) (MeasurableSet.nullMeasurableSet ?_) ?_) fun z hz _ => hz
    · have ht : Measurable fun z : Ω × MosaicMarks => mosaicTime z.2 (.mark lo hi k) := by unfold mosaicTime; fun_prop
      have h2 : Measurable fun z : Ω × MosaicMarks => g ((p.limit z.1).tree a) :=
        hg.comp ((measurable_pi_apply (X := fun _ : S12.Address => Unit ⊕ S12.PrimaryNode) a).comp (mp.comp measurable_fst))
      exact (measurableSet_eq_fun ht h2).compl
    · refine Eventually.of_forall fun ω => ?_
      filter_upwards [mark_avoids hlt k (countable_singleton (g ((p.limit ω).tree a)))] with m hm using hm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae k1, k2] with z q1 q2 a v hv
  refine ⟨q1 a v hv, fun lo hi k hlt => ?_⟩
  have := q2 a lo hi k hlt
  rwa [hv] at this

end CriticalFK.P1665
