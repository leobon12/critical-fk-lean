import CriticalFK.P210Inv
import CriticalFK.P210Couple
import CriticalFK.P210Local
import CriticalFK.P210All

/-! P210 (Lemma 6.5): almost surely, for infinitely many depths, no node with a small base has a
curve which leaves a larger disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

variable {n : ℕ} {i : Idx n} {a r₁ r₂ : ℝ}

/-- The base of the node lies in the small disk. -/
def Low (a r : ℝ) (z : Cvs) (n : ℕ) (i : Idx n) (σ : Side) : Prop := ∀ w ∈ sideShore σ, cht z n i w ∈ pt '' ball (a : ℂ) r

/-- The curve of the node stays in the large disk. -/
def Stay (a r : ℝ) (z : Cvs) (n : ℕ) (i : Idx n) (c : Curve) : Prop := ∀ p ∈ c.trace, cht z n i p ∈ pt '' ball (a : ℂ) r

/-- The bad pairs. -/
def badS (a r₁ r₂ : ℝ) (n : ℕ) (i : Idx n) (σ : Side) : Set (Cvs × Curve) :=
  {q | (q.1 ∈ Sm n ∧ ok q.1 n i) ∧ Low a r₁ q.1 n i σ ∧ q.2.trace ⊆ closure half ∧ ¬ Stay a r₂ q.1 n i q.2}

theorem ball_open (a r : ℝ) : IsOpen (pt '' ball (a : ℂ) r) := OnePoint.isOpenMap_coe _ isOpen_ball

theorem badS_meas (σ : Side) : MeasurableSet (badS a r₁ r₂ n i σ) := by
  have e : badS a r₁ r₂ n i σ = {q : Cvs × Curve | (q.1 ∈ Sm n ∧ ok q.1 n i) ∧ MapsTo (chc q.1 n i) (Subtype.val ⁻¹' sideShore σ) (pt '' ball (a : ℂ) r₁) ∧
      q.2.trace ⊆ closure half ∧ ¬ (q.2.trace ⊆ closure half ∧ ∀ w : N42_1ChartRead.K, w.1 ∈ q.2.trace → chc q.1 n i w ∈ pt '' ball (a : ℂ) r₂)} := by
    ext ⟨z, c⟩
    refine and_congr_right fun hz => ?_
    have hf := Sm_fine hz.1
    refine and_congr ⟨fun h w hw => ?_, fun h w hw => ?_⟩ (and_congr_right fun hc => not_congr ⟨fun h => ⟨hc, fun w hw => ?_⟩, fun h p hp => ?_⟩)
    · rw [show w = ⟨w.1, w.2⟩ from rfl, chc_eq hf hz.2]; exact h _ hw
    · have := h (x := ⟨w, shore_subset σ hw⟩) hw; rwa [chc_eq hf hz.2] at this
    · rw [show w = ⟨w.1, w.2⟩ from rfl, chc_eq hf hz.2]; exact h _ hw
    · have := h.2 ⟨p, hc hp⟩ hp; rwa [chc_eq hf hz.2] at this
  rw [e]
  have h1 : Measurable fun q : Cvs × Curve => chc q.1 n i := (measurable_chc n i).comp measurable_fst
  have h2 : MeasurableSet {F : BankMap | MapsTo F (Subtype.val ⁻¹' sideShore σ) (pt '' ball (a : ℂ) r₁)} :=
    (ContinuousMap.isOpen_setOfPred_mapsTo ((isClosed_closure.preimage continuous_subtype_val).isCompact) (ball_open a r₁)).measurableSet
  have h3 : MeasurableSet {c : Curve | c.trace ⊆ closure half} := N11_1Rep.meas_sub isClosed_closure
  exact (measurable_fst ((Sm_meas n).inter (measurable_ok n i))).inter ((h1 h2).inter ((measurable_snd h3).inter
    (((h1.prodMk measurable_snd) (stay_meas (ball_open a r₂))).compl)))

/-- The area of a node after the inversion. -/
def nar (a r : ℝ) (n : ℕ) (i : Idx n) (z : Cvs) : ℝ≥0∞ :=
  volume (Prod.mk z ⁻¹' {q : Cvs × ℂ | ((q.1 ∈ Sm n ∧ ok q.1 n i) ∧ binv a q.2 ∈ localCoord (cht q.1 n i) '' H) ∧ q.2 ∈ ball (0 : ℂ) r})

theorem nar_set (a r : ℝ) (n : ℕ) (i : Idx n) : MeasurableSet {q : Cvs × ℂ | ((q.1 ∈ Sm n ∧ ok q.1 n i) ∧ binv a q.2 ∈ localCoord (cht q.1 n i) '' H) ∧ q.2 ∈ ball (0 : ℂ) r} :=
  ((node_meas n i hWin.isOpen Subset.rfl).preimage (measurable_fst.prodMk ((measurable_binv a).comp measurable_snd))).inter (measurable_snd measurableSet_ball)

theorem nar_meas (a r : ℝ) (n : ℕ) (i : Idx n) : Measurable (nar a r n i) := measurable_measure_prodMk_left (nar_set a r n i)

/-- **The probability of one bad node.** -/
theorem bad_le (h1 : 0 < r₁) (h2 : r₁ < r₂) : ∃ C : ℝ≥0, ∀ (n : ℕ) (i : Idx n) (σ : Side), ty n i = .side σ →
    smp {ω | (past n ω, cv ω n i) ∈ badS a r₁ r₂ n i σ} ≤ C * ∫⁻ ω, nar a r₁⁻¹ n i (past n ω) ∂smp := by
  have h3 : 0 < r₂ := h1.trans h2
  obtain ⟨C, hC⟩ := barrier (v := r₂⁻¹) (r := r₁⁻¹) (by positivity) ((inv_lt_inv₀ h3 h1).2 h2)
  refine ⟨C, fun n i σ ht => ?_⟩
  have hlaw : smp.map (fun ω => (past n ω, cv ω n i)) = (smp.map (past n)).prod (clw (.side σ)) := by
    have e1 : (fun ω => (past n ω, cv ω n i)) = Prod.map id (fun f : Idx n → HField => cur (ty n i) (f i)) ∘ fun ω => (past n ω, fd ω n) := rfl
    have hm : Measurable fun f : Idx n → HField => cur (ty n i) (f i) := (measurable_cur _).comp (measurable_pi_apply i)
    have e2 : (lev n).map (fun f : Idx n → HField => cur (ty n i) (f i)) = clw (.side σ) := by
      have e3 := Measure.map_map (μ := lev n) (measurable_cur (ty n i)) (measurable_pi_apply i)
      have e4 : (lev n).map (fun f : Idx n → HField => f i) = (ty n i).law := Measure.infinitePi_map_eval _ i
      rw [e4] at e3
      rw [← ht]; exact e3.symm
    have hlp : IsProbabilityMeasure (clw (.side σ)) := by
      rw [← e2]; exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    rw [e1, ← Measure.map_map (measurable_id.prodMap hm) ((measurable_past n).prodMk (measurable_fd n)), tree_law, ← Measure.map_prod_map _ _ measurable_id hm,
      Measure.map_id, e2]
  have hpm : Measurable fun ω => (past n ω, cv ω n i) := (measurable_past n).prodMk ((measurable_pi_apply i).comp (measurable_cv n))
  have hlp : SFinite (clw (.side σ)) := by unfold clw; infer_instance
  calc smp {ω | (past n ω, cv ω n i) ∈ badS a r₁ r₂ n i σ} = (smp.map (past n)).prod (clw (.side σ)) (badS a r₁ r₂ n i σ) := by
        rw [← hlaw, Measure.map_apply hpm (badS_meas σ)]; rfl
    _ = ∫⁻ z, clw (.side σ) (Prod.mk z ⁻¹' badS a r₁ r₂ n i σ) ∂smp.map (past n) := Measure.prod_apply (badS_meas σ)
    _ ≤ ∫⁻ z, C * nar a r₁⁻¹ n i z ∂smp.map (past n) := lintegral_mono fun z => ?_
    _ = C * ∫⁻ ω, nar a r₁⁻¹ n i (past n ω) ∂smp := by
        rw [lintegral_const_mul _ (nar_meas _ _ _ _), lintegral_map (nar_meas _ _ _ _) (measurable_past n)]
  by_cases hz : (z ∈ Sm n ∧ ok z n i) ∧ Low a r₁ z n i σ
  swap
  · have : Prod.mk z ⁻¹' badS a r₁ r₂ n i σ = ∅ := eq_empty_iff_forall_notMem.2 fun c hc => hz ⟨hc.1, hc.2.1⟩
    rw [this, measure_empty]; exact bot_le
  · obtain ⟨hz, hl⟩ := hz
    have hF := cht_ok (Sm_fine hz.1) hz.2
    have hG := (invc_cht a).comp hF
    have h4 := hC σ (invc a ∘ cht z n i) ⟨hG.cont, hG.inj, hG.maps, hG.hol⟩ fun p hp hp' => by
      refine invc_far h1 (hl p ?_)
      rcases hp' with rfl | rfl | hp'
      · have := shore_real (s := σ) (x := 0) (by simp); exact this
      · exact shore_pole σ
      · exact subset_closure hp'
    refine (measure_mono fun c hc => ?_).trans (h4.trans (mul_le_mul_right (measure_mono ?_) _))
    · obtain ⟨-, -, -, h5⟩ := hc
      unfold Stay at h5
      push Not at h5
      obtain ⟨p, hp, hp'⟩ := h5
      exact ⟨p, hp, invc_near h3 hp'⟩
    · rintro w ⟨hw, hwb⟩
      refine ⟨⟨hz, ?_⟩, hwb⟩
      have h6 : w ∈ reg (invc a ∘ cht z n i) := hw
      rw [Cht.reg_comp hF, invc_reg a hF.reg_sub] at h6
      exact h6

/-- The area which is alive, after the inversion. -/
def tar (a r : ℝ) (n : ℕ) (z : Cvs) : ℝ≥0∞ := volume (Prod.mk z ⁻¹' {q : Cvs × ℂ | (q.1 ∈ Sm n ∧ binv a q.2 ∈ alv q.1 n) ∧ q.2 ∈ ball (0 : ℂ) r})

theorem tar_meas (a r : ℝ) (n : ℕ) : Measurable (tar a r n) := measurable_measure_prodMk_left
  (((measurable_alv n).preimage (measurable_fst.prodMk ((measurable_binv a).comp measurable_snd))).inter (measurable_snd measurableSet_ball))

theorem nar_sum (a r : ℝ) (n : ℕ) (z : Cvs) : ∑' i : {i : Idx n // (ty n i).live}, nar a r n i z ≤ tar a r n z := by
  have := instCountableIdx n
  unfold nar
  rw [← measure_iUnion (f := fun i : {i : Idx n // (ty n i).live} => Prod.mk z ⁻¹' {q : Cvs × ℂ | ((q.1 ∈ Sm n ∧ ok q.1 n i.1) ∧ binv a q.2 ∈ localCoord (cht q.1 n i.1) '' H) ∧ q.2 ∈ ball (0 : ℂ) r})
    (fun i j hij => ?_) fun i => measurable_prodMk_left (nar_set a r n i)]
  · refine measure_mono (iUnion_subset fun i w hw => ?_)
    exact ⟨⟨hw.1.1.1, mem_iUnion₂.2 ⟨i, ⟨hw.1.1.2, i.2⟩, hw.1.2⟩⟩, hw.2⟩
  · refine disjoint_left.2 fun w hw hw' => ?_
    exact disjoint_left.1 (pc_disjoint (Sm_fine hw.1.1.1) hw.1.1.2 hw'.1.1.2 (Subtype.coe_injective.ne hij)) hw.1.2 hw'.1.2

theorem tar_lim (a r : ℝ) : Tendsto (fun n => ∫⁻ ω, tar a r n (past n ω) ∂smp) atTop (𝓝 0) := by
  have hb : ∀ n ω, tar a r n (past n ω) ≤ volume (ball (0 : ℂ) r) := fun n ω => measure_mono fun w hw => hw.2
  have h1 : ∀ᵐ ω ∂smp, Tendsto (fun n => tar a r n (past n ω)) atTop (𝓝 0) := by
    filter_upwards [ae_thin, ae_Sm] with ω h hS
    have e : ∀ n, tar a r n (past n ω) = volume (binv a ⁻¹' alv (cv ω) n ∩ ball (0 : ℂ) r) := fun n => by
      unfold tar
      congr 1
      ext w
      have e1 : alv (past n ω) n = alv (cv ω) n := by
        unfold alv pc; rw [(cht_congr fun j hj => past_at ω hj).1, (cht_congr fun j hj => past_at ω hj).2]
      show ((past n ω ∈ Sm n ∧ binv a w ∈ alv (past n ω) n) ∧ _) ↔ _
      rw [e1, Sm_past]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hS n, h.1⟩, h.2⟩⟩
    simp only [e]
    have h2 : volume (⋂ n, binv a ⁻¹' alv (cv ω) n ∩ ball (0 : ℂ) r) = 0 := by
      refine measure_mono_null (t := binv a ⁻¹' {w | w ∈ H ∧ ∀ n, w ∈ alv (cv ω) n}) (fun w hw => ?_) (invc_null a (fun w hw => hw.1) ?_)
      · have h3 := fun n => (mem_iInter.1 hw n).1
        exact ⟨out_sub (h.1 0) (alv_out _ _ (h3 0)), h3⟩
      · refine measure_mono_null (fun w hw => ?_) (ae_iff.1 h.2)
        show ¬ _
        push Not; exact ⟨hw.1, hw.2⟩
    rw [← h2]
    refine tendsto_measure_iInter_atTop (fun n => ?_) (fun n m hnm w hw => ⟨alv_anti h.1 hnm hw.1, hw.2⟩)
      ⟨0, ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne⟩
    exact ((measurable_binv a (isOpen_alv (h.1 n)).measurableSet).inter measurableSet_ball).nullMeasurableSet
  have h2 := tendsto_lintegral_of_dominated_convergence (μ := smp) (F := fun n ω => tar a r n (past n ω)) (f := fun _ => 0) (fun _ => volume (ball (0 : ℂ) r))
    (fun n => (tar_meas a r n).comp (measurable_past n)) (fun n => ae_of_all _ (hb n)) (by rw [lintegral_const, measure_univ, mul_one]; exact measure_ball_lt_top.ne) h1
  simpa using h2

/-- Infinitely often there is no bad node. -/
def Bar (z : Cvs) : Prop := ∀ (a : ℚ) (r₁ r₂ : ℚ), 0 < r₁ → r₁ < r₂ → ∃ᶠ n in atTop, ∀ (i : Idx n) (σ : Side), ok z n i → ty n i = .side σ →
  Low a r₁ z n i σ → Stay a r₂ z n i (z n i)

theorem ae_bar : ∀ᵐ ω ∂smp, Bar (cv ω) := by
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun r₁ => ae_all_iff.2 fun r₂ => ?_
  by_cases h1 : 0 < r₁
  swap
  · exact ae_of_all _ fun _ h => absurd h h1
  by_cases h2 : r₁ < r₂
  swap
  · exact ae_of_all _ fun _ _ h => absurd h h2
  obtain ⟨C, hC⟩ := bad_le (a := (a : ℝ)) (r₁ := (r₁ : ℝ)) (r₂ := (r₂ : ℝ)) (by exact_mod_cast h1) (by exact_mod_cast h2)
  let B : ℕ → Set Smp := fun n => ⋃ i : {i : Idx n // (ty n i).live}, {ω | ∃ σ, ty n i = .side σ ∧ (past n ω, cv ω n i) ∈ badS a r₁ r₂ n i σ}
  have hB : ∀ n, smp (B n) ≤ C * ∫⁻ ω, tar a (r₁ : ℝ)⁻¹ n (past n ω) ∂smp := fun n => by
    have := instCountableIdx n
    calc smp (B n) ≤ ∑' i : {i : Idx n // (ty n i).live}, smp {ω | ∃ σ, ty n i = .side σ ∧ (past n ω, cv ω n i) ∈ badS a r₁ r₂ n i σ} := measure_iUnion_le _
      _ ≤ ∑' i : {i : Idx n // (ty n i).live}, C * ∫⁻ ω, nar a (r₁ : ℝ)⁻¹ n i (past n ω) ∂smp := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          by_cases hσ : ∃ σ, ty n i = .side σ
          · obtain ⟨σ, hσ⟩ := hσ
            refine (measure_mono ?_).trans (hC n i σ hσ)
            rintro ω ⟨σ', h, hb⟩
            rw [hσ] at h
            obtain rfl : σ = σ' := by injection h
            exact hb
          · have he : {ω | ∃ σ, ty n i = .side σ ∧ (past n ω, cv ω n i) ∈ badS a r₁ r₂ n i σ} = ∅ :=
              eq_empty_iff_forall_notMem.2 fun ω hω => hσ ⟨_, hω.choose_spec.1⟩
            rw [he, measure_empty]; exact bot_le
      _ = C * ∫⁻ ω, ∑' i : {i : Idx n // (ty n i).live}, nar a (r₁ : ℝ)⁻¹ n i (past n ω) ∂smp := by
          rw [ENNReal.tsum_mul_left, lintegral_tsum (f := fun (i : {i : Idx n // (ty n i).live}) ω => nar a (r₁ : ℝ)⁻¹ n i (past n ω))
            fun i => ((nar_meas _ _ _ _).comp (measurable_past n)).aemeasurable]
      _ ≤ _ := by gcongr with ω; exact nar_sum _ _ _ _
  have hlim : Tendsto (fun n => smp (B n)) atTop (𝓝 0) := by
    have h3 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (tar_lim a (r₁ : ℝ)⁻¹) (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le) hB
  have hev : ∀ᵐ ω ∂smp, ∃ᶠ n in atTop, ω ∉ B n := by
    have h4 : ∀ N, smp (⋂ n ≥ N, B n) = 0 := fun N => by
      refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
      filter_upwards [eventually_ge_atTop N] with n hn using measure_mono (iInter₂_subset n hn)
    have h5 : ∀ᵐ ω ∂smp, ∀ N, ω ∉ ⋂ n ≥ N, B n := ae_all_iff.2 fun N => measure_eq_zero_iff_ae_notMem.1 (h4 N)
    filter_upwards [h5] with ω hω
    refine frequently_atTop.2 fun N => ?_
    have := hω N
    simp only [mem_iInter, not_forall] at this
    obtain ⟨n, hn, h⟩ := this
    exact ⟨n, hn, h⟩
  filter_upwards [hev, ae_thin, ae_Sm] with ω h hT hS _ _
  refine h.mono fun n hn i σ hi ht hl => ?_
  by_contra hcon
  have hlive : (ty n i).live := by rw [ht]; trivial
  have ec := (cht_congr fun j (hj : j < n) => past_at ω hj).1
  have eo := (cht_congr fun j (hj : j < n) => past_at ω hj).2
  refine hn (mem_iUnion.2 ⟨⟨i, hlive⟩, σ, ht, ⟨Sm_past.2 (hS n), by rw [eo]; exact hi⟩, ?_, (hT.1 (n + 1) n (by omega) i hlive).1.2.2.2, ?_⟩)
  · unfold Low; rw [ec]; exact hl
  · unfold Stay; rw [ec]; exact hcon

end CriticalFK.P210
