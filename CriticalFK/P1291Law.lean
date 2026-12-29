import CriticalFK.P1291Block
import CriticalFK.P1311Law
import CriticalFK.P1379
import CriticalFK.P1376Free
import CriticalFK.P165Coalesce

/-! P1291: what holds for the scaled paths of the fans holds for the limit nodes of every marked extraction. In
particular the paths stay away from zero before their end, and their jump times are dense. -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1291
open S48 S08 I01 S07 P1153 P1311

/-- **Transfer.** (As `P1311.limitCutoffs_of`.) -/
theorem transfer (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Q : S12.PrimaryNode → Prop}
    (hQ : ∀ μ : Measure S12.PrimaryInput, SFinite μ → NullMeasurableSet {t | ∀ a v, t a = .inr v → Q v} μ)
    (hgood : ∀ w : CornerPath, CornerRegular w → IntrinsicClock w → ∀ L : ℝ, 0 ≤ L → ∀ v : S12.PrimaryNode,
      path v = P661.limPath w L → life v = ENNReal.ofReal (L * w.1.toReal) → Q v)
    {Ω' : Type} [MeasurableSpace Ω'] {p : PrimaryData Ω'} (hpm : IsMarkedPrimaryExtraction p) :
    ∀ᵐ ω ∂p.law, ∀ a v, (p.limit ω).tree a = .inr v → Q v := by
  replace h3 := P660.Placement_of h3
  have hp := hpm.1
  obtain ⟨Ω, i1, i2, T, hT, hF⟩ := h1
  obtain ⟨Z, i3, i4, Φ, h0, h⟩ := P652.FanExists_of Ω T hT hF none (by simp)
  obtain ⟨s, hs, Y, i5, i6, law, x, q, β, e, H, a1, a2, a3, a4, a5, a6⟩ :=
    h3 Ω Z T Φ h h0 p.scale (fun j => (hp.2.1 j).1) hp.1
  let R : P661.Raw Z Y := ⟨law, p.scale ∘ s, x, fun y => (β y, q y), e, H⟩
  have hq : Measurable R.q := a4.prodMk a3
  have hΦ := h.2.2.2.1
  have hm : IsProbabilityMeasure mixedLength := by
    have h1 : IsProbabilityMeasure (law.map R.q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 a1
    have a5' : law.map R.q = _ := a5
    rw [a5'] at h1
    have s1 : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
    have s2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
    have hb : fairBit univ = 1 := by
      simp only [fairBit, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.add_halves 1
    have h2 := h1.measure_univ
    rw [← univ_prod_univ, Measure.prod_prod, pairFanLaw, ← univ_prod_univ, Measure.prod_prod, hb, one_mul,
      measure_univ (μ := Measure.pi fun _ : Bool => Φ.law), mul_one] at h2
    exact ⟨h2⟩
  have hl' : law.map R.q = fairBit.prod (mixedLength.prod (Measure.pi fun _ : Bool => Φ.law)) := a5
  have side : ∀ {P : Z → Prop}, (∀ᵐ z ∂Φ.law, P z) → ∀ᵐ y ∂law, ∀ s, P ((R.q y).2.2 s) := fun {P} hP => ae_all_iff.2 fun s => by
    have h1 : ∀ᵐ q ∂(law.map R.q), P (q.2.2 s) := by
      rw [hl']
      exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae hP))
    exact ae_of_ae_map hq.aemeasurable h1
  have good := side (P661.side_good P661.fanNodes h)
  have clock := side (P1376.fan_clock h)
  have hsl : Tendsto R.scale atTop atTop := hp.1.comp hs.tendsto_atTop
  have hc : ∀ᵐ y ∂law, R.Conv Φ y := by
    filter_upwards [a6, good] with y ⟨b1, _, b2, b3⟩ h2
    exact P661.conv_of h0 hsl ⟨b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩ b1 fun s => (h2 s).1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have hN : ∀ A, AEMeasurable (R.node Φ A) R.law := P661.node_aemeasurable (fun j => (hfin _).comp (a2 j).1) hc
  have hver := P661.tree_version hN
  have hfree : ∀ᵐ y ∂law, R.tree Φ y ∈ {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Q v} := by
    filter_upwards [a6, good, hver, clock] with y ⟨b1, _⟩ h2 h3 h4 A v hv
    obtain rfl := Sum.inr.inj ((h3 A).symm.trans hv)
    exact hgood _ ((h2 _).1.regular _) (h4 _ _) _ (mul_nonneg (le_of_lt b1) (P661.size_nonneg Φ _ _ _)) _ rfl rfl
  obtain ⟨b1, b2⟩ := borel_input
  have pP : IsProbabilityMeasure p.law := hp.2.2.1.1
  have mp : Measurable fun ω => (p.limit ω).tree := hp.2.2.1.2.1
  have mR : Measurable (R.tree Φ) := P661.tree_measurable hN
  have hlaw : p.law.map (fun ω => (p.limit ω).tree) = law.map (R.tree Φ) := by
    refine same_limit (f := fun j => p.finite (s j)) (g := x) (F := fun j x => finitePrimary x (p.scale (s j)) (pairAreaUnit (p.scale (s j))))
      (fun j => (hp.2.1 _).2.1) (fun j => (a2 j).1) (fun j => (hp.2.1 _).2.2.trans (a2 j).2.symm) (fun j => hfin _)
      mp.aemeasurable mR.aemeasurable ?_ ?_
    · filter_upwards [P872.labels_of_marked hpm] with ω hω
      exact tendsto_pi_nhds.2 fun a => (hω a).2.2.2.comp hs.tendsto_atTop
    · filter_upwards [hc, hver] with y h1 h2
      exact tendsto_pi_nhds.2 fun a => by rw [h2 a]; exact h1 a
  have hfin' := P662.ae_map_of_null mR (hQ _ inferInstance) hfree
  rw [← hlaw] at hfin'
  exact ae_of_ae_map mp.aemeasurable hfin'

theorem inr_measurable {Q : S12.PrimaryNode → Prop} (hQ : MeasurableSet {v | Q v}) (a : S12.Address) :
    MeasurableSet {t : S12.PrimaryInput | ∀ v, t a = .inr v → Q v} := by
  have h : MeasurableSet {u : Unit ⊕ S12.PrimaryNode | ∀ v, u = .inr v → Q v} := by
    refine measurableSet_sum_iff.2 ⟨?_, ?_⟩
    · convert MeasurableSet.univ using 1
      ext u; simp
    · convert hQ using 1
      ext u
      exact ⟨fun h => h u rfl, fun h v hv => Sum.inr.inj hv ▸ h⟩
  exact (measurable_pi_apply (X := fun _ : S12.Address => Unit ⊕ S12.PrimaryNode) a) h

theorem life_measurable : Measurable fun v : S12.PrimaryNode => life v := by unfold life; fun_prop

/-- The lower bounds at the times of a dense sequence. -/
def Up (v : S12.PrimaryNode) : Prop := ∀ m : ℕ, (denseSeq ℝ≥0 m : ℝ≥0∞) < life v →
  ∃ n : ℕ, ∀ k : ℕ, denseSeq ℝ≥0 k ≤ denseSeq ℝ≥0 m → ∀ i : Fin 2, ((n : ℝ) + 1)⁻¹ ≤ path v (denseSeq ℝ≥0 k) i

theorem up_measurable : MeasurableSet {v | Up v} := by
  have h : ∀ (k n : ℕ) (i : Fin 2), MeasurableSet {v | ((n : ℝ) + 1)⁻¹ ≤ path v (denseSeq ℝ≥0 k) i} := fun k n i =>
    measurableSet_le measurable_const ((P661.eval_measurable _ i).comp P661.path_measurable)
  refine measurableSet_setOfPred.2 (Measurable.forall fun m => Measurable.imp ?_ (Measurable.exists fun n =>
    Measurable.forall fun k => Measurable.imp measurable_const (Measurable.forall fun i => ?_)))
  · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const life_measurable)
  · exact measurableSet_setOfPred.1 (h k n i)

theorem Up.held {v : S12.PrimaryNode} (h : Up v) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < life v) :
    ∃ δ > 0, Held (path v) t δ := by
  obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  obtain ⟨m, h3, h4⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 (ENNReal.coe_lt_coe.1 h1))
  obtain ⟨n, hn⟩ := h m ((ENNReal.coe_lt_coe.2 h4).trans h2)
  refine ⟨((n : ℝ) + 1)⁻¹, by positivity, fun q hq i => ?_⟩
  have hc' : Tendsto (fun s : ℝ≥0 => path v s i) (𝓝[>] q) (𝓝 (path v q i)) := by
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u i) := by fun_prop
    exact h0.continuousAt.comp_continuousWithinAt ((path v).cadlag.1 q)
  refine ge_of_tendsto_of_frequently hc' ?_
  refine frequently_iff.2 fun {U} hU => ?_
  obtain ⟨w, hw, hU⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (hq.trans_lt h3)).1 hU
  obtain ⟨k, hk⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 (lt_min hw (hq.trans_lt h3)))
  exact ⟨_, hU ⟨hk.1, hk.2.trans_le (min_le_left _ _)⟩, hn k (hk.2.le.trans (min_le_right _ _)) i⟩

theorem scaled_lt {w : CornerPath} (hw : w.1 < ⊤) {L : ℝ} (hL : 0 < L) {t : ℝ≥0}
    (ht : (t : ℝ) < L * w.1.toReal) : ((Real.toNNReal L⁻¹ * t : ℝ≥0) : ℝ≥0∞) < w.1 := by
  rw [← ENNReal.coe_toNNReal hw.ne, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_mul,
    Real.coe_toNNReal _ (inv_pos.2 hL).le, inv_mul_lt_iff₀ hL]
  exact ht

theorem up_scaled {w : CornerPath} (hw : CornerRegular w) {L : ℝ} (hL : 0 ≤ L) {v : S12.PrimaryNode}
    (hp : path v = P661.limPath w L) (hl : life v = ENNReal.ofReal (L * w.1.toReal)) : Up v := by
  intro m hm
  rw [hl] at hm
  have hm' : (denseSeq ℝ≥0 m : ℝ) < L * w.1.toReal := by
    rw [← ENNReal.ofReal_coe_nnreal] at hm
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _)).1 hm
  rcases hL.eq_or_lt with rfl | hL
  · rw [zero_mul] at hm'
    exact absurd hm' (not_lt.2 (NNReal.coe_nonneg _))
  have ht := scaled_lt hw.2.1 hL hm'
  obtain ⟨d₀, hd₀, h₀⟩ := P165.away_of_regular hw .left _ ht
  obtain ⟨d₁, hd₁, h₁⟩ := P165.away_of_regular hw .right _ ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mul_pos hL (lt_min hd₀ hd₁))
  rw [one_div] at hn
  refine ⟨n, fun k hk i => hn.le.trans ?_⟩
  rw [hp, P661.limPath_apply]
  have hk' : Real.toNNReal L⁻¹ * denseSeq ℝ≥0 k ≤ Real.toNNReal L⁻¹ * denseSeq ℝ≥0 m := by gcongr
  fin_cases i
  · exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (h₀ _ hk')) hL.le
  · exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (h₁ _ hk')) hL.le

/-- Jumps between the times of a dense sequence. -/
def Jumpy (v : S12.PrimaryNode) : Prop := ∀ m n : ℕ, denseSeq ℝ≥0 m < denseSeq ℝ≥0 n →
  (denseSeq ℝ≥0 n : ℝ) ≤ (life v).toReal → ∃ σ : ℝ≥0, σ ∈ Ioo (denseSeq ℝ≥0 m) (denseSeq ℝ≥0 n) ∧ G (path v) σ ≠ 0

theorem Jumpy.dense {v : S12.PrimaryNode} (h : Jumpy v) {u w : ℝ≥0} (hu : u < w) (hw : (w : ℝ) ≤ (life v).toReal) :
    ∃ σ ∈ Ioo u w, G (path v) σ ≠ 0 := by
  obtain ⟨r, h1, h2⟩ := exists_between hu
  obtain ⟨m, hm⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h1)
  obtain ⟨n, hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h2)
  obtain ⟨σ, hσ, h3⟩ := h m n (hm.2.trans hn.1) ((NNReal.coe_le_coe.2 hn.2.le).trans hw)
  exact ⟨σ, ⟨hm.1.trans hσ.1, hσ.2.trans hn.2⟩, h3⟩

theorem jumpy_scaled {w : CornerPath} (hw : CornerRegular w) (hI : IntrinsicClock w) {L : ℝ} (hL : 0 ≤ L)
    {v : S12.PrimaryNode} (hp : path v = P661.limPath w L) (hl : life v = ENNReal.ofReal (L * w.1.toReal)) : Jumpy v := by
  intro m n hmn hn
  rw [hl, ENNReal.toReal_ofReal (mul_nonneg hL ENNReal.toReal_nonneg)] at hn
  rcases hL.eq_or_lt with rfl | hL
  · rw [zero_mul] at hn
    exact absurd ((zero_le (a := denseSeq ℝ≥0 m)).trans_lt hmn) (not_lt.2 (by exact_mod_cast hn))
  have hc : 0 < Real.toNNReal L⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have hcL : Real.toNNReal L⁻¹ * Real.toNNReal L = 1 := by
    rw [← Real.toNNReal_mul (inv_pos.2 hL).le, inv_mul_cancel₀ hL.ne', Real.toNNReal_one]
  obtain ⟨τ, h1, h2⟩ := exists_between hmn
  have ht := scaled_lt hw.2.1 hL ((NNReal.coe_lt_coe.2 h2).trans_le hn)
  obtain ⟨z, ⟨h3, h4⟩, h5⟩ := P472.jumps_dense hI .left (mul_lt_mul_of_pos_left h1 hc) ht
  have hz : Real.toNNReal L⁻¹ * (Real.toNNReal L * z) = z := by rw [← mul_assoc, hcL, one_mul]
  refine ⟨Real.toNNReal L * z, ⟨?_, ?_⟩, ?_⟩
  · rw [← hz] at h3; exact lt_of_mul_lt_mul_left h3 zero_le
  · rw [← hz] at h4; exact (lt_of_mul_lt_mul_left h4 zero_le).trans h2
  · obtain ⟨k, hk⟩ := ((P142.isJumpEnumeration.2 _).1 _).1 h5
    have h6 := P1379.jump_at hw hL (τ := Real.toNNReal L * z) (b := .left) (n := k) (by rw [hz]; exact hk)
    refine abs_pos.1 ?_
    rw [hp, h6]
    exact mul_pos hL (P660.jump_pos (by rw [hk]; rfl))

theorem node_jump_measurable (a : S12.Address) : Measurable fun q : S12.PrimaryInput × ℝ≥0 =>
    Sum.elim (fun _ => (0 : ℝ)) (fun v => G (path v) q.2) (q.1 a) := by
  have h1 : Measurable fun q : S12.PrimaryNode × ℝ≥0 => G (path q.1) q.2 :=
    G_measurable.comp ((P661.path_measurable.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable (fun q : (Unit × ℝ≥0) ⊕ (S12.PrimaryNode × ℝ≥0) =>
      Sum.elim (fun _ => (0 : ℝ)) (fun q => G (path q.1) q.2) q) := measurable_const.sumElim h1
  have h3 := h2.comp (MeasurableEquiv.sumProdDistrib Unit S12.PrimaryNode ℝ≥0).measurable
  have h4 : Measurable fun q : (Unit ⊕ S12.PrimaryNode) × ℝ≥0 =>
      Sum.elim (fun _ => (0 : ℝ)) (fun v => G (path v) q.2) q.1 := by
    convert h3 using 1
    funext ⟨u, τ⟩
    cases u <;> rfl
  have h5 : Measurable fun q : S12.PrimaryInput × ℝ≥0 => (q.1 a, q.2) :=
    ((measurable_pi_apply (X := fun _ : S12.Address => Unit ⊕ S12.PrimaryNode) a).comp measurable_fst).prodMk measurable_snd
  exact h4.comp h5

theorem jumpy_null (μ : Measure S12.PrimaryInput) [SFinite μ] :
    NullMeasurableSet {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Jumpy v} μ := by
  have e : {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Jumpy v} = ⋂ a : S12.Address, ⋂ m : ℕ, ⋂ n : ℕ,
      ({t | ∀ v, t a = .inr v → ¬ (denseSeq ℝ≥0 m < denseSeq ℝ≥0 n ∧ (denseSeq ℝ≥0 n : ℝ) ≤ (life v).toReal)} ∪
      {t : S12.PrimaryInput | ∃ σ : ℝ≥0, (t, σ) ∈ {q : S12.PrimaryInput × ℝ≥0 |
        q.2 ∈ Ioo (denseSeq ℝ≥0 m) (denseSeq ℝ≥0 n) ∧
          Sum.elim (fun _ => (0 : ℝ)) (fun v => G (path v) q.2) (q.1 a) ≠ 0}}) := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter, mem_union]
    constructor
    · intro h a m n
      cases hv : t a with
      | inl u => left; intro v hv; cases hv
      | inr v =>
        by_cases h1 : denseSeq ℝ≥0 m < denseSeq ℝ≥0 n ∧ (denseSeq ℝ≥0 n : ℝ) ≤ (life v).toReal
        · exact Or.inr (h a v hv m n h1.1 h1.2)
        · left; intro v' hv'; cases hv'; exact h1
    · intro h a v hv m n h1 h2
      rcases h a m n with h3 | ⟨σ, h3, h4⟩
      · exact absurd ⟨h1, h2⟩ (h3 v hv)
      · rw [hv] at h4; exact ⟨σ, h3, h4⟩
  rw [e]
  refine .iInter fun a => .iInter fun m => .iInter fun n => .union ?_ (MoT.Pf.S18_N7m.nullMeasurableSet_proj μ ?_)
  · refine (inr_measurable (Q := fun v => ¬ (_ ∧ _)) ?_ a).nullMeasurableSet
    exact ((MeasurableSet.const _).inter (measurableSet_le measurable_const life_measurable.ennreal_toReal)).compl
  · exact (measurable_snd measurableSet_Ioo).inter
      ((node_jump_measurable a) (measurableSet_singleton (0 : ℝ)).compl)

/-- **Both properties hold almost surely** for every marked extraction. -/
theorem limit_nodes (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : IsMarkedPrimaryExtraction p) :
    ∀ᵐ ω ∂p.law, Upright p ω ∧ Dense p ω := by
  have k1 := transfer h1 h3 (Q := Up) (fun μ _ => by
    have e : {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Up v} = ⋂ a, {t | ∀ v, t a = .inr v → Up v} := by
      ext t; simp only [mem_ofPred_eq, mem_iInter]
    rw [e]
    exact (MeasurableSet.iInter fun a => inr_measurable up_measurable a).nullMeasurableSet)
    (fun w hw _ L hL v e1 e2 => up_scaled hw hL e1 e2) hp
  have k2 := transfer h1 h3 (Q := Jumpy) (fun μ _ => jumpy_null μ)
    (fun w hw hI L hL v e1 e2 => jumpy_scaled hw hI hL e1 e2) hp
  filter_upwards [k1, k2] with ω k1 k2
  exact ⟨fun a v hv t ht => (k1 a v hv).held ht, fun a v hv u w hu hw => (k2 a v hv).dense hu hw⟩

end CriticalFK.P1291
