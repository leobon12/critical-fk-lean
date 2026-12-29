import CriticalFK.P1567Neg
import CriticalFK.P1291Marks

/-! P1567: the negative jumps of the limit nodes of every marked extraction are dense. -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1567
open S48 S08 I01 S07 P1153 P1311 P1291

/-- As `P1291.transfer`, for paths with dense negative jumps. -/
theorem transfer_neg (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Q : S12.PrimaryNode → Prop}
    (hQ : ∀ μ : Measure S12.PrimaryInput, SFinite μ → NullMeasurableSet {t | ∀ a v, t a = .inr v → Q v} μ)
    (hgood : ∀ w : CornerPath, CornerRegular w → NegDense w → ∀ L : ℝ, 0 ≤ L → ∀ v : S12.PrimaryNode,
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
  have clock := side (fan_neg h)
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

theorem rat_btwn {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h0 : (0 : ℚ) ≤ q := by exact_mod_cast (a.2.trans h1.le : (0:ℝ) ≤ q)
  exact ⟨⟨q, h0⟩, by rw [← NNReal.coe_lt_coe]; exact h1, by rw [← NNReal.coe_lt_coe]; exact h2⟩

/-- The signed form of `P1379.jump_at`. -/
theorem jump_signed {v : CornerPath} {L : ℝ} (hL : 0 < L) {τ : ℝ≥0} (hτ : 0 < τ) :
    G (P661.limPath v L) τ = L * (sideJump v .left (Real.toNNReal L⁻¹ * τ) + sideJump v .right (Real.toNNReal L⁻¹ * τ)) := by
  set c : ℝ≥0 := Real.toNNReal L⁻¹ with hc
  have hc0 : 0 < c := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have ht : ∀ t, tot (P661.limPath v L) t = L * sidePath v .left (c * t) + L * sidePath v .right (c * t) := fun t => by
    unfold tot; rw [P661.limPath_apply]; rfl
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ⟩
  have hm : Tendsto (fun t : ℝ≥0 => c * t) (𝓝[<] τ) (𝓝[<] (c * τ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ≥0 => c * t := by fun_prop
      exact (this.tendsto τ).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_lt_mul_of_pos_left ht hc0
  have hs : ∀ a, Tendsto (fun t => sidePath v a (c * t)) (𝓝[<] τ) (𝓝 (sideLeft v a (c * τ))) := fun a =>
    ((P142.cadlag_side v a).tendsto_nhdsLT_leftLim _).comp hm
  have h1 : Tendsto (tot (P661.limPath v L)) (𝓝[<] τ)
      (𝓝 (L * sideLeft v .left (c * τ) + L * sideLeft v .right (c * τ))) :=
    (((hs .left).const_mul L).add ((hs .right).const_mul L)).congr fun t => (ht t).symm
  unfold G
  rw [tendsto_nhds_unique (tot_left _ τ) h1, ht]
  unfold sideJump; ring

/-- Negative jumps between the times of a dense sequence. -/
def Falls (v : S12.PrimaryNode) : Prop := ∀ m n : ℕ, denseSeq ℝ≥0 m < denseSeq ℝ≥0 n →
  (denseSeq ℝ≥0 n : ℝ) ≤ (life v).toReal → ∃ σ : ℝ≥0, σ ∈ Ioo (denseSeq ℝ≥0 m) (denseSeq ℝ≥0 n) ∧ G (path v) σ < 0

theorem Falls.dense {v : S12.PrimaryNode} (h : Falls v) {u w : ℝ≥0} (hu : u < w) (hw : (w : ℝ) ≤ (life v).toReal) :
    ∃ σ ∈ Ioo u w, G (path v) σ < 0 := by
  obtain ⟨r, h1, h2⟩ := exists_between hu
  obtain ⟨m, hm⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h1)
  obtain ⟨n, hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h2)
  obtain ⟨σ, hσ, h3⟩ := h m n (hm.2.trans hn.1) ((NNReal.coe_le_coe.2 hn.2.le).trans hw)
  exact ⟨σ, ⟨hm.1.trans hσ.1, hσ.2.trans hn.2⟩, h3⟩

theorem falls_scaled {w : CornerPath} (hw : CornerRegular w) (hI : NegDense w) {L : ℝ} (hL : 0 ≤ L)
    {v : S12.PrimaryNode} (hp : path v = P661.limPath w L) (hl : life v = ENNReal.ofReal (L * w.1.toReal)) : Falls v := by
  intro m n hmn hn
  rw [hl, ENNReal.toReal_ofReal (mul_nonneg hL ENNReal.toReal_nonneg)] at hn
  rcases hL.eq_or_lt with rfl | hL
  · rw [zero_mul] at hn
    exact absurd ((zero_le (a := denseSeq ℝ≥0 m)).trans_lt hmn) (not_lt.2 (by exact_mod_cast hn))
  have hc : 0 < Real.toNNReal L⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have hcL : Real.toNNReal L⁻¹ * Real.toNNReal L = 1 := by
    rw [← Real.toNNReal_mul (inv_pos.2 hL).le, inv_mul_cancel₀ hL.ne', Real.toNNReal_one]
  have hlt := mul_lt_mul_of_pos_left hmn hc
  obtain ⟨t, t1, t2⟩ := rat_btwn hlt
  obtain ⟨s, s1, s2⟩ := rat_btwn t1
  obtain ⟨τ, h1, h2⟩ := exists_between hmn
  have ht : ((t : ℝ≥0) : ℝ≥0∞) < w.1 := by
    have h3 : (Real.toNNReal L * t : ℝ≥0) < denseSeq ℝ≥0 n := by
      have := mul_lt_mul_of_pos_left t2 (Real.toNNReal_pos.2 hL)
      rwa [← mul_assoc, mul_comm (Real.toNNReal L) (Real.toNNReal L⁻¹), hcL, one_mul] at this
    have h4 := scaled_lt hw.2.1 hL ((NNReal.coe_lt_coe.2 h3).trans_le hn)
    rwa [← mul_assoc, hcL, one_mul] at h4
  obtain ⟨k, ⟨j', hj', hneg⟩, a, j, hj, -, hju⟩ := hI s t (by exact_mod_cast s2) ht
  obtain rfl := Option.some.inj (hj.symm.trans hj')
  obtain ⟨z, b⟩ := j
  have hz : Real.toNNReal L⁻¹ * (Real.toNNReal L * z) = z := by rw [← mul_assoc, hcL, one_mul]
  have z0 : 0 < z := zero_le.trans_lt hju.1
  refine ⟨Real.toNNReal L * z, ⟨?_, ?_⟩, ?_⟩
  · have := s1.trans hju.1
    rw [← hz] at this; exact lt_of_mul_lt_mul_left this zero_le
  · have := hju.2.trans_lt t2
    dsimp only at this
    rw [← hz] at this; exact lt_of_mul_lt_mul_left this zero_le
  · rw [hp, jump_signed hL (mul_pos (Real.toNNReal_pos.2 hL) z0), hz]
    refine mul_neg_of_pos_of_neg hL ?_
    dsimp only at hneg
    rcases hw.2.2.2.2.2.2 z with h0 | h0 <;> cases b <;> simp only [h0, zero_add, add_zero] at hneg ⊢ <;>
      first | exact hneg | exact absurd hneg (lt_irrefl _)

theorem falls_null (μ : Measure S12.PrimaryInput) [SFinite μ] :
    NullMeasurableSet {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Falls v} μ := by
  have e : {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Falls v} = ⋂ a : S12.Address, ⋂ m : ℕ, ⋂ n : ℕ,
      ({t | ∀ v, t a = .inr v → ¬ (denseSeq ℝ≥0 m < denseSeq ℝ≥0 n ∧ (denseSeq ℝ≥0 n : ℝ) ≤ (life v).toReal)} ∪
      {t : S12.PrimaryInput | ∃ σ : ℝ≥0, (t, σ) ∈ {q : S12.PrimaryInput × ℝ≥0 |
        q.2 ∈ Ioo (denseSeq ℝ≥0 m) (denseSeq ℝ≥0 n) ∧
          Sum.elim (fun _ => (0 : ℝ)) (fun v => G (path v) q.2) (q.1 a) < 0}}) := by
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
      ((node_jump_measurable a) measurableSet_Iio)

/-- Negative jumps are dense in the life of every node. -/
def Falling {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ a v, (p.limit ω).tree a = .inr v → ∀ u w : ℝ≥0, u < w → (w : ℝ) ≤ (life v).toReal →
    ∃ σ ∈ Ioo u w, G (path v) σ < 0

theorem falling_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : IsMarkedPrimaryExtraction p) :
    ∀ᵐ ω ∂p.law, Falling p ω := by
  have k := transfer_neg h1 h3 (Q := Falls) (fun μ _ => falls_null μ)
    (fun w hw hI L hL v e1 e2 => falls_scaled hw hI hL e1 e2) hp
  exact k.mono fun ω k a v hv u w hu hw => (k a v hv).dense hu hw

#print axioms falling_ae
end CriticalFK.P1567
