import CriticalFK.P455Basic

/-! # P455, part 2. The Markov property against the harmonic function -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P455

variable {n1 : ℝ → ℝ → ℝ≥0∞} {μ : Measure SP}

/-- `1(a + w stays positive up to t) n₁(a + w_t, T - t)`. -/
def W (n1 : ℝ → ℝ → ℝ≥0∞) (t : ℝ≥0) (p : ℝ × ℝ) (w : SP) : ℝ≥0∞ :=
  if Srv t (p.1, w) then n1 (p.1 + w.val t) (p.2 - t) else 0

lemma measurable_W (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (t : ℝ≥0) :
    Measurable fun q : (ℝ × ℝ) × SP => W n1 t q.1 q.2 := by
  refine Measurable.ite ((measurable_fst.fst.prodMk measurable_snd) (measurableSet_Srv t)) ?_ measurable_const
  exact hn.comp ((measurable_fst.fst.add ((measurable_ev t).comp measurable_snd)).prodMk
    (measurable_fst.snd.sub_const _))

lemma measurable_W_right (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (t : ℝ≥0) (p : ℝ × ℝ) :
    Measurable (W n1 t p) := (measurable_W hn t).comp measurable_prodMk_left

/-- Mass of the paths which survive `u`, tested by the path up to `t`. -/
def R (n1 : ℝ → ℝ → ℝ≥0∞) (μ : Measure SP) (u t : ℝ≥0) (F : SP → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ w, W n1 u p w * F (stop t (tr p.1 w)) ∂μ

lemma measurable_R [SFinite μ] (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (u t : ℝ≥0) {F : SP → ℝ≥0∞}
    (hF : Measurable F) : Measurable (R n1 μ u t F) :=
  ((measurable_W hn u).mul (hF.comp ((measurable_stop_tr t).comp
    (measurable_fst.fst.prodMk measurable_snd)))).lintegral_prod_right'

/-- `Harmonic` with the measurable event. -/
lemma harm (hμ : S42.IsCauchySide μ) (hH : S42.Harmonic n1 μ) (t : ℝ≥0) :
    ∀ᵐ p : ℝ × ℝ, p ∈ S41.quadrant → (t : ℝ) < p.2 → n1 p.1 p.2 = ∫⁻ w, W n1 t p w ∂μ := by
  have := hμ.prob
  filter_upwards [(ae_restrict_iff' measurableSet_quadrant).1 (hH t),
    Measure.quasiMeasurePreserving_fst.ae (ae_srv (ν := μ) t)] with p hp hs hq ht
  rw [hp hq ht]
  refine lintegral_congr_ae ?_
  filter_upwards [hs] with w hw
  unfold W
  exact if_congr hw rfl rfl

/-! ## Past and future -/

lemma shift_law (hμ : S42.IsCauchySide μ) (d : ℝ≥0) : MeasurePreserving (P143.shift d) μ μ := by
  have := hμ.prob
  refine ⟨P143.measurable_shift d, P143.measure_ext_val ?_⟩
  rw [Measure.map_map measurable_subtype_coe (P143.measurable_shift d)]
  refine (MoT.Pf.S27_F1.identDistrib_of_isLevy (F04.Markov.isLevy_after hμ.levy d) hμ.levy fun t => ?_).map_eq
  have h := hμ.levy.stat d (d + t) le_self_add
  rwa [add_tsub_cancel_left] at h

lemma indep (hμ : S42.IsCauchySide μ) (t : ℝ≥0) : IndepFun (stop t) (P143.shift t) μ := by
  have := hμ.prob
  have h := F04.Markov.scalar_past_future hμ.levy measurable_ev t
  have h1 : Measurable fun (y : Iic t → ℝ) (s : ℝ≥0) => y ⟨min s t, min_le_right s t⟩ :=
    Measurable.of_eval fun s => measurable_pi_apply _
  have h2 := h.comp h1 measurable_id
  change Indep (MeasurableSpace.comap (stop t) (MeasurableSpace.comap Subtype.val MeasurableSpace.pi))
    (MeasurableSpace.comap (P143.shift t) (MeasurableSpace.comap Subtype.val MeasurableSpace.pi)) μ
  rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  exact h2

lemma lintegral_split (hμ : S42.IsCauchySide μ) (t : ℝ≥0) {Φ : SP × SP → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w, Φ (stop t w, P143.shift t w) ∂μ = ∫⁻ w, ∫⁻ w', Φ (stop t w, w') ∂μ ∂μ := by
  have := hμ.prob
  have h := (indepFun_iff_map_prod_eq_prod_map_map (measurable_stop t).aemeasurable
    (P143.measurable_shift t).aemeasurable).1 (indep hμ t)
  rw [(shift_law hμ t).map_eq] at h
  have hp : IsProbabilityMeasure (μ.map (stop t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_stop t).aemeasurable).mpr inferInstance
  rw [← lintegral_map hΦ ((measurable_stop t).prodMk (P143.measurable_shift t)), h, lintegral_prod _ hΦ.aemeasurable,
    lintegral_map hΦ.lintegral_prod_right' (measurable_stop t)]

lemma srv_stop (t : ℝ≥0) (a : ℝ) (w : SP) : Srv t (a, stop t w) ↔ Srv t (a, w) := by
  unfold Srv
  refine exists_congr fun m => and_congr (by simp) (forall_congr' fun q => ?_)
  refine imp_congr_right fun hq => ?_
  simp [min_eq_left hq]

lemma pos_split {t u : ℝ≥0} (h : t ≤ u) (a : ℝ) (w : SP) :
    Pos u (a, w) ↔ Pos t (a, w) ∧ Pos (u - t) (a + w.val t, P143.shift t w) := by
  constructor
  · intro hp
    refine ⟨fun s hs => hp s (hs.trans h), fun s hs => ?_⟩
    have := hp (t + s) (by rw [← add_tsub_cancel_of_le h]; gcongr)
    change 0 < a + w.val (t + s) at this
    change 0 < a + w.val t + (w.val (t + s) - w.val t)
    linarith
  · rintro ⟨h1, h2⟩ s hs
    rcases le_total s t with h' | h'
    · exact h1 s h'
    · have := h2 (s - t) (tsub_le_tsub_right hs t)
      change 0 < a + w.val t + (w.val (t + (s - t)) - w.val t) at this
      rw [add_tsub_cancel_of_le h'] at this
      change 0 < a + w.val s
      linarith

/-- **Consistency**: for a test of the path up to `t` it does not matter at which later time the harmonic function is read. -/
theorem consistent (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : S42.IsCauchySide μ)
    (hH : S42.Harmonic n1 μ) {t u : ℝ≥0} (h : t ≤ u) :
    ∀ᵐ p : ℝ × ℝ, (u : ℝ) < p.2 → ∀ F : SP → ℝ≥0∞, Measurable F → R n1 μ u t F p = R n1 μ t t F p := by
  have := hμ.prob
  have h1 : ∀ᵐ p : ℝ × ℝ, ∀ᵐ w ∂μ, p + (w.val t, -(t : ℝ)) ∈ S41.quadrant →
      ((u - t : ℝ≥0) : ℝ) < (p + (w.val t, -(t : ℝ))).2 →
      n1 (p + (w.val t, -(t : ℝ))).1 (p + (w.val t, -(t : ℝ))).2 =
        ∫⁻ w', W n1 (u - t) (p + (w.val t, -(t : ℝ))) w' ∂μ :=
    ae_move (l := (volume : Measure (ℝ × ℝ))) ((measurable_ev t).prodMk measurable_const) (harm hμ hH (u - t))
  have h2 := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) |>.ae
    (ae_srv (ν := μ) u)
  have h3 := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) |>.ae
    (ae_srv (ν := μ) t)
  have h4 := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) |>.ae
    (ae_pos_iff (ν := μ) (u - t) (measurable_ev t) (P143.measurable_shift t))
  filter_upwards [h1, h2, h3, h4] with p h1 h2 h3 h4 hp F hF
  let Φ : SP × SP → ℝ≥0∞ := fun q => (if Srv t (p.1, q.1) then F (stop t (tr p.1 q.1)) else 0) *
    W n1 (u - t) (p.1 + q.1.val t, p.2 - t) q.2
  have hΦ : Measurable Φ := by
    refine Measurable.mul ?_ ?_
    · refine Measurable.ite ((measurable_const.prodMk measurable_fst) (measurableSet_Srv t)) ?_ measurable_const
      exact hF.comp ((measurable_stop_tr t).comp (measurable_const.prodMk measurable_fst))
    · exact (measurable_W hn (u - t)).comp (((measurable_const.add
        ((measurable_ev t).comp measurable_fst)).prodMk measurable_const).prodMk measurable_snd)
  have hst : ∀ w : SP, stop t (tr p.1 (stop t w)) = stop t (tr p.1 w) := fun w => by
    apply Subtype.ext; funext s; simp
  calc R n1 μ u t F p = ∫⁻ w, Φ (stop t w, P143.shift t w) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [h2, h3, h4] with w h2 h3 h4
        have e : Srv u (p.1, w) ↔ Srv t (p.1, w) ∧ Srv (u - t) (p.1 + w.val t, P143.shift t w) := by
          rw [← h2, ← h3, ← h4, pos_split h]
        simp only [Φ, W, srv_stop, hst, stop_val, min_self, e, ite_and]
        have e1 : p.1 + w.val t + (P143.shift t w).val (u - t) = p.1 + w.val u := by
          rw [P143.shift_val, add_tsub_cancel_of_le h]; ring
        have e2 : p.2 - (t : ℝ) - ((u - t : ℝ≥0) : ℝ) = p.2 - u := by
          rw [NNReal.coe_sub h]; ring
        rw [e1, e2]
        split_ifs <;> simp [mul_comm]
    _ = ∫⁻ w, ∫⁻ w', Φ (stop t w, w') ∂μ ∂μ := lintegral_split hμ t hΦ
    _ = R n1 μ t t F p := by
        refine lintegral_congr_ae ?_
        filter_upwards [h1] with w h1
        simp only [Φ, srv_stop, hst, stop_val, min_self]
        rw [lintegral_const_mul _ (measurable_W_right hn _ _)]
        unfold W
        split_ifs with hs
        · have hpos := hs.pos t le_rfl
          have hq : p + (w.val t, -(t : ℝ)) = (p.1 + w.val t, p.2 - t) := by
            ext <;> simp [sub_eq_add_neg]
          have htu : (t : ℝ) ≤ u := h
          rw [hq] at h1
          have := h1 ⟨hpos, show (0 : ℝ) < p.2 - t by linarith⟩
            (show ((u - t : ℝ≥0) : ℝ) < p.2 - t by rw [NNReal.coe_sub h]; linarith)
          dsimp only at this
          rw [this, mul_comm]
          rfl
        · simp

/-- The clause `pre` of a bridge in the form used here. -/
lemma pre_iff {t : ℝ≥0} {p : ℝ × ℝ} {F : SP → ℝ≥0∞}
    (hs : ∀ᵐ w ∂μ, Pos t (p.1, w) ↔ Srv t (p.1, w)) :
    ∫⁻ w, (if ∀ s ≤ t, 0 < p.1 + w.val s then F (stop t (tr p.1 w)) * n1 (p.1 + w.val t) (p.2 - t) else 0) ∂μ =
      R n1 μ t t F p := by
  refine lintegral_congr_ae ?_
  filter_upwards [hs] with w hw
  unfold W
  rw [ite_mul, zero_mul]
  exact if_congr hw (mul_comm _ _) rfl

end CriticalFK.P455
