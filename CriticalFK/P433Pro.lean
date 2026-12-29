import CriticalFK.P433Pt
import CriticalFK.P189Borel

/-! P433, part R: the two tests come together in the mean. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open MoT.S04L4 (dil)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

variable {g : ℝ} {c : Cpl} {S : Sq g} {x M' : ℝ} {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞}

theorem mk_k (c : Cpl) {η : ℝ} (H : Hlf (dDr η)) (a l x M' : ℝ) : Measurable (c.k H a l x M') := by
  have m1 : Measurable fun r : TwoSided × Om => c.W H (M' - 2 / η * Real.log (l * x), r) := (c.mW H).comp measurable_prodMk_left
  have m2 : Measurable fun r : TwoSided × Om => 2 / η * Real.log (l * x / (c.X η a r.2).toReal) :=
    (Real.measurable_log.comp ((c.mX.comp measurable_snd).ennreal_toReal.const_div _)).const_mul _
  exact (S24N12.measurable_tagFld η a 1).comp (m1.prodMk m2)

theorem mDt (hχ : Measurable χ) (hG : Measurable G) (n : ℕ) : Measurable (Dt c S x M' χ G n) := by
  have m1 := (measurable_thE (η := S.η n) hχ hG).comp (mk_k c (S.H n) (1 / S.η n) (S.l n) x M')
  have m2 := (measurable_thB (η := S.η n) hχ hG).comp (c.mkB (a := 1 / S.η n) (l := S.l n) (S.H n) x M')
  exact (m1.sub m2).add (m2.sub m1)

theorem cont_meas (hG : Continuous G) : Measurable G := by
  let e := ENNReal.orderIsoUnitIntervalBirational.toHomeomorph
  have h1 : Continuous fun y => ((e (G y) : I) : ℝ) := continuous_subtype_val.comp (e.continuous.comp hG)
  have h2 : Measurable fun y => ((e (G y) : I) : ℝ) := P98.measurable_weak_state _ h1
  have h3 : Measurable fun y => e (G y) := h2.subtype_mk
  have h4 := e.symm.continuous.measurable.comp h3
  have h5 : (⇑e.symm ∘ fun y => e (G y)) = G := funext fun y => e.symm_apply_apply (G y)
  rwa [h5] at h4

/-- The samples redrawn so that the bead of the main term is fixed. -/
theorem redrawn (c : Cpl) (S : Sq g) (x M' : ℝ) (n : ℕ) : ∃ t : (TwoSided × HField) × I → TwoSided × Om,
    MeasurePreserving t ((twoSided.prod latL).prod volume) QQ ∧ ∀ᵐ p ∂((twoSided.prod latL).prod (volume : Measure I)), c.om (S.H n) (S.l n) x M' c.Y' (t p) = p.1 := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have b : StandardBorelSpace TwoSided := inferInstance
  have b2 : StandardBorelSpace Om := inferInstanceAs (StandardBorelSpace (HField × I))
  have mp := c.mpom (S.H n) (S.l n) x M' c.mY' c.lawY'
  obtain ⟨t, mt, ht⟩ := S24N15A.redraw (R := QQ) mp.measurable.aemeasurable
  rw [mp.map_eq] at ht
  refine ⟨t, ⟨mt, ?_⟩, ?_⟩
  · have h := congrArg (fun m => m.map Prod.snd) ht
    rw [Measure.map_map measurable_snd (measurable_fst.prodMk mt)] at h
    exact h.trans ((Measure.map_map measurable_snd (mp.measurable.prodMk measurable_id)).trans Measure.map_id)
  · have m1 : Measurable fun q : (TwoSided × HField) × I => (q.1, t q) := measurable_fst.prodMk mt
    have m2 : Measurable fun q : (TwoSided × HField) × (TwoSided × Om) => c.om (S.H n) (S.l n) x M' c.Y' q.2 := mp.measurable.comp measurable_snd
    have hs : MeasurableSet {q : (TwoSided × HField) × (TwoSided × Om) | c.om (S.H n) (S.l n) x M' c.Y' q.2 = q.1} := measurableSet_eq_fun m2 measurable_fst
    have h : ∀ᵐ q ∂(QQ.map fun y => (c.om (S.H n) (S.l n) x M' c.Y' y, y)), c.om (S.H n) (S.l n) x M' c.Y' q.2 = q.1 :=
      (ae_map_iff (mp.measurable.prodMk measurable_id).aemeasurable hs).2 (ae_of_all _ fun y => rfl)
    rw [← ht] at h
    exact (ae_map_iff m1.aemeasurable hs).1 h

/-- **The distance of the tests is small in probability**, for bounded heights. -/
theorem Cpl.dt_sm (c : Cpl) : ∃ g ∈ Ico (3 / 2 : ℝ) 2, ∀ (S : Sq g) (x M' : ℝ), 0 < x → (∀ᵐ r ∂QQ, Good c S x M' r) →
    ∀ (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞), Continuous χ → Continuous G → (∀ p, χ p ≠ ⊤) → (∀ y, G y ≠ ⊤) → ∀ K : ℝ,
      Sm QQ fun n => {r | |c.xi (S.η n) (1 / S.η n) r.2| ≤ K}.indicator (Dt c S x M' χ G n) := by
  obtain ⟨g₁, hg₁, h1⟩ := c.errs
  obtain ⟨g₂, hg₂, h2⟩ := beads_conv
  refine ⟨max g₁ g₂, ⟨hg₁.1.trans (le_max_left _ _), max_lt hg₁.2 hg₂.2⟩, fun S x M' hx hF χ G hχ hG fχ fG K ε hε => ?_⟩
  have hg : 3 / 2 ≤ max g₁ g₂ := hg₁.1.trans (le_max_left _ _)
  have mD : ∀ (S : Sq (max g₁ g₂)) n, Measurable ({r : TwoSided × Om | |c.xi (S.η n) (1 / S.η n) r.2| ≤ K}.indicator (Dt c S x M' χ G n)) := fun S n =>
    (mDt hχ.measurable (cont_meas hG) n).indicator (measurableSet_le ((c.mxi.comp measurable_snd).abs) measurable_const)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  -- the new sequence
  let S' : Sq (max g₁ g₂) := S.sub ns hns
  have hF' : ∀ᵐ r ∂QQ, Good c S' x M' r := hF.mono fun r F n => F (ns n)
  obtain ⟨φ, hφ, h3⟩ := h2 S'.η (fun n => ⟨(le_max_right _ _).trans_lt (S'.mem n).1, (S'.mem n).2⟩) S'.two (fun n => dDr (S'.η n)) 0
    (fun n => dDr_mem (S'.m32 hg n)) (by
      have h : Tendsto (fun n => 2 / S'.η n - S'.η n / 2) atTop (𝓝 0) := by
        have h := (Tendsto.div (tendsto_const_nhds (x := (2 : ℝ))) S'.two two_ne_zero).sub (S'.two.div_const 2)
        rw [div_self two_ne_zero, sub_self] at h; exact h
      exact h.congr fun n => (dDr_eq (by linarith [(S'.m32 hg n).1])).symm)
  choose t ht1 ht2 using fun n => redrawn c S' x M' n
  let S₁ : Sq g₁ := ⟨S'.η, S'.l, S'.H, fun n => ⟨(le_max_left _ _).trans_lt (S'.mem n).1, (S'.mem n).2⟩, S'.two, S'.l0, S'.lz⟩
  have e1 : Sm QQ (er c S' x M') := h1 S₁ x M' hx hF'
  have e2 : Sm ((twoSided.prod latL).prod (volume : Measure I)) fun n p => er c S' x M' (φ n) (t (φ n) p) := by
    have e3 := e1.comp ht1
    exact fun δ hδ => (e3 δ hδ).comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, h4⟩ := e2.sub
  have hθ : Tendsto (fun j => φ (ψ j)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  refine ⟨fun j => φ (ψ j), ?_⟩
  have hu := (Sq.u_top (S := S') hg hx).eventually_lt_atBot M'
  have m1 : MeasurePreserving (Prod.fst : (TwoSided × HField) × I → TwoSided × HField) ((twoSided.prod latL).prod volume) (twoSided.prod latL) := measurePreserving_fst
  have fin : Sm ((twoSided.prod latL).prod (volume : Measure I)) fun j p =>
      {r : TwoSided × Om | |c.xi (S'.η (φ (ψ j))) (1 / S'.η (φ (ψ j))) r.2| ≤ K}.indicator (Dt c S' x M' χ G (φ (ψ j))) (t (φ (ψ j)) p) := by
    refine sm_ae (fun j => (mD S' _).comp (ht1 _).measurable) ?_
    rw [← noise_eq] at h3
    filter_upwards [m1.quasiMeasurePreserving.ae h3, h4, ae_all_iff.2 ht2, ae_all_iff.2 fun n => (ht1 n).quasiMeasurePreserving.ae hF'] with p C h5 h6 h7
    exact pt (S := S'.sub _ hθ) (r := fun j => t (φ (ψ j)) p) hg hx hχ hG fχ fG (fun j => h6 _) (C.sub hψ.tendsto_atTop) ((hθ.eventually hu).mono fun j hj => h7 _ _ hj) h5 K
  refine (fin ε hε).congr fun j => ?_
  exact (ht1 (φ (ψ j))).measure_preimage (measurableSet_le measurable_const (mD S' (φ (ψ j)))).nullMeasurableSet

/-- **The two tests come together in the mean.** -/
theorem Cpl.dt_mean (c : Cpl) : ∃ g ∈ Ico (3 / 2 : ℝ) 2, ∀ (S : Sq g) (x M' : ℝ), 0 < x → (∀ᵐ r ∂QQ, Good c S x M' r) →
    ∀ (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞), Continuous χ → Continuous G → (∀ p, χ p ≠ ⊤) → (∀ y, G y ≠ ⊤) →
    ∀ B : ℝ≥0∞, B < ⊤ → (∀ p y, χ p * G y ≤ B) →
      Tendsto (fun n => ∫⁻ r, c.X (S.η n) (1 / S.η n) r.2 ^ (2 * (1 / S.η n) / S.η n - 1) * Dt c S x M' χ G n r ∂QQ) atTop (𝓝 0) := by
  obtain ⟨g₁, hg₁, h1⟩ := c.dt_sm
  obtain ⟨q, g₂, C, hq, hg₂, hC, h2⟩ := c.xn_mom
  refine ⟨max g₁ g₂, ⟨hg₁.1.trans (le_max_left _ _), max_lt hg₁.2 hg₂.2⟩, fun S x M' hx hF χ G hχ hG fχ fG B hB hb => ?_⟩
  have hg : 3 / 2 ≤ max g₁ g₂ := hg₁.1.trans (le_max_left _ _)
  let S₁ : Sq g₁ := ⟨S.η, S.l, S.H, fun n => ⟨(le_max_left _ _).trans_lt (S.mem n).1, (S.mem n).2⟩, S.two, S.l0, S.lz⟩
  have ps : MeasurePreserving (Prod.snd : TwoSided × Om → Om) QQ P1 := measurePreserving_snd
  have mg : ∀ n, S.η n ∈ Ioo g₂ 2 := fun n => ⟨(le_max_right _ _).trans_lt (S.mem n).1, (S.mem n).2⟩
  let A : ℕ → ℝ → Set (TwoSided × Om) := fun n K => {r | |c.xi (S.η n) (1 / S.η n) r.2| ≤ K}
  let D : ℕ → ℝ → TwoSided × Om → ℝ≥0∞ := fun n K => (A n K).indicator (Dt c S x M' χ G n)
  have hsm : ∀ K, Sm QQ fun n => D n K := fun K => h1 S₁ x M' hx hF χ G hχ hG fχ fG K
  have mA : ∀ n K, MeasurableSet (A n K) := fun n K => measurableSet_le ((c.mxi.comp measurable_snd).abs) measurable_const
  have mD : ∀ n K, Measurable (D n K) := fun n K => (mDt hχ.measurable (cont_meas hG) n).indicator (mA n K)
  have hD : ∀ n r, Dt c S x M' χ G n r ≤ 2 * B := fun n r => dst_bd (hb _ _) (hb _ _)
  have h2B : 2 * B < ⊤ := ENNReal.mul_lt_top (by norm_num) hB
  let w : ℕ → TwoSided × Om → ℝ≥0∞ := fun n r => c.X (S.η n) (1 / S.η n) r.2 ^ (2 * (1 / S.η n) / S.η n - 1)
  have mw : ∀ n, Measurable (w n) := fun n => (c.mX.comp measurable_snd).pow_const _
  have mi : ∀ n, Measurable fun r : TwoSided × Om => (c.X (S.η n) (1 / S.η n) r.2)⁻¹ ^ (2 : ℝ) := fun n => (c.mX.comp measurable_snd).inv.pow_const _
  have hi : ∀ n, ∫⁻ r, (c.X (S.η n) (1 / S.η n) r.2)⁻¹ ^ (2 : ℝ) ∂QQ ≤ C := fun n =>
    (ps.lintegral_comp (f := fun y => (c.X (S.η n) (1 / S.η n) y)⁻¹ ^ (2 : ℝ)) (c.mX.inv.pow_const _)).le.trans (h2 _ (mg n)).1
  -- the weight
  have w1 : ∀ n r, ∀ k : ℕ, w n r ≤ (k + 2 : ℝ≥0∞) + (k + 1 : ℝ≥0∞)⁻¹ * (c.X (S.η n) (1 / S.η n) r.2)⁻¹ ^ (2 : ℝ) := fun n r k => by
    have hs := s_mem (S.m32 hg n)
    have e1 : w n r ≤ 1 + (c.X (S.η n) (1 / S.η n) r.2)⁻¹ := by
      have := rpow_neg_small (x := c.X (S.η n) (1 / S.η n) r.2) hs.1 (hs.2.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
      rwa [neg_neg, ENNReal.rpow_neg_one] at this
    refine e1.trans ?_
    generalize (c.X (S.η n) (1 / S.η n) r.2)⁻¹ = z
    have hk0 : (k + 1 : ℝ≥0∞) ≠ 0 := by positivity
    have hkt : (k + 1 : ℝ≥0∞) ≠ ⊤ := by finiteness
    have e2 : z ≤ (k + 1 : ℝ≥0∞) + (k + 1 : ℝ≥0∞)⁻¹ * z ^ (2 : ℝ) := by
      rcases le_total z (k + 1) with h | h
      · exact h.trans le_self_add
      · refine le_trans ?_ le_add_self
        rw [ENNReal.rpow_two, sq, ← mul_assoc]
        refine le_mul_of_one_le_left' ?_
        calc (1 : ℝ≥0∞) = (k + 1 : ℝ≥0∞)⁻¹ * (k + 1) := (ENNReal.inv_mul_cancel hk0 hkt).symm
          _ ≤ (k + 1 : ℝ≥0∞)⁻¹ * z := mul_le_mul_right h _
    calc 1 + z ≤ 1 + ((k + 1 : ℝ≥0∞) + (k + 1 : ℝ≥0∞)⁻¹ * z ^ (2 : ℝ)) := by gcongr
      _ = _ := by ring
  -- bounded heights
  have key1 : ∀ K, Tendsto (fun n => ∫⁻ r, w n r * D n K r ∂QQ) atTop (𝓝 0) := fun K => by
    have k0 : Tendsto (fun n => ∫⁻ r, D n K r ∂QQ) atTop (𝓝 0) := by
      refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
      have hε2 := ENNReal.half_pos hε.ne'
      have h3 : Tendsto (fun n => 2 * B * QQ {r | ε / 2 ≤ D n K r}) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul (hsm K _ hε2) (Or.inr h2B.ne)
      filter_upwards [h3.eventually (gt_mem_nhds hε2)] with n hn
      have mS : MeasurableSet {r | ε / 2 ≤ D n K r} := measurableSet_le measurable_const (mD n K)
      calc ∫⁻ r, D n K r ∂QQ ≤ ∫⁻ r, (ε / 2 + {r | ε / 2 ≤ D n K r}.indicator (fun _ => 2 * B) r) ∂QQ := lintegral_mono fun r => by
            by_cases h : ε / 2 ≤ D n K r
            · rw [indicator_of_mem (show r ∈ {r | ε / 2 ≤ D n K r} from h)]
              exact (indicator_le_self (A n K) _ r).trans ((hD n r).trans le_add_self)
            · exact (not_le.1 h).le.trans le_self_add
        _ = ε / 2 + 2 * B * QQ {r | ε / 2 ≤ D n K r} := by
            rw [lintegral_add_left measurable_const, lintegral_indicator_const mS]; simp
        _ ≤ ε := (add_le_add le_rfl hn.le).trans (ENNReal.add_halves ε).le
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    have hε2 := ENNReal.half_pos hε.ne'
    have h4 : Tendsto (fun k : ℕ => (k + 1 : ℝ≥0∞)⁻¹ * (2 * B * C)) atTop (𝓝 0) := by
      have h5 : Tendsto (fun k : ℕ => (k + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
        have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def] using this
      simpa using ENNReal.Tendsto.mul_const h5 (Or.inr (ENNReal.mul_lt_top h2B hC).ne)
    obtain ⟨k, hk⟩ := (h4.eventually (gt_mem_nhds hε2)).exists
    have h6 : Tendsto (fun n => (k + 2 : ℝ≥0∞) * ∫⁻ r, D n K r ∂QQ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul k0 (Or.inr (by finiteness))
    filter_upwards [h6.eventually (gt_mem_nhds hε2)] with n hn
    calc ∫⁻ r, w n r * D n K r ∂QQ ≤ ∫⁻ r, ((k + 2 : ℝ≥0∞) * D n K r + (k + 1 : ℝ≥0∞)⁻¹ * (2 * B * (c.X (S.η n) (1 / S.η n) r.2)⁻¹ ^ (2 : ℝ))) ∂QQ :=
          lintegral_mono fun r => by
            refine (mul_le_mul_left (w1 n r k) _).trans ?_
            rw [add_mul]
            refine add_le_add le_rfl ?_
            rw [mul_assoc, mul_comm (2 * B)]
            exact mul_le_mul_right (mul_le_mul_right ((indicator_le_self (A n K) _ r).trans (hD n r)) _) _
      _ = (k + 2 : ℝ≥0∞) * ∫⁻ r, D n K r ∂QQ + (k + 1 : ℝ≥0∞)⁻¹ * (2 * B * ∫⁻ r, (c.X (S.η n) (1 / S.η n) r.2)⁻¹ ^ (2 : ℝ) ∂QQ) := by
          rw [lintegral_add_left ((mD n K).const_mul _), lintegral_const_mul _ (mD n K), lintegral_const_mul _ ((mi n).const_mul _), lintegral_const_mul _ (mi n)]
      _ ≤ ε / 2 + ε / 2 := add_le_add hn.le ((mul_le_mul_right (mul_le_mul_right (hi n) _) _).trans hk.le)
      _ = ε := ENNReal.add_halves ε
  -- all heights
  have key2 : ∀ n K, ∫⁻ r, w n r * Dt c S x M' χ G n r ∂QQ ≤ ∫⁻ r, w n r * D n K r ∂QQ + 2 * B * (C * ENNReal.ofReal (Real.exp (-(q / 2 * K)))) := fun n K => by
    have mI : Measurable ({y | K < |c.xi (S.η n) (1 / S.η n) y|}.indicator fun y => c.X (S.η n) (1 / S.η n) y ^ (2 * (1 / S.η n) / S.η n - 1)) :=
      (c.mX.pow_const _).indicator (measurableSet_lt measurable_const c.mxi.abs)
    calc _ ≤ ∫⁻ r, (w n r * D n K r + 2 * B * {y | K < |c.xi (S.η n) (1 / S.η n) y|}.indicator (fun y => c.X (S.η n) (1 / S.η n) y ^ (2 * (1 / S.η n) / S.η n - 1)) r.2) ∂QQ :=
          lintegral_mono fun r => by
            by_cases h : |c.xi (S.η n) (1 / S.η n) r.2| ≤ K
            · rw [show D n K r = Dt c S x M' χ G n r from indicator_of_mem (show r ∈ A n K from h) _]; exact le_self_add
            · rw [indicator_of_mem (show r.2 ∈ {y | K < |c.xi (S.η n) (1 / S.η n) y|} from not_le.1 h)]
              refine le_trans ?_ le_add_self
              rw [mul_comm]; exact mul_le_mul_left (hD n r) _
      _ = ∫⁻ r, w n r * D n K r ∂QQ + 2 * B * ∫⁻ y, {y | K < |c.xi (S.η n) (1 / S.η n) y|}.indicator (fun y => c.X (S.η n) (1 / S.η n) y ^ (2 * (1 / S.η n) / S.η n - 1)) y ∂P1 := by
          refine (lintegral_add_left ((mw n).mul (mD n K)) _).trans ?_
          congr 1
          exact (lintegral_const_mul _ (mI.comp measurable_snd)).trans (congrArg _ (ps.lintegral_comp mI))
      _ ≤ _ := by gcongr; exact (h2 _ (mg n)).2.2.2 K
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε2 := ENNReal.half_pos hε.ne'
  have h7 : Tendsto (fun K : ℝ => 2 * B * (C * ENNReal.ofReal (Real.exp (-(q / 2 * K))))) atTop (𝓝 0) := by
    have h8 : Tendsto (fun K : ℝ => ENNReal.ofReal (Real.exp (-(q / 2 * K)))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (half_pos hq)))
      simpa [Function.comp_def] using this
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h8 (Or.inr hC.ne)) (Or.inr h2B.ne)
  obtain ⟨K, hK⟩ := (h7.eventually (gt_mem_nhds hε2)).exists
  filter_upwards [(key1 K).eventually (gt_mem_nhds hε2)] with n hn
  exact (key2 n K).trans ((add_le_add hn.le hK.le).trans (ENNReal.add_halves ε).le)

end CriticalFK.P433
