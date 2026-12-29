import CriticalFK.P766JPlan

/-! Copy of `P853` for the path `jumpReadout` (P766).
P853: `P470.Gap2`, limits from the right. The law of the remaining disk at countably many times `σ k` gives the law at `T`, if almost surely
some `σ k` lies in each `(T, T + ε)`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J.P853
open CriticalFK.P470
open S05 S07 S11 S44 P470
open P104 (cn ctest GoodD jInt)
open F04 (positiveQuadrant)
open LQGMetric (CoordJ)

variable {T : LengthPath → ℝ≥0∞} {σ : ℕ → LengthPath → ℝ≥0∞}

/-- `σ k` is the first of the least times behind `T` among the first `N`, and the path is positive there. -/
def Bt (T : LengthPath → ℝ≥0∞) (σ : ℕ → LengthPath → ℝ≥0∞) (N k : ℕ) : Set LengthPath :=
  {v | T v < σ k v ∧ σ k v < ⊤ ∧ (∀ j < N, T v < σ j v → σ k v < σ j v ∨ (σ k v = σ j v ∧ k ≤ j)) ∧ (v.val (σ k v).toNNReal) ∈ positiveQuadrant}

theorem fin_ex {x : ℝ≥0∞} (h : x ≠ ⊤) : ∃ r : ℝ≥0, (r : ℝ≥0∞) = x := ⟨x.toNNReal, ENNReal.coe_toNNReal h⟩

theorem meas_quad : MeasurableSet positiveQuadrant :=
  (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)

theorem open_quad : IsOpen positiveQuadrant :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

theorem Bt_meas (hT : Measurable T) (hσ : ∀ k, Measurable (σ k)) (N k : ℕ) : MeasurableSet (Bt T σ N k) := by
  have h1 : MeasurableSet {v | T v < σ k v} := measurableSet_lt hT (hσ k)
  have h2 : MeasurableSet {v | σ k v < ⊤} := measurableSet_lt (hσ k) measurable_const
  have h3 : MeasurableSet {v | ∀ j < N, T v < σ j v → σ k v < σ j v ∨ (σ k v = σ j v ∧ k ≤ j)} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    have a1 : MeasurableSet {v | T v < σ j v} := measurableSet_lt hT (hσ j)
    have a2 : MeasurableSet {v | σ k v < σ j v} := measurableSet_lt (hσ k) (hσ j)
    have a3 : MeasurableSet {v | σ k v = σ j v} := measurableSet_eq_fun (hσ k) (hσ j)
    exact a1.imp (a2.union (a3.inter (MeasurableSet.const (k ≤ j))))
  have h4 : MeasurableSet {v : LengthPath | (v.val (σ k v).toNNReal) ∈ positiveQuadrant} :=
    (P104.measurable_eval measurable_id (hσ k).ennreal_toNNReal) meas_quad
  exact h1.inter (h2.inter (h3.inter h4))

theorem Bt_agree (hT : StableO T) (hC : ∀ k, StableC (σ k)) {N k : ℕ} {v v' : LengthPath} {s : ℝ≥0} (hs : σ k v = s) (h : Agree s v v')
    (hv : v ∈ Bt T σ N k) : v' ∈ Bt T σ N k ∧ T v' = T v := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  have hs' : σ k v' = s := hC k v v' s hs h
  obtain ⟨t, ht⟩ := fin_ex (h1.trans h2).ne
  have hts : t < s := by rw [← ht, hs] at h1; exact ENNReal.coe_lt_coe.1 h1
  have hT' : T v' = T v := (hT v v' t s ht.symm hts h).trans ht
  refine ⟨⟨by rw [hT', hs', ← hs]; exact h1, by rw [hs']; exact ENNReal.coe_lt_top, fun j hj hlt => ?_, ?_⟩, hT'⟩
  · rw [hs']
    by_contra hc
    have hle : σ j v' ≤ s := by
      by_contra h5; exact hc (Or.inl (not_le.1 h5))
    obtain ⟨r, hr⟩ := fin_ex (hle.trans_lt ENNReal.coe_lt_top).ne
    have hrs : r ≤ s := by rw [← hr] at hle; exact ENNReal.coe_le_coe.1 hle
    have e : σ j v = r := hC j v' v r hr.symm (h.symm.mono hrs)
    rw [hr] at e
    have := h3 j hj (by rw [e, ← hT']; exact hlt)
    rw [e, hs] at this
    exact hc this
  · rw [hs'] ; rw [hs] at h4
    simp only [ENNReal.toNNReal_coe] at h4 ⊢
    rw [← h s le_rfl]; exact h4

theorem Bt_iff (hT : StableO T) (hC : ∀ k, StableC (σ k)) {N k : ℕ} {v v' : LengthPath} {s : ℝ≥0} (hs : σ k v = s) (h : Agree s v v') :
    v' ∈ Bt T σ N k ↔ v ∈ Bt T σ N k :=
  ⟨fun k' => (Bt_agree hT hC (hC _ v v' s hs h) h.symm k').1, fun k' => (Bt_agree hT hC hs h k').1⟩

/-- The test on the event `Bt`. -/
def loc (hT : Measurable T) (hσ : ∀ k, Measurable (σ k)) {n : ℕ} (τ : Tst n) (N k : ℕ) : Tst n where
  θ := (Bt T σ N k).indicator τ.θ
  p := fun v => if v ∈ Bt T σ N k then τ.p v else fun _ => (0, false)
  G := τ.G
  mθ := τ.mθ.indicator (Bt_meas hT hσ N k)
  mp := Measurable.ite (Bt_meas hT hσ N k) τ.mp measurable_const
  mG := τ.mG
  iG := τ.iG
  lθ := fun v => (indicator_le_self _ _ v).trans (τ.lθ v)
  lG := τ.lG

section Loc
variable (mT : Measurable T) (mσ : ∀ k, Measurable (σ k)) {n : ℕ} (τ : Tst n)

theorem loc_W (N k : ℕ) (E : S05.E) : (loc mT mσ τ N k).W E = if E.lengths ∈ Bt T σ N k then τ.W E else 0 := by
  by_cases h : E.lengths ∈ Bt T σ N k
  · rw [ite_eq_left h]; simp only [Tst.W, loc, indicator_of_mem h, ite_eq_left h]
  · rw [ite_eq_right h]; simp only [Tst.W, loc, indicator_of_notMem h, zero_mul]

theorem loc_closed (hT : StableO T) (hC : ∀ k, StableC (σ k)) (hO : τ.Open T) (N k : ℕ) : (loc mT mσ τ N k).Closed (σ k) := by
  intro v v' s hs h
  have hi := Bt_iff (N := N) hT hC hs h
  by_cases hv : v ∈ Bt T σ N k
  · have hv' := hi.2 hv
    obtain ⟨t, ht⟩ := fin_ex (hv.1.trans hv.2.1).ne
    have hts : t < s := by have := hv.1; rw [← ht, hs] at this; exact ENNReal.coe_lt_coe.1 this
    obtain ⟨a, b⟩ := hO v v' t s ht.symm hts h
    exact ⟨by simp only [loc, indicator_of_mem hv, indicator_of_mem hv', a], by simp only [loc, ite_eq_left hv, ite_eq_left hv', b]⟩
  · have hv' : v' ∉ Bt T σ N k := fun h' => hv (hi.1 h')
    exact ⟨by simp only [loc, indicator_of_notMem hv, indicator_of_notMem hv'], by simp only [loc, ite_eq_right hv, ite_eq_right hv']⟩

theorem loc_mem {N k : ℕ} {v : LengthPath} (h : (loc mT mσ τ N k).θ v ≠ 0) : v ∈ Bt T σ N k ∧ τ.θ v ≠ 0 ∧ (loc mT mσ τ N k).p v = τ.p v := by
  have hv : v ∈ Bt T σ N k := by by_contra hv; exact h (indicator_of_notMem hv _)
  exact ⟨hv, fun h0 => h ((indicator_of_mem hv _).trans h0), ite_eq_left hv⟩

theorem loc_before (hO : τ.Ok T) (N k : ℕ) : (loc mT mσ τ N k).Before (σ k) := by
  intro v h i
  obtain ⟨hv, h0, hp⟩ := loc_mem mT mσ τ h
  obtain ⟨t, ht, -, -, hj⟩ := hO v h0
  rw [hp]
  exact lt_of_le_of_lt (by rw [ht]; exact ENNReal.coe_le_coe.2 (hj i).2.1) hv.1

theorem loc_ok (hO : τ.Ok T) (N k : ℕ) : (loc mT mσ τ N k).Ok (σ k) := by
  intro v h
  obtain ⟨hv, h0, hp⟩ := loc_mem mT mσ τ h
  obtain ⟨t, ht, -, hi, hj⟩ := hO v h0
  refine ⟨(σ k v).toNNReal, (ENNReal.coe_toNNReal hv.2.1.ne).symm, hv.2.2.2, by rw [hp]; exact hi, fun i => ?_⟩
  rw [hp]
  have h1 : t ≤ (σ k v).toNNReal := by
    have := hv.1.le
    rw [ht, ← ENNReal.coe_toNNReal hv.2.1.ne] at this
    exact ENNReal.coe_le_coe.1 this
  exact ⟨(hj i).1, (hj i).2.1.trans h1, (hj i).2.2⟩

/-- Two indices with the same event are equal. -/
theorem Bt_uniq {N k j : ℕ} (hk : k < N) (hj : j < N) {v : LengthPath} (h1 : v ∈ Bt T σ N k) (h2 : v ∈ Bt T σ N j) : k = j := by
  rcases h1.2.2.1 j hj h2.1 with a | ⟨a, a'⟩ <;> rcases h2.2.2.1 k hk h1.1 with b | ⟨b, b'⟩
  · exact absurd a b.asymm
  · exact absurd a (by rw [b]; exact lt_irrefl _)
  · exact absurd b (by rw [a]; exact lt_irrefl _)
  · exact le_antisymm a' b'

/-- The sum of the localised tests, against a function `X` of the time. -/
def Sm (N : ℕ) (E : S05.E) (X : ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range N, (loc mT mσ τ N k).W E * X (σ k E.lengths).toNNReal

theorem Sm_eq {N k : ℕ} (hk : k < N) {E : S05.E} (h : E.lengths ∈ Bt T σ N k) (X : ℝ≥0 → ℝ≥0∞) :
    Sm mT mσ τ N E X = τ.W E * X (σ k E.lengths).toNNReal := by
  unfold Sm
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk), loc_W, ite_eq_left h]
  intro j hj hne
  rw [loc_W, ite_eq_right, zero_mul]
  exact fun h' => hne (Bt_uniq (Finset.mem_range.1 hj) hk h' h)

theorem Sm_le {N : ℕ} {E : S05.E} {X : ℝ≥0 → ℝ≥0∞} {c : ℝ≥0∞} (hX : ∀ t, X t ≤ c) : Sm mT mσ τ N E X ≤ c := by
  by_cases h : ∃ k < N, E.lengths ∈ Bt T σ N k
  · obtain ⟨k, hk, h⟩ := h
    rw [Sm_eq mT mσ τ hk h]
    calc _ ≤ 1 * c := mul_le_mul' (τ.W_le E) (hX _)
      _ = c := one_mul c
  · unfold Sm
    rw [Finset.sum_eq_zero]
    · exact zero_le
    · intro k hk
      rw [loc_W, ite_eq_right fun h' => h ⟨k, Finset.mem_range.1 hk, h'⟩, zero_mul]

/-- **The pointwise limit.** -/
theorem Sm_tendsto (hO : τ.Ok T) {E : S05.E} {X : ℝ≥0 → ℝ≥0∞}
    (hd : ∀ t : ℝ≥0, T E.lengths = t → E.lengths.val t ∈ positiveQuadrant →
      ∀ ε : ℝ≥0, 0 < ε → ∃ k, (t : ℝ≥0∞) < σ k E.lengths ∧ σ k E.lengths < t + ε)
    (hX : ∀ t : ℝ≥0, E.lengths.val t ∈ positiveQuadrant → ∀ tn : ℕ → ℝ≥0, Tendsto tn atTop (𝓝 t) → (∀ n, t ≤ tn n) →
      Tendsto (fun n => X (tn n)) atTop (𝓝 (X t))) :
    Tendsto (fun N => Sm mT mσ τ N E X) atTop (𝓝 (τ.W E * X (T E.lengths).toNNReal)) := by
  by_cases h0 : τ.θ E.lengths = 0
  · have e : τ.W E = 0 := by simp only [Tst.W, h0, zero_mul]
    have e' : ∀ N, Sm mT mσ τ N E X = 0 := fun N => Finset.sum_eq_zero fun k _ => by rw [loc_W, e, ite_self, zero_mul]
    simp only [e', e, zero_mul]; exact tendsto_const_nhds
  obtain ⟨t, ht, hp, -, -⟩ := hO _ h0
  generalize hv : E.lengths = v at *
  -- the least time among the first `N`
  have ex : ∀ k0 N, k0 < N → (t : ℝ≥0∞) < σ k0 v → σ k0 v < ⊤ → ∃ k < N, (t : ℝ≥0∞) < σ k v ∧ σ k v ≤ σ k0 v ∧
      ∀ j < N, T v < σ j v → σ k v < σ j v ∨ (σ k v = σ j v ∧ k ≤ j) := by
    intro k0 N hk h1 h2
    obtain ⟨k, hk1, hk2⟩ := Finset.exists_min_image ((Finset.range N).filter fun j => (t : ℝ≥0∞) < σ j v) (fun j => toLex (σ j v, j))
      ⟨k0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, h1⟩⟩
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hk1
    have key : ∀ j < N, (t : ℝ≥0∞) < σ j v → σ k v < σ j v ∨ (σ k v = σ j v ∧ k ≤ j) := fun j hj hl =>
      Prod.Lex.toLex_le_toLex.1 (hk2 j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hl⟩))
    refine ⟨k, Finset.mem_range.1 a, b, ?_, fun j hj hl => key j hj (ht ▸ hl)⟩
    rcases key k0 hk h1 with h | h
    exacts [h.le, h.1.le]
  let Q : ℕ → ℕ → Prop := fun N k => k < N ∧ (t : ℝ≥0∞) < σ k v ∧ σ k v < ⊤ ∧ ∀ j < N, T v < σ j v → σ k v < σ j v ∨ (σ k v = σ j v ∧ k ≤ j)
  let tn : ℕ → ℝ≥0 := fun N => if h : ∃ k, Q N k then (σ h.choose v).toNNReal else t
  have hle : ∀ N, t ≤ tn N := fun N => by
    simp only [tn]; split_ifs with h
    · have := h.choose_spec.2.1.le
      rw [← ENNReal.coe_toNNReal h.choose_spec.2.2.1.ne] at this
      exact ENNReal.coe_le_coe.1 this
    · exact le_rfl
  have hlim : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ N in atTop, (∃ k, Q N k ∧ tn N = (σ k v).toNNReal) ∧ tn N < t + ε := by
    intro ε hε
    obtain ⟨k0, h1, h2⟩ := hd t ht hp ε hε
    have h2' : σ k0 v < ⊤ := h2.trans (by rw [← ENNReal.coe_add]; exact ENNReal.coe_lt_top)
    filter_upwards [eventually_gt_atTop k0] with N hN
    obtain ⟨k, a1, a2, a3, a4⟩ := ex k0 N hN h1 h2'
    have hq : ∃ k, Q N k := ⟨k, a1, a2, a3.trans_lt h2', a4⟩
    have e : tn N = (σ hq.choose v).toNNReal := dite_eq_left hq
    refine ⟨⟨_, hq.choose_spec, e⟩, ?_⟩
    have h3 : σ hq.choose v ≤ σ k0 v := by
      rcases hq.choose_spec.2.2.2 k0 hN (ht ▸ h1) with h | h
      exacts [h.le, h.1.le]
    have h4 := h3.trans_lt h2
    rw [← ENNReal.coe_toNNReal hq.choose_spec.2.2.1.ne, ← ENNReal.coe_add] at h4
    rw [e]; exact ENNReal.coe_lt_coe.1 h4
  have htn : Tendsto tn atTop (𝓝 t) := by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun N => ha.trans_le (hle N), fun a ha => ?_⟩
    filter_upwards [hlim (a - t) (tsub_pos_of_lt ha)] with N hN
    have := hN.2
    rwa [add_tsub_cancel_of_le ha.le] at this
  have hpos : ∀ᶠ N in atTop, v.val (tn N) ∈ positiveQuadrant := (P104.right_tendsto v htn hle).eventually (open_quad.mem_nhds hp)
  have hW : τ.W E ≠ ⊤ := ((τ.W_le E).trans_lt ENNReal.one_lt_top).ne
  have ht' : (T v).toNNReal = t := by rw [ht]; rfl
  rw [ht']
  refine (ENNReal.Tendsto.const_mul (hX t hp tn htn hle) (Or.inr hW)).congr' ?_
  filter_upwards [hpos, hlim 1 one_pos] with N h1 h2
  obtain ⟨⟨k, hk, e⟩, -⟩ := h2
  have hB : E.lengths ∈ Bt T σ N k := by
    rw [hv]; exact ⟨ht ▸ hk.2.1, hk.2.2.1, hk.2.2.2, e ▸ h1⟩
  rw [Sm_eq mT mσ τ hk.1 hB, hv, e]

end Loc

theorem sL_prob {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : IsProbabilityMeasure (sL z) := by
  have := J_prob hz
  show IsProbabilityMeasure ((J 2 z).prod (gffLaw dWin fun _ => (0 : ℝ)))
  infer_instance

/-- **Limits from the right.** -/
theorem Gap2_of : J.Gap2 := by
  intro H z Tz T mT sT σ mσ sσ hL hd n τ hO hK Φ
  have := sL_prob Tz.pos
  have mE := H.aem_ln Tz
  let X1 : MarkedD × Fld dWin → ℝ≥0 → ℝ≥0∞ := fun w t => postValue (ex w) t (ctest 2 Φ)
  let X2 : MarkedD × Fld dWin → ℝ≥0 → ℝ≥0∞ := fun w t => jInt 2 (ctest 2 Φ) ((Ln w).val t)
  have b1 : ∀ w t, X1 w t ≤ nndist Φ 0 := fun w t => post_bd Φ _ _
  have b2 : ∀ w t, X2 w t ≤ nndist Φ 0 := fun w t => jInt_bd Φ _
  have m1 : ∀ N k, AEMeasurable (fun w => (loc mT mσ τ N k).W (ex w) * X1 w (σ k (Ln w)).toNNReal) (sL z) := fun N k =>
    ((loc mT mσ τ N k).aemW Tz.meas).mul (H.aem_post Tz (mσ k).ennreal_toNNReal Φ)
  have m2 : ∀ N k, AEMeasurable (fun w => (loc mT mσ τ N k).W (ex w) * X2 w (σ k (Ln w)).toNNReal) (sL z) := fun N k =>
    ((loc mT mσ τ N k).aemW Tz.meas).mul
      (((measurable_jInt Φ).comp (P104.measurable_eval measurable_id (mσ k).ennreal_toNNReal)).comp_aemeasurable mE)
  have eq : ∀ N, ∫⁻ w, Sm mT mσ τ N (ex w) (X1 w) ∂sL z = ∫⁻ w, Sm mT mσ τ N (ex w) (X2 w) ∂sL z := fun N => by
    unfold Sm
    rw [lintegral_finsetSum' _ fun k _ => m1 N k, lintegral_finsetSum' _ fun k _ => m2 N k]
    exact Finset.sum_congr rfl fun k _ =>
      hL k n _ (loc_closed mT mσ τ sT sσ hO N k) (loc_ok mT mσ τ hK N k) (loc_before mT mσ τ hK N k) Φ
  have fin : ∫⁻ _, (nndist Φ 0 : ℝ≥0∞) ∂sL z ≠ ⊤ := by
    rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have l1 : Tendsto (fun N => ∫⁻ w, Sm mT mσ τ N (ex w) (X1 w) ∂sL z) atTop
      (𝓝 (∫⁻ w, τ.W (ex w) * X1 w (T (Ln w)).toNNReal ∂sL z)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => (nndist Φ 0 : ℝ≥0∞))
      (fun N => Finset.aemeasurable_fun_sum _ fun k _ => m1 N k) (fun N => .of_forall fun w => Sm_le mT mσ τ (b1 w)) fin ?_
    filter_upwards [hd, H.ae_smp Tz] with w hw S
    exact Sm_tendsto mT mσ τ hK hw fun t _ tn h1 h2 => post_right S.raw Φ h1 h2
  have l2 : Tendsto (fun N => ∫⁻ w, Sm mT mσ τ N (ex w) (X2 w) ∂sL z) atTop
      (𝓝 (∫⁻ w, τ.W (ex w) * X2 w (T (Ln w)).toNNReal ∂sL z)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => (nndist Φ 0 : ℝ≥0∞))
      (fun N => Finset.aemeasurable_fun_sum _ fun k _ => m2 N k) (fun N => .of_forall fun w => Sm_le mT mσ τ (b2 w)) fin ?_
    filter_upwards [hd] with w hw
    refine Sm_tendsto mT mσ τ hK hw fun t ht tn h1 h2 => ?_
    have h3 := P104.right_tendsto (Ln w) h1 h2
    exact (jInt_cont Φ _ ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h3, h3.eventually (open_quad.mem_nhds ht)⟩)
  exact tendsto_nhds_unique (l1.congr eq) l2

end CriticalFK.P766.J.P853
