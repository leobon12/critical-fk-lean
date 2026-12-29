import CriticalFK.P288Ito

/-! P288, 9: a gap does not fall too fast before it closes: the uniform bound. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace CriticalFK.P288.Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B p q : ℝ≥0 → Ω → ℝ} {σ d e : ℝ}

theorem le_of_ev {G : Set Ω} {E : ℕ → Set Ω} {c : ℝ≥0∞} (h : ∀ ω ∈ G, ∀ᶠ n in atTop, ω ∈ E n) (hE : ∀ n, P (E n) ≤ c) : P G ≤ c := by
  have h1 : G ⊆ ⋃ N : ℕ, ⋂ n ≥ N, E n := fun ω hω => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h ω hω)
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 hN⟩
  refine (measure_mono h1).trans ?_
  have hm : Monotone fun N : ℕ => ⋂ n ≥ N, E n := fun a b hab => biInter_subset_biInter_left fun n hn => le_trans hab hn
  rw [hm.measure_iUnion]
  exact iSup_le fun N => (measure_mono (iInter₂_subset N le_rfl)).trans (hE N)

theorem hit_mem {β : Type*} [TopologicalSpace β] {U : ℝ≥0 → Ω → β} {ω : Ω} (hU : Continuous (U · ω)) {C : Set β} (hC : IsClosed C) {T : ℝ≥0}
    (h : ∃ j ∈ Icc 0 T, U j ω ∈ C) : U (hittingBtwn U C 0 T ω) ω ∈ C := by
  have h1 : hittingBtwn U C 0 T ω = sInf (Icc 0 T ∩ {i | U i ω ∈ C}) := by rw [hittingBtwn, ite_eq_left h]
  have h2 : IsClosed (Icc 0 T ∩ {i | U i ω ∈ C}) := isClosed_Icc.inter (hC.preimage hU)
  have h3 : (Icc 0 T ∩ {i | U i ω ∈ C}).Nonempty := h.imp fun j hj => hj
  rw [h1]
  exact (h2.csInf_mem h3 (OrderBot.bddBelow _)).2

/-- The primitive from `0`. -/
def Pz (f : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (ω : Ω) : ℝ := ∫ u in (0 : ℝ)..r, f u.toNNReal ω

/-- The part after `s`. -/
def Af (f : ℝ≥0 → Ω → ℝ) (s r : ℝ≥0) (ω : Ω) : ℝ := Pz f r ω - Pz f (min r s) ω

section
variable {f : ℝ≥0 → Ω → ℝ} {ω : Ω} (hf : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u : ℝ => f u.toNNReal ω) volume 0 t)
include hf

theorem Af_eq {s r : ℝ≥0} (h : s ≤ r) : Af f s r ω = Pr f s r ω := by
  rw [Af, min_eq_right h]
  exact intervalIntegral.integral_interval_sub_left (hf r r.2) (hf s s.2)

theorem Pz_cont : Continuous fun r => Pz f r ω := by
  have h1 : ContinuousOn (fun r : ℝ => ∫ u in (0 : ℝ)..r, f u.toNNReal ω) (Ici 0) := by
    intro r hr
    have h2 : ContinuousOn (fun r : ℝ => ∫ u in (0 : ℝ)..r, f u.toNNReal ω) (uIcc 0 (r + 1)) :=
      intervalIntegral.continuousOn_primitive_interval ((intervalIntegrable_iff' ..).1 (hf (r + 1) (by have : (0 : ℝ) ≤ r := hr; linarith)))
    have hr0 : (0 : ℝ) ≤ r := hr
    rw [uIcc_of_le (by linarith)] at h2
    refine (h2 r ⟨hr0, by linarith⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : r < r + 1))] with x h3 h4
    exact ⟨h3, le_of_lt h4⟩
  exact h1.comp_continuous NNReal.continuous_coe fun r => r.2

theorem Af_cont (s : ℝ≥0) : Continuous fun r => Af f s r ω := (Pz_cont hf).sub ((Pz_cont hf).comp (continuous_id.min continuous_const))

end

theorem Af_meas {f : ℝ≥0 → Ω → ℝ} (hf : ∀ r, Measurable[𝓕 r] (Pz f r)) (s r : ℝ≥0) : Measurable[𝓕 r] (Af f s r) :=
  (hf r).sub ((hf (min r s)).mono (𝓕.mono (min_le_left _ _)) le_rfl)

theorem Pz_meas {f : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (f · ω)) (hm : ∀ t, Measurable[𝓕 t] (f t)) (r : ℝ≥0) : Measurable[𝓕 r] (Pz f r) := by
  have h1 := Pr_meas hc hm (s := 0) (r := r) zero_le
  have e : Pr f 0 r = Pz f r := by funext ω; simp [Pr, Pz]
  rwa [e] at h1

variable {η δ : ℝ}

theorem Bes.iee (H : Bes P 𝓕 B p q σ d e) (hδ : 0 < δ) (ω : Ω) (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable (fun u : ℝ => ee q e δ u.toNNReal ω) volume 0 t :=
  (H.iq ω t ht).sub (((continuous_const.div ((H.qc ω).max continuous_const) fun _ => (max_pos hδ _).ne').comp continuous_real_toNNReal).intervalIntegrable _ _)

theorem Bes.mee (H : Bes P 𝓕 B p q σ d e) (hδ : 0 < δ) (r : ℝ≥0) : Measurable[𝓕 r] (Pz (ee q e δ) r) := by
  have h1 := Pz_meas (𝓕 := 𝓕) (f := fun r ω => e / max (q r ω) δ) (fun ω => continuous_const.div ((H.qc ω).max continuous_const) fun _ => (max_pos hδ _).ne')
    (fun t => measurable_const.div ((H.qm t).max measurable_const)) r
  have e1 : Pz (ee q e δ) r = fun ω => (∫ u in (0 : ℝ)..r, e / q u.toNNReal ω) - Pz (fun r ω => e / max (q r ω) δ) r ω := by
    funext ω
    exact intervalIntegral.integral_sub (H.iq ω r r.2)
      (((continuous_const.div ((H.qc ω).max continuous_const) fun _ => (max_pos hδ _).ne').comp continuous_real_toNNReal).intervalIntegrable _ _)
  rw [e1]
  exact (H.mq r).sub h1

theorem Bes.ee_nonneg (H : Bes P 𝓕 B p q σ d e) (ω : Ω) : ∀ᵐ u : ℝ, 0 < u → 0 ≤ ee q e δ u.toNNReal ω := by
  filter_upwards [H.q1 ω] with u hu h0
  exact sub_nonneg.2 (div_le_div_of_nonneg_left H.e0 (hu h0) (le_max_left _ _))

theorem Bes.Af_mono (H : Bes P 𝓕 B p q σ d e) (hδ : 0 < δ) (ω : Ω) {s r T : ℝ≥0} (h1 : s ≤ r) (h2 : r ≤ T) :
    0 ≤ Af (ee q e δ) s r ω ∧ Af (ee q e δ) s r ω ≤ Af (ee q e δ) s T ω := by
  have key : ∀ {a b : ℝ≥0}, a ≤ b → 0 ≤ ∫ u in (a : ℝ)..b, ee q e δ u.toNNReal ω := fun {a b} hab => by
    refine intervalIntegral.integral_nonneg_of_ae_restrict (NNReal.coe_le_coe.2 hab) ?_
    have h3 : ∀ᵐ u ∂volume.restrict (Icc (a : ℝ) b), u ≠ 0 := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_of_ae (H.ee_nonneg (δ := δ) ω), ae_restrict_mem measurableSet_Icc, h3] with u hu hu' hu0
    exact hu (lt_of_le_of_ne (a.2.trans hu'.1) hu0.symm)
  have hi := H.iee hδ ω
  refine ⟨?_, ?_⟩
  · rw [Af_eq hi h1]; exact key h1
  · rw [Af, Af, min_eq_right h1, min_eq_right (h1.trans h2)]
    have : Pz (ee q e δ) T ω - Pz (ee q e δ) r ω = ∫ u in (r : ℝ)..T, ee q e δ u.toNNReal ω :=
      intervalIntegral.integral_interval_sub_left (hi T T.2) (hi r r.2)
    linarith [key h2]

/-- Before the gap is below `η`, the process without the excess is the gap minus the excess. -/
theorem Bes.yy_eq (H : Bes P 𝓕 B p q σ d e) (hη : 0 < η) (hδ : 0 < δ) (ω : Ω) {s r : ℝ≥0} (hsr : s ≤ r) (hp : ∀ u, s ≤ u → u < r → η ≤ p u ω) :
    yy B p q σ d e η δ s r ω + σ * B r ω = p r ω - Af (ee q e δ) s r ω := by
  have hc1 : Continuous fun u : ℝ => d / max (p u.toNNReal ω) η := (continuous_const.div ((H.pc ω).max continuous_const) fun _ => (max_pos hη _).ne').comp continuous_real_toNNReal
  have hc2 : Continuous fun u : ℝ => e / max (q u.toNNReal ω) δ := (continuous_const.div ((H.qc ω).max continuous_const) fun _ => (max_pos hδ _).ne').comp continuous_real_toNNReal
  have i1 := (H.ip ω s s.2).symm.trans (H.ip ω r r.2)
  have i2 := (H.iq ω s s.2).symm.trans (H.iq ω r r.2)
  have e1 := intervalIntegral.integral_interval_sub_left (H.ip ω r r.2) (H.ip ω s s.2)
  have e2 := intervalIntegral.integral_interval_sub_left (H.iq ω r r.2) (H.iq ω s s.2)
  have e3 : Pr (bb p q d e η δ) s r ω = (∫ u in (s : ℝ)..r, d / max (p u.toNNReal ω) η) + ∫ u in (s : ℝ)..r, e / max (q u.toNNReal ω) δ :=
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
  have e4 : Pr (ee q e δ) s r ω = (∫ u in (s : ℝ)..r, e / q u.toNNReal ω) - ∫ u in (s : ℝ)..r, e / max (q u.toNNReal ω) δ :=
    intervalIntegral.integral_sub i2 (hc2.intervalIntegrable _ _)
  have e5 : (∫ u in (s : ℝ)..r, d / max (p u.toNNReal ω) η) = ∫ u in (s : ℝ)..r, d / p u.toNNReal ω := by
    refine intervalIntegral.integral_congr_ae ?_
    have h3 : ∀ᵐ u : ℝ, u ≠ r := by rw [ae_iff]; simp
    filter_upwards [h3] with u hu hu'
    rw [uIoc_of_le (NNReal.coe_le_coe.2 hsr)] at hu'
    have h4 : (0 : ℝ) ≤ u := s.2.trans hu'.1.le
    rw [max_eq_left (hp u.toNNReal (NNReal.le_toNNReal_of_coe_le hu'.1.le) ((Real.toNNReal_lt_iff_lt_coe h4).2 (lt_of_le_of_ne hu'.2 hu)))]
  rw [Af_eq (H.iee hδ ω) hsr, e4, yy, e3, e5]
  have h1 := H.eq ω r
  have h2 := H.eq ω s
  linarith

/-- The state of the stopping. -/
def st (p q : ℝ≥0 → Ω → ℝ) (e η δ : ℝ) (s r : ℝ≥0) (ω : Ω) : ℝ≥0 × ℝ × ℝ × ℝ × ℝ :=
  (r, p r ω, Af (ee q e δ) s r ω, Af (cc p η) s r ω, p (min r s) ω)

/-- The set where the process is stopped. -/
def Cs (η K : ℝ) (s : ℝ≥0) : Set (ℝ≥0 × ℝ × ℝ × ℝ × ℝ) :=
  {x | s ≤ x.1} ∩ ({x | x.2.1 ≤ η} ∪ ({x | x.2.1 ≤ 21 * x.2.2.1} ∪ {x | K * x.2.1 * Real.exp (3 / 2 * x.2.2.2.1) ≤ x.2.2.2.2}))

theorem isClosed_Cs (η K : ℝ) (s : ℝ≥0) : IsClosed (Cs η K s) :=
  (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).union
    ((isClosed_le (by fun_prop) (by fun_prop)).union (isClosed_le (by fun_prop) (by fun_prop))))

/-- The bound with all cuts. -/
theorem Bes.rise_cut (H : Bes P 𝓕 B p q σ d e) (hη : 0 < η) (hδ : 0 < δ) {K : ℝ} (hK : 0 < K) {m : ℝ} (hm : 0 < m) {s T : ℝ≥0} (hsT : s ≤ T) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) :
    P (A ∩ {ω | p s ω ≤ m ∧ Af (ee q e δ) s T ω < η / 21 ∧ ∃ r, s ≤ r ∧ r ≤ T ∧ (∀ u, s ≤ u → u ≤ r → η < p u ω) ∧
      K * p r ω * Real.exp (3 / 2 * Pr (fun u ω => 1 / p u ω ^ 2) s r ω) ≤ p s ω}) ≤ ENNReal.ofReal (K ^ (-(1 / 8) : ℝ)) * P A := by
  have hP := H.hB.isProbabilityMeasure'
  obtain ⟨h, h1, h2, h3, C, d1, d2, d3, -, b0, b1, b2, b3, hpos, hh⟩ := Cut.exists_cut (half_pos hη)
  have hci : ∀ ω (t : ℝ), 0 ≤ t → IntervalIntegrable (fun u : ℝ => cc p η u.toNNReal ω) volume 0 t := fun ω t _ =>
    ((H.cc' hη ω).comp continuous_real_toNNReal).intervalIntegrable _ _
  let U := st p q e η δ s
  have hUc : ∀ ω, Continuous (U · ω) := fun ω =>
    continuous_id.prodMk ((H.pc ω).prodMk ((Af_cont (H.iee hδ ω) s).prodMk ((Af_cont (hci ω) s).prodMk ((H.pc ω).comp (continuous_id.min continuous_const)))))
  have hUm : Adapted 𝓕 U := fun r => measurable_const.prodMk ((H.pm r).prodMk ((Af_meas (H.mee hδ) s r).prodMk
    ((Af_meas (Pz_meas (H.cc' hη) H.cm) s r).prodMk ((H.pm (min r s)).mono (𝓕.mono (min_le_left _ _)) le_rfl))))
  let S : Ω → ℝ≥0 := hittingBtwn U (Cs η K s) 0 T
  have hS : ∀ r : ℝ≥0, MeasurableSet[𝓕 r] {ω | S ω ≤ r} := fun r => by
    have := QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed hUm hUc (isClosed_Cs η K s) T r
    simpa only [WithTop.coe_le_coe] using this
  have hST : ∀ ω, S ω ≤ T := fun ω => hittingBtwn_le ω
  have hsS : ∀ ω, s ≤ S ω := fun ω => by
    by_cases hex : ∃ j ∈ Icc 0 T, U j ω ∈ Cs η K s
    · exact (hit_mem (hUc ω) (isClosed_Cs η K s) hex).1
    · have : S ω = T := by simp only [S, hittingBtwn, ite_eq_right hex]
      rw [this]; exact hsT
  have hbef : ∀ ω r, s ≤ r → r < S ω → η < p r ω ∧ 21 * Af (ee q e δ) s r ω < p r ω := fun ω r hr hrS => by
    have h4 := notMem_of_lt_hittingBtwn (u := U) (s := Cs η K s) hrS zero_le
    constructor
    · by_contra hn
      exact h4 ⟨hr, .inl (not_lt.1 hn)⟩
    · by_contra hn
      exact h4 ⟨hr, .inr (.inl (not_lt.1 hn))⟩
  have hin : ∀ ω, ∀ r : ℝ≥0, s ≤ r → r < S ω → η ≤ p r ω ∧ yy B p q σ d e η δ s r ω + σ * B r ω ∈ Icc (20 / 21 * p r ω) (p r ω) := fun ω r hr hrS => by
    obtain ⟨h4, h5⟩ := hbef ω r hr hrS
    rw [H.yy_eq hη hδ ω hr fun u hu hur => (hbef ω u hu (hur.trans hrS)).1.le]
    have h6 := (H.Af_mono hδ ω hr le_rfl).1
    exact ⟨h4.le, by linarith, by linarith⟩
  -- the weight
  let ξ : Ω → ℝ := (A ∩ {ω | η < p s ω ∧ p s ω ≤ m}).indicator fun ω => (p s ω / m) ^ (1 / 8 : ℝ)
  have hAm : MeasurableSet[𝓕 s] (A ∩ {ω | η < p s ω ∧ p s ω ≤ m}) :=
    hA.inter ((measurableSet_lt measurable_const (H.pm s)).inter (measurableSet_le (H.pm s) measurable_const))
  have hξ : Measurable[𝓕 s] ξ := (((H.pm s).div_const m).pow_const _).indicator hAm
  have hξ0 : ∀ ω, 0 ≤ ξ ω := fun ω => indicator_nonneg (fun ω _ => Real.rpow_nonneg (div_nonneg (H.p0 s ω) hm.le) _) ω
  have hξ1 : ∀ ω, ξ ω ≤ 1 := fun ω => indicator_le' (fun ω hω => Real.rpow_le_one (div_nonneg (H.p0 s ω) hm.le) ((div_le_one hm).2 hω.2.2) (by norm_num))
    (fun _ _ => zero_le_one) ω
  obtain ⟨hint, hle⟩ := H.super hη hδ d1 d2 d3 b0 b1 b2 b3 hh hsT hS hsS hST hin hξ hξ0 hξ1
  have hA' : MeasurableSet A := 𝓕.le s _ hA
  -- the right side
  have hR : ∫ ω, ξ ω * h (p s ω) ∂P ≤ m ^ (-(1 / 8) : ℝ) * P.real A := by
    have h4 : ∀ ω, ξ ω * h (p s ω) ≤ A.indicator (fun _ => m ^ (-(1 / 8) : ℝ)) ω := by
      intro ω
      by_cases hω : ω ∈ A ∩ {ω | η < p s ω ∧ p s ω ≤ m}
      · have hp0 : 0 < p s ω := hη.trans hω.2.1
        rw [indicator_of_mem hω.1]
        simp only [ξ, indicator_of_mem hω]
        rw [(hh _ (by linarith [hω.2.1])).1, Real.div_rpow hp0.le hm.le, Real.rpow_neg hp0.le, Real.rpow_neg hm.le]
        have h5 := (Real.rpow_pos_of_pos hp0 (1 / 8)).ne'
        have h6 := (Real.rpow_pos_of_pos hm (1 / 8)).ne'
        refine le_of_eq ?_
        field_simp
      · simp only [ξ, indicator_of_notMem hω, zero_mul]
        exact indicator_nonneg (fun _ _ => Real.rpow_nonneg hm.le _) ω
    calc ∫ ω, ξ ω * h (p s ω) ∂P ≤ ∫ ω, A.indicator (fun _ => m ^ (-(1 / 8) : ℝ)) ω ∂P :=
          integral_mono_of_nonneg (.of_forall fun ω => mul_nonneg (hξ0 ω) (hpos _)) ((integrable_const _).indicator hA') (.of_forall h4)
      _ = _ := by rw [integral_indicator hA', setIntegral_const, smul_eq_mul, mul_comm]
  -- the left side
  set E := A ∩ {ω | p s ω ≤ m ∧ Af (ee q e δ) s T ω < η / 21 ∧ ∃ r, s ≤ r ∧ r ≤ T ∧ (∀ u, s ≤ u → u ≤ r → η < p u ω) ∧
      K * p r ω * Real.exp (3 / 2 * Pr (fun u ω => 1 / p u ω ^ 2) s r ω) ≤ p s ω} with hE
  let Y : Ω → ℝ := fun ω => ξ ω * (h (yy B p q σ d e η δ s (S ω) ω + σ * B (S ω) ω) * Real.exp (-(3 / 16) * Pr (cc p η) s (S ω) ω))
  have hsub : E ⊆ {ω | (K / m) ^ (1 / 8 : ℝ) ≤ Y ω} := by
    rintro ω ⟨hωA, hωm, hωe, r, hsr, hrT, hgt, hbad⟩
    have hPr : ∀ u, s ≤ u → u ≤ r → Pr (cc p η) s u ω = Pr (fun u ω => 1 / p u ω ^ 2) s u ω := fun u hu hur => by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le (NNReal.coe_le_coe.2 hu)] at hv
      have h4 : (0 : ℝ) ≤ v := s.2.trans hv.1
      simp only [cc]
      rw [max_eq_left (hgt v.toNNReal (NNReal.le_toNNReal_of_coe_le hv.1) ((Real.toNNReal_le_iff_le_coe.2 hv.2).trans hur)).le]
    have hrC : U r ω ∈ Cs η K s := by
      refine ⟨hsr, .inr (.inr ?_)⟩
      show K * p r ω * Real.exp (3 / 2 * Af (cc p η) s r ω) ≤ p (min r s) ω
      rw [Af_eq (hci ω) hsr, hPr r hsr le_rfl, min_eq_right hsr]
      exact hbad
    have hSr : S ω ≤ r := hittingBtwn_le_of_mem zero_le hrT hrC
    have hSC := hit_mem (hUc ω) (isClosed_Cs η K s) ⟨r, ⟨zero_le, hrT⟩, hrC⟩
    have hpS : η < p (S ω) ω := hgt _ (hsS ω) hSr
    have hex := H.Af_mono hδ ω (hsS ω) (hST ω)
    have h3 : K * p (S ω) ω * Real.exp (3 / 2 * Pr (cc p η) s (S ω) ω) ≤ p s ω := by
      rcases hSC.2 with h4 | h4 | h4
      · exact absurd h4 (not_le.2 hpS)
      · have h5 : p (S ω) ω ≤ 21 * Af (ee q e δ) s (S ω) ω := h4
        linarith [hex.2]
      · have h5 : K * p (S ω) ω * Real.exp (3 / 2 * Af (cc p η) s (S ω) ω) ≤ p (min (S ω) s) ω := h4
        rwa [Af_eq (hci ω) (hsS ω), min_eq_right (hsS ω)] at h5
    have hy := H.yy_eq hη hδ ω (hsS ω) fun u hu hur => (hbef ω u hu hur).1.le
    have hps : 0 < p s ω := hη.trans (hgt s le_rfl hsr)
    have hωi : ω ∈ A ∩ {ω | η < p s ω ∧ p s ω ≤ m} := ⟨hωA, hgt s le_rfl hsr, hωm⟩
    show _ ≤ ξ ω * _
    simp only [ξ, indicator_of_mem hωi]
    rw [hy]
    set x := p (S ω) ω
    set α := Pr (cc p η) s (S ω) ω
    have hx0 : 0 < x := hη.trans hpS
    have hy1 : η / 2 ≤ x - Af (ee q e δ) s (S ω) ω := by linarith [hex.2]
    rw [(hh _ hy1).1]
    have h6 : x ^ (-(1 / 8) : ℝ) ≤ (x - Af (ee q e δ) s (S ω) ω) ^ (-(1 / 8) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hex.1]) (by norm_num)
    have h7 : (p s ω / K) ^ (-(1 / 8) : ℝ) ≤ x ^ (-(1 / 8) : ℝ) * Real.exp (-(3 / 16) * α) := by
      have h8 : Real.exp (-(3 / 16) * α) = (Real.exp (3 / 2 * α)) ^ (-(1 / 8) : ℝ) := by rw [← Real.exp_mul]; congr 1; ring
      rw [h8, ← Real.mul_rpow hx0.le (Real.exp_pos _).le]
      refine Real.rpow_le_rpow_of_nonpos (mul_pos hx0 (Real.exp_pos _)) ?_ (by norm_num)
      rw [le_div_iff₀ hK]; linarith
    calc (K / m) ^ (1 / 8 : ℝ) = (p s ω / m) ^ (1 / 8 : ℝ) * (p s ω / K) ^ (-(1 / 8) : ℝ) := by
          rw [Real.rpow_neg (div_pos hps hK).le, ← Real.inv_rpow (div_pos hps hK).le, ← Real.mul_rpow (div_pos hps hm).le (inv_nonneg.2 (div_pos hps hK).le)]
          congr 1; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le)) (Real.rpow_nonneg (div_pos hps hm).le _)
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => mul_nonneg (hξ0 ω) (mul_nonneg (hpos _) (Real.exp_pos _).le)
  have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall hY0) hint ((K / m) ^ (1 / 8 : ℝ))
  have h9 : (K / m) ^ (1 / 8 : ℝ) * P.real E ≤ m ^ (-(1 / 8) : ℝ) * P.real A :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.rpow_nonneg (div_pos hK hm).le _)).trans (hmk.trans (hle.trans hR))
  have h10 : P.real E ≤ K ^ (-(1 / 8) : ℝ) * P.real A := by
    have k1 := Real.rpow_pos_of_pos hK (1 / 8 : ℝ)
    have k2 := Real.rpow_pos_of_pos hm (1 / 8 : ℝ)
    rw [Real.div_rpow hK.le hm.le, Real.rpow_neg hm.le, div_mul_eq_mul_div, inv_mul_eq_div, div_le_div_iff_of_pos_right k2] at h9
    rw [Real.rpow_neg hK.le, inv_mul_eq_div, le_div_iff₀ k1]; linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top P E), ← ENNReal.ofReal_toReal (measure_ne_top P A), ← ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _)]
  exact ENNReal.ofReal_le_ofReal h10

theorem Bes.excess_lim (H : Bes P 𝓕 B p q σ d e) (ω : Ω) {s T : ℝ≥0} (hsT : s ≤ T) :
    Tendsto (fun k : ℕ => Af (ee q e (1 / ((k : ℝ) + 1))) s T ω) atTop (𝓝 0) := by
  have hk : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have h0 : Tendsto (fun k : ℕ => ∫ u in (s : ℝ)..T, ee q e (1 / ((k : ℝ) + 1)) u.toNNReal ω) atTop (𝓝 (∫ _ in (s : ℝ)..T, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => e / q u.toNNReal ω) (.of_forall fun k => ?_) (.of_forall fun k => ?_) ?_ ?_
    · exact ((H.iee (hk k) ω s s.2).symm.trans (H.iee (hk k) ω T T.2)).def'.aestronglyMeasurable
    · filter_upwards [H.q1 ω] with u hu hu'
      rw [uIoc_of_le (NNReal.coe_le_coe.2 hsT)] at hu'
      have hq := hu (s.2.trans_lt hu'.1)
      have h1 := div_le_div_of_nonneg_left H.e0 hq (le_max_left (q u.toNNReal ω) (1 / ((k : ℝ) + 1)))
      have h2 : 0 ≤ e / max (q u.toNNReal ω) (1 / ((k : ℝ) + 1)) := div_nonneg H.e0 (max_pos (hk k) _).le
      rw [ee, Real.norm_of_nonneg (sub_nonneg.2 h1)]; linarith
    · exact (H.iq ω s s.2).symm.trans (H.iq ω T T.2)
    · filter_upwards [H.q1 ω] with u hu hu'
      rw [uIoc_of_le (NNReal.coe_le_coe.2 hsT)] at hu'
      have hq := hu (s.2.trans_lt hu'.1)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hq)] with k hk'
      rw [ee, max_eq_left (le_of_lt hk'), sub_self]
  simp only [intervalIntegral.integral_zero] at h0
  exact h0.congr fun k => (Af_eq (H.iee (hk k) ω) hsT).symm

/-- **A gap falls fast only with small probability**, uniformly in the law. -/
theorem Bes.rise (H : Bes P 𝓕 B p q σ d e) {K : ℝ} (hK : 0 < K) {s : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    P (A ∩ {ω | ∃ r, s ≤ r ∧ (∀ u, s ≤ u → u ≤ r → 0 < p u ω) ∧
      K * p r ω * Real.exp (3 / 2 * Pr (fun u ω => 1 / p u ω ^ 2) s r ω) ≤ p s ω}) ≤ ENNReal.ofReal (K ^ (-(1 / 8) : ℝ)) * P A := by
  let F : ℕ → Set Ω := fun n => A ∩ {ω | p s ω ≤ (n : ℝ) + 1 ∧ ∃ r, s ≤ r ∧ r ≤ s + n ∧ (∀ u, s ≤ u → u ≤ r → 1 / ((n : ℝ) + 1) < p u ω) ∧
      K * p r ω * Real.exp (3 / 2 * Pr (fun u ω => 1 / p u ω ^ 2) s r ω) ≤ p s ω}
  have hn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hF : ∀ n, P (F n) ≤ ENNReal.ofReal (K ^ (-(1 / 8) : ℝ)) * P A := by
    intro n
    refine le_of_ev (E := fun k : ℕ => A ∩ {ω | p s ω ≤ (n : ℝ) + 1 ∧ Af (ee q e (1 / ((k : ℝ) + 1))) s (s + n) ω < 1 / ((n : ℝ) + 1) / 21 ∧
      ∃ r, s ≤ r ∧ r ≤ s + n ∧ (∀ u, s ≤ u → u ≤ r → 1 / ((n : ℝ) + 1) < p u ω) ∧
      K * p r ω * Real.exp (3 / 2 * Pr (fun u ω => 1 / p u ω ^ 2) s r ω) ≤ p s ω}) ?_
      fun k => H.rise_cut (hn n) (hn k) hK (by positivity) le_self_add hA
    rintro ω ⟨h1, h2, h3⟩
    filter_upwards [(H.excess_lim ω (s := s) (T := s + n) le_self_add).eventually (gt_mem_nhds (div_pos (hn n) (by norm_num : (0 : ℝ) < 21)))] with k hk
    exact ⟨h1, h2, hk, h3⟩
  refine le_of_ev (E := F) ?_ hF
  rintro ω ⟨h1, r, hsr, hp, hb⟩
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hsr) (H.pc ω).continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge (max (p s ω) (r : ℝ))
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (hp u₀ hu₀.1 hu₀.2)), eventually_ge_atTop N] with n h2 h3
  have h4 : (N : ℝ) ≤ n := by exact_mod_cast h3
  have h5 := le_max_left (p s ω) (r : ℝ)
  have h6 := le_max_right (p s ω) (r : ℝ)
  refine ⟨h1, by linarith, r, hsr, ?_, fun u hu hur => h2.trans_le (hmin ⟨hu, hur⟩), hb⟩
  have h7 : r ≤ (n : ℝ≥0) := by rw [← NNReal.coe_le_coe]; push_cast; linarith
  exact h7.trans le_add_self

end CriticalFK.P288.Ito
