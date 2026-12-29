import CriticalFK.P98Power

/-! P98: from local convergence in probability of measures to bounds for the limit on open sets,
and to convergence of integrals of bounded functions when the mass stays in compact sets. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P98

variable {Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A compact part of an open set has a cutoff inside. -/
theorem exists_cutoff {K D : Set E} (hK : IsCompact K) (hD : IsOpen D) (h : K ⊆ D) :
    ∃ χ : E → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧ (∀ x ∈ K, χ x = 1) ∧
      ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨L, hL, hKL, hLD⟩ := exists_compact_between hK hD h
  obtain ⟨f, h1, h0, hc, hf⟩ := exists_continuous_one_zero_of_isCompact hK isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKL)
  refine ⟨f, f.continuous, hc, ?_, fun x hx => h1 hx, fun x => hf x⟩
  refine (closure_minimal (fun x hx => ?_) hL.isClosed).trans hLD
  by_contra hn
  exact hx (h0 fun hi => hn (interior_subset hi))

omit [MeasurableSpace E] [BorelSpace E] in
theorem exists_exhaustion {G : Set E} (hG : IsOpen G) : ∃ K : ℕ → Set E, (∀ n, IsCompact (K n)) ∧
    Monotone K ∧ ⋃ n, K n = G := by
  obtain ⟨F, hF, hFG, hU, hm⟩ := hG.exists_iUnion_isClosed
  rcases isEmpty_or_nonempty E with hE | ⟨⟨o⟩⟩
  · exact ⟨fun _ => ∅, fun _ => isCompact_empty, fun _ _ _ => subset_rfl, by ext x; exact hE.elim x⟩
  refine ⟨fun n => F n ∩ Metric.closedBall o n, fun n => (isCompact_closedBall o n).inter_left (hF n),
    fun a b hab => inter_subset_inter (hm hab) (Metric.closedBall_subset_closedBall (by exact_mod_cast hab)), ?_⟩
  refine subset_antisymm (iUnion_subset fun n => inter_subset_left.trans (hFG n)) fun x hx => ?_
  rw [← hU] at hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  obtain ⟨m, hm'⟩ := exists_nat_ge (dist x o)
  exact mem_iUnion.2 ⟨max n m, hm (le_max_left _ _) hn,
    Metric.closedBall_subset_closedBall (by exact_mod_cast le_max_right n m) hm'⟩

variable {T : Type} {l : Filter T} [l.IsCountablyGenerated] [l.NeBot]

/-- Along a sequence, the limit of an open set is at most the lower limit, almost surely. -/
theorem exists_seq_open {D G : Set E} (hG : IsOpen G) (hGD : G ⊆ D) {M : T → Ω → Measure E} {M₂ : Ω → Measure E}
    (h : S04.LocalMeasureProbability P D l M M₂)
    (hf₂ : ∀ᵐ ω ∂P, ∀ K, IsCompact K → K ⊆ D → M₂ ω K < ⊤) :
    ∃ s : ℕ → T, Tendsto s atTop l ∧ ∀ᵐ ω ∂P, M₂ ω G ≤ liminf (fun j => M (s j) ω G) atTop := by
  obtain ⟨K, hK, hm, hU⟩ := exists_exhaustion hG
  have hKG : ∀ n, K n ⊆ G := fun n => hU ▸ subset_iUnion K n
  choose χ hχc hχs hχG hχ1 hχ using fun n => exists_cutoff (hK n) hG (hKG n)
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  have hT : ∀ n, TendstoInMeasure P (fun j ω => ∫ x, χ n x ∂M (u j) ω) atTop fun ω => ∫ x, χ n x ∂M₂ ω :=
    fun n ε hε => (inProb_iff.1 (h (χ n) (hχc n) (hχs n) ((hχG n).trans hGD)) ε hε).comp hu
  obtain ⟨ns, hns, hae⟩ := LQGMetric.DFGPS.T12.exists_subseq_ae_tendsto_all (μ := P) (ι := ℕ) hT
  refine ⟨u ∘ ns, hu.comp hns.tendsto_atTop, ?_⟩
  filter_upwards [hae, hf₂] with ω h1 h2
  rw [← hU, hm.measure_iUnion, hU]
  refine iSup_le fun n => ?_
  have hi : Integrable (χ n) (M₂ ω) := by
    have hs : IntegrableOn (χ n) (tsupport (χ n)) (M₂ ω) := by
      refine IntegrableOn.of_bound (h2 _ (hχs n) ((hχG n).trans hGD)) (hχc n).aestronglyMeasurable 1
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ n x).1]; exact (hχ n x).2
    exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).1 hs
  have hG1 : ∀ x, ENNReal.ofReal (χ n x) ≤ G.indicator 1 x := fun x => by
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_one.2 (hχ n x).2
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hχG n h), ENNReal.ofReal_zero]; exact bot_le
  have hup : ∀ m : Measure E, ENNReal.ofReal (∫ x, χ n x ∂m) ≤ m G := fun m =>
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (χ n x) ∂m := MoT.S03A5.ofReal_integral_le _
      _ ≤ ∫⁻ x, G.indicator 1 x ∂m := lintegral_mono hG1
      _ = m G := lintegral_indicator_one hG.measurableSet
  calc M₂ ω (K n) = ∫⁻ x, (K n).indicator 1 x ∂M₂ ω := (lintegral_indicator_one (hK n).measurableSet).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (χ n x) ∂M₂ ω := lintegral_mono fun x => by
        by_cases hx : x ∈ K n
        · rw [indicator_of_mem hx, hχ1 n x hx, ENNReal.ofReal_one]; exact le_rfl
        · rw [indicator_of_notMem hx]; exact bot_le
    _ = ENNReal.ofReal (∫ x, χ n x ∂M₂ ω) :=
        (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (hχ n x).1)).symm
    _ = liminf (fun j => ENNReal.ofReal (∫ x, χ n x ∂M (u (ns j)) ω)) atTop :=
        ((ENNReal.continuous_ofReal.tendsto _).comp (h1 n)).liminf_eq.symm
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun j => hup _)

/-- A uniform moment passes to the limit. -/
theorem moment_limit {D G : Set E} (hG : IsOpen G) (hGD : G ⊆ D) {M : T → Ω → Measure E} {M₂ : Ω → Measure E}
    (h : S04.LocalMeasureProbability P D l M M₂) (hf₂ : ∀ᵐ ω ∂P, ∀ K, IsCompact K → K ⊆ D → M₂ ω K < ⊤)
    (hm : ∀ᶠ t in l, AEMeasurable (fun ω => M t ω G) P) {q : ℝ} (hq : 0 < q) {C : ℝ≥0∞}
    (hC : ∀ᶠ t in l, ∫⁻ ω, M t ω G ^ q ∂P ≤ C) : ∫⁻ ω, M₂ ω G ^ q ∂P ≤ C := by
  obtain ⟨s, hs, hl⟩ := exists_seq_open hG hGD h hf₂
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.eventually (hm.and hC))
  calc _ ≤ ∫⁻ ω, liminf (fun j => M (s (j + N)) ω G ^ q) atTop ∂P := by
        refine lintegral_mono_ae (hl.mono fun ω hω => ?_)
        rw [← liminf_nat_add _ N] at hω
        refine (ENNReal.rpow_le_rpow hω hq.le).trans (le_of_eq ?_)
        exact (ENNReal.orderIsoRpow q hq).liminf_apply
    _ ≤ liminf (fun j => ∫⁻ ω, M (s (j + N)) ω G ^ q ∂P) atTop :=
        lintegral_liminf_le' fun j => (hN _ (Nat.le_add_left _ _)).1.pow_const _
    _ ≤ C := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨j, hj⟩ := hb.exists
        exact hj.trans (hN _ (Nat.le_add_left _ _)).2

/-- A uniform bound for the probability of a large mass passes to the limit. -/
theorem prob_limit {D G : Set E} (hG : IsOpen G) (hGD : G ⊆ D) {M : T → Ω → Measure E} {M₂ : Ω → Measure E}
    (h : S04.LocalMeasureProbability P D l M M₂) (hf₂ : ∀ᵐ ω ∂P, ∀ K, IsCompact K → K ⊆ D → M₂ ω K < ⊤)
    {ε δ : ℝ≥0∞} (hC : ∀ᶠ t in l, P {ω | ε < M t ω G} ≤ δ) : P {ω | ε < M₂ ω G} ≤ δ := by
  obtain ⟨s, hs, hl⟩ := exists_seq_open hG hGD h hf₂
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.eventually hC)
  have hmono : Monotone fun n : ℕ => {ω | ∀ j ≥ n, ε < M (s j) ω G} := fun a b hab ω hω j hj => hω j (hab.trans hj)
  calc _ ≤ P (⋃ n : ℕ, {ω | ∀ j ≥ n, ε < M (s j) ω G}) := by
        refine measure_mono_ae (hl.mono fun ω hω (h1 : ε < M₂ ω G) => ?_)
        exact mem_iUnion.2 (eventually_atTop.1 (eventually_lt_of_lt_liminf (h1.trans_le hω)))
    _ = ⨆ n : ℕ, P {ω | ∀ j ≥ n, ε < M (s j) ω G} := hmono.measure_iUnion
    _ ≤ δ := iSup_le fun n => (measure_mono (t := {ω | ε < M (s (max n N)) ω G})
        fun ω (hω : ∀ j ≥ n, ε < M (s j) ω G) => hω (max n N) (le_max_left _ _)).trans (hN _ (le_max_right _ _))

omit [IsProbabilityMeasure P] [l.IsCountablyGenerated] [l.NeBot] in
/-- Local convergence and no escape of mass give convergence of all bounded integrals. -/
theorem weak_of_local {D : Set E} (hD : IsOpen D) {M : T → Ω → Measure E} {M₂ : Ω → Measure E}
    (h : S04.LocalMeasureProbability P D l M M₂)
    (hf : ∀ᶠ t in l, ∀ᵐ ω ∂P, ∀ K, IsCompact K → K ⊆ D → M t ω K < ⊤)
    (hf₂ : ∀ᵐ ω ∂P, ∀ K, IsCompact K → K ⊆ D → M₂ ω K < ⊤)
    (ht : ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ K, IsCompact K ∧ K ⊆ D ∧
      (∀ᶠ t in l, P {ω | ENNReal.ofReal ε < M t ω Kᶜ} ≤ ENNReal.ofReal δ) ∧
      P {ω | ENNReal.ofReal ε < M₂ ω Kᶜ} ≤ ENNReal.ofReal δ)
    {F : E → ℝ} (hF : ContinuousOn F D) (hFm : Measurable F) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |F x| ≤ B) :
    S04.InProbability P l (fun t ω => ∫ x, F x ∂M t ω) (fun ω => ∫ x, F x ∂M₂ ω) := by
  have key : ∀ (K : Set E) (χ : E → ℝ) (m : Measure E) (η : ℝ), 0 ≤ η → IsCompact K → m K < ⊤ →
      Continuous χ → (∀ x ∈ K, χ x = 1) → (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → m Kᶜ ≤ ENNReal.ofReal η →
      |∫ x, F x ∂m - ∫ x, χ x * F x ∂m| ≤ B * η := by
    intro K χ m η hη hK hmK hχ h1 h01 hmη
    have : IsFiniteMeasure m := ⟨by
      rw [← measure_add_measure_compl hK.measurableSet]
      exact ENNReal.add_lt_top.2 ⟨hmK, hmη.trans_lt ENNReal.ofReal_lt_top⟩⟩
    have i1 : Integrable F m := Integrable.of_bound hFm.aestronglyMeasurable B (ae_of_all _ hB)
    have i2 : Integrable (fun x => χ x * F x) m :=
      Integrable.of_bound (hχ.measurable.mul hFm).aestronglyMeasurable B (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h01 x).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (h01 x).2).trans (hB x))
    rw [← integral_sub i1 i2]
    have e : ∫ x, (F x - χ x * F x) ∂m = ∫ x in Kᶜ, (F x - χ x * F x) ∂m := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      rw [h1 x (not_not.1 hx)]; ring
    rw [e]
    have h3 := norm_setIntegral_le_of_norm_le_const (μ := m) (s := Kᶜ) (f := fun x => F x - χ x * F x) (C := B)
      (measure_lt_top _ _) fun x _ => by
        rw [Real.norm_eq_abs, show F x - χ x * F x = (1 - χ x) * F x by ring, abs_mul,
          abs_of_nonneg (by linarith [(h01 x).2])]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(h01 x).1])).trans (hB x)
    exact h3.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hη hmη) hB0)
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ 3 * ENNReal.ofReal d ≤ δ := by
    rcases eq_or_ne δ ⊤ with rfl | hδ'
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨δ.toReal / 3, div_pos (ENNReal.toReal_pos hδ.ne' hδ') three_pos, le_of_eq ?_⟩
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
        mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), ENNReal.ofReal_toReal hδ']
  set η : ℝ := ε / (3 * (B + 1)) with hηd
  have hη : 0 < η := by positivity
  have hBη : B * η ≤ ε / 3 := by
    rw [hηd, show ε / (3 * (B + 1)) = (ε / 3) / (B + 1) by field_simp, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨K, hK, hKD, h1, h2⟩ := ht η d hη hd0
  obtain ⟨χ, hχ, hχs, hχD, hχ1, hχ01⟩ := exists_cutoff hK hD hKD
  have hsupp : tsupport (fun x => χ x * F x) ⊆ tsupport χ := closure_mono (Function.support_mul_subset_left _ _)
  have hc : Continuous fun x => χ x * F x := by
    refine continuous_of_tsupport fun x hx => ?_
    exact (hχ.continuousAt).mul (hF.continuousAt (hD.mem_nhds (hχD (hsupp hx))))
  have h3 := h (fun x => χ x * F x) hc (hχs.mono' ((subset_tsupport _).trans hsupp)) (hsupp.trans hχD) (ε / 3) (by positivity)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h3 (ENNReal.ofReal d) (ENNReal.ofReal_pos.2 hd0), h1, hf] with t k1 k2 k3
  calc _ ≤ P ({ω | ε / 3 < |∫ x, χ x * F x ∂M t ω - ∫ x, χ x * F x ∂M₂ ω|} ∪
        ({ω | ENNReal.ofReal η < M t ω Kᶜ} ∪ {ω | ENNReal.ofReal η < M₂ ω Kᶜ})) := by
        refine measure_mono_ae ?_
        filter_upwards [k3, hf₂] with ω a b (c : ε < _)
        by_contra hn
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hn
        have e1 := key K χ (M t ω) η hη.le hK (a K hK hKD) hχ hχ1 hχ01 hn.2.1
        have e2 := key K χ (M₂ ω) η hη.le hK (b K hK hKD) hχ hχ1 hχ01 hn.2.2
        have e3 := hn.1
        rw [abs_le] at e1 e2 e3
        refine absurd c (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
    _ ≤ ENNReal.ofReal d + (ENNReal.ofReal d + ENNReal.ofReal d) :=
        (measure_union_le _ _).trans (add_le_add k1 ((measure_union_le _ _).trans (add_le_add k2 h2)))
    _ = 3 * ENNReal.ofReal d := by ring
    _ ≤ δ := hd

end CriticalFK.P98
