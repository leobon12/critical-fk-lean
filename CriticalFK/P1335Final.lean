import CriticalFK.P1335Loops
import CriticalFK.P1335Rare
import CriticalFK.P1311Estimate

/-! P1335: from probabilities which tend to zero to almost every sample, and the target from the seven facts. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- What holds from some size on has at least the lower limit of the probabilities. -/
theorem eventually_null (hp : IsMarkedPrimaryExtraction p) {Bad : ℝ → Set PalmSample} (h : Tendsto (fun P : ℝ => pairLaw P (Bad P)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂p.law, ¬ ∀ᶠ j in atTop, p.finite j ω ∈ Bad (p.scale j) := by
  rw [ae_iff]
  simp only [not_not]
  have e : {ω | ∀ᶠ j in atTop, p.finite j ω ∈ Bad (p.scale j)} ⊆ ⋃ N : ℕ, {ω | ∀ j ≥ N, p.finite j ω ∈ Bad (p.scale j)} := by
    intro ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 hω
    exact mem_iUnion.2 ⟨N, hN⟩
  refine measure_mono_null e (measure_iUnion_null fun N => ?_)
  refine le_antisymm (ge_of_tendsto (h.comp hp.1.1) ?_) zero_le
  filter_upwards [eventually_ge_atTop N] with j hj
  calc p.law {ω | ∀ j ≥ N, p.finite j ω ∈ Bad (p.scale j)} ≤ p.law (p.finite j ⁻¹' Bad (p.scale j)) := measure_mono fun ω hω => hω j hj
    _ ≤ p.law.map (p.finite j) (Bad (p.scale j)) := Measure.le_map_apply (hp.1.2.1 j).2.1.aemeasurable _
    _ = _ := by rw [(hp.1.2.1 j).2.2]; rfl

theorem Thin.mono {d d' : ℝ} (h : d ≤ d') {x : PalmSample} (H : Thin d x) : Thin d' x :=
  ⟨fun c => (H.1 c).trans_le h, fun a e he s r hs c => (H.2 a e he s r hs c).trans_le h⟩

theorem thins_ae (H1 : LevelFact) (hp : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, Thins p ω := by
  have h : ∀ i : ℕ, ∀ᵐ ω ∂p.law, ¬ ∀ᶠ j in atTop, p.finite j ω ∈ {x | ¬ Thin (1 / ((i:ℝ) + 1) * p.scale j) x} := fun i =>
    eventually_null hp (Bad := fun P => {x | ¬ Thin (1 / ((i:ℝ) + 1) * P) x}) (H1 _ (by positivity))
  filter_upwards [ae_all_iff.2 h] with ω hω ε hε
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  refine (not_eventually.1 (hω i)).mono fun j hj => ?_
  simp only [not_not] at hj
  exact hj.mono (mul_le_mul_of_nonneg_right hi.le (hp.1.2.1 j).1.le)

theorem bit_ae (hp : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, ∀ j, (p.finite j ω).2.2.2 = false := by
  refine ae_all_iff.2 fun j => ?_
  have h := P1311.start_bit (p.scale j)
  rw [← (hp.1.2.1 j).2.2] at h
  exact ae_of_ae_map (hp.1.2.1 j).2.1.aemeasurable h

variable {h : ℕ} {n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest}
  {γ : IntVec (mosaicSchema (mosaicRequests h)).chunks}

/-- The rings of the chart keep both sides in one window. -/
theorem window_ev {ω : Ω} (g : P1189.Tame p ω) (hcut : ∀ a, ¬ Central (n a).2 → 0 < P1343.cut (n a).2) :
    ∃ i₀ : ℕ, ∀ᶠ j in atTop, Window n (1 / ((i₀:ℝ) + 1)) (p.scale j) (p.finite j ω) := by
  choose C hC using fun a => g.mosaic (n a).2.address
  have h1 : ∀ a, ∃ i : ℕ, C a ≤ i ∧ (¬ Central (n a).2 → 1 / ((i:ℝ) + 1) ≤ P1343.cut (n a).2 / 2) := by
    intro a
    obtain ⟨i, hi⟩ := exists_nat_ge (C a)
    by_cases hc : Central (n a).2
    · exact ⟨i, hi, fun h' => absurd hc h'⟩
    · have hκ : (0:ℝ) < P1343.cut (n a).2 / 2 := by have := hcut a hc; have : (0:ℝ) < P1343.cut (n a).2 := by exact_mod_cast this
                                                    linarith
      obtain ⟨i', hi'⟩ := exists_nat_one_div_lt hκ
      refine ⟨max i i', hi.trans (by exact_mod_cast le_max_left _ _), fun _ => le_trans ?_ hi'.le⟩
      apply one_div_le_one_div_of_le (by positivity)
      have : (i':ℝ) ≤ (max i i' : ℕ) := by exact_mod_cast le_max_right _ _
      linarith
  choose I hI1 hI2 using h1
  refine ⟨Finset.univ.sup I, ?_⟩
  have h2 : ∀ a, ∀ᶠ j in atTop, ¬ Central (n a).2 → ∀ e ∈ mosaicTrace (p.finite j ω) (n a).2.address, ∀ side runs, e.step = .face side runs →
      (P1343.cut (n a).2 : ℝ) * p.scale j < max runs.length runs.sum →
        (P1343.cut (n a).2 : ℝ) / 2 * p.scale j ≤ runs.length ∧ (P1343.cut (n a).2 : ℝ) / 2 * p.scale j ≤ runs.sum := by
    intro a
    by_cases hc : Central (n a).2
    · exact Eventually.of_forall fun j h' => absurd hc h'
    · exact (both_long g (n a).2.address (by exact_mod_cast hcut a hc)).mono fun j hj _ => hj
  filter_upwards [eventually_all.2 h2, eventually_all.2 hC, g.scale.eventually_gt_atTop 0] with j k1 k2 k3 a hc e he side runs hs hl
  obtain ⟨h3, h4⟩ := k1 a hc e he side runs hs hl
  have h5 := k2 a e he
  rw [hs] at h5
  have hle : (I a : ℝ) ≤ (Finset.univ.sup I : ℕ) := by exact_mod_cast Finset.le_sup (f := I) (Finset.mem_univ a)
  have h6 : 1 / (((Finset.univ.sup I : ℕ) : ℝ) + 1) * p.scale j ≤ (P1343.cut (n a).2 : ℝ) / 2 * p.scale j := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (hI2 a hc)) k3.le
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h7 : ((max runs.length runs.sum : ℕ) : ℝ) ≤ p.scale j / (1 / (((Finset.univ.sup I : ℕ) : ℝ) + 1)) := by
    rw [div_div_eq_mul_div, div_one, mul_comm]
    exact h5.trans (mul_le_mul_of_nonneg_right (by linarith [hI1 a]) k3.le)
  have h8 : (runs.length : ℝ) ≤ (max runs.length runs.sum : ℕ) := by exact_mod_cast le_max_left _ _
  have h9 : ((runs.sum : ℕ) : ℝ) ≤ (max runs.length runs.sum : ℕ) := by exact_mod_cast le_max_right _ _
  exact ⟨⟨h6.trans h3, h8.trans h7⟩, h6.trans h4, h9.trans h7⟩

/-- **The case without marks.** -/
theorem whole_case (H2 : OrderFact) (H3 : RingFact) (H4 : NearFact) (H5 : SwapFact) (H6 : KernelFact) (H7 : CentralFact)
    (hp : IsMarkedPrimaryExtraction p) (hn : Chunks h n) (h0 : ∀ k, coef n γ k = 0) (hγ : γ ≠ 0) (κ : ℤ) :
    ∀ᵐ ω ∂p.law, ∀ m : MosaicMarks, ¬ ∀ᶠ j in atTop, Holds n γ κ (p.finite j ω) (p.scale j) m := by
  by_cases hS : (stops n γ).Nonempty
  swap
  · refine Eventually.of_forall fun ω m hev => ?_
    obtain ⟨j, hj⟩ := hev.exists
    exact hS (stops_nonempty hn hj.1 h0 hγ)
  set d := Finset.univ.sup fun a => (n a).2.address.length
  have hr : 0 < (stops n γ).card := Finset.card_pos.2 hS
  have hbad : ∀ i : ℕ, ∀ᵐ ω ∂p.law, ¬ ∀ᶠ j in atTop, p.finite j ω ∈ ⋃ σ : Fin (stops n γ).card → Bool,
      {x | Rel (stops n γ).card (fun i => sgn (σ i) * γ (en n γ i)) (-κ) (1 / ((i:ℝ) + 1)) (p.scale j) d x} := by
    intro i
    refine eventually_null hp (Bad := fun P => ⋃ σ : Fin (stops n γ).card → Bool,
      {x | Rel (stops n γ).card (fun i => sgn (σ i) * γ (en n γ i)) (-κ) (1 / ((i:ℝ) + 1)) P d x}) ?_
    have h1 : Tendsto (fun P : ℝ => ∑ σ : Fin (stops n γ).card → Bool,
        pairLaw P {x | Rel (stops n γ).card (fun i => sgn (σ i) * γ (en n γ i)) (-κ) (1 / ((i:ℝ) + 1)) P d x}) atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ∑ _σ : Fin (stops n γ).card → Bool, 0 by simp]
      refine tendsto_finsetSum _ fun σ _ => rare H2 H4 H5 H6 H7 hr (fun a => mul_ne_zero ?_ (Finset.mem_filter.1 (en_mem a)).2.1) (by positivity) ?_ d
      · unfold sgn; split_ifs <;> decide
      · rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ i := Nat.cast_nonneg _
        linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun P => measure_iUnion_fintype_le _ _
  filter_upwards [ae_all_iff.2 hbad, P1189.tame_ae hp, bit_ae hp] with ω g1 g2 g3 m hev
  have hcut : ∀ a, ¬ Central (n a).2 → 0 < P1343.cut (n a).2 := by
    intro a hc
    obtain ⟨j, hj⟩ := hev.exists
    obtain ⟨e, side, E⟩ := exposed_at hn hj.1 hc
    exact E.large.1
  obtain ⟨i, hi⟩ := window_ev (n := n) g2 hcut
  refine g1 i ((hev.and hi).mono fun j hj => ?_)
  obtain ⟨σ, hσ⟩ := to_rel H3 (g3 j) hn hj.1.1 h0 hj.1.2 hj.2 (d := d) fun a => Finset.le_sup (f := fun a => (n a).2.address.length) (Finset.mem_univ a)
  exact mem_iUnion.2 ⟨σ, hσ⟩

/-- **The target from the seven facts.** -/
theorem gap2_of_facts (H1 : LevelFact) (H2 : OrderFact) (H3 : RingFact) (H4 : NearFact) (H5 : SwapFact) (H6 : KernelFact) (H7 : CentralFact) :
    CriticalFK.P881.Gap2 := by
  intro Ω _ p hp c _ bound
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have : SFinite mosaicMarkLaw := by
    have : IsProbabilityMeasure seedsLaw := P659.seeds_probability
    unfold mosaicMarkLaw; infer_instance
  obtain ⟨n, hinj, hn'⟩ := chunk_request c.key.requests
  have hn : Chunks c.key.requests n := ⟨hinj, fun a => (hn' a).1, fun a => (hn' a).2.1, fun a => (hn' a).2.2⟩
  have key : ∀ (γ : IntVec (mosaicSchema (mosaicRequests c.key.requests)).chunks) (κ : ℤ), ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), γ ≠ 0 →
      ¬ ∀ᶠ j in atTop, Holds n γ κ (p.finite j z.1) (p.scale j) z.2 := by
    intro γ κ
    by_cases hγ : γ = 0
    · exact Eventually.of_forall fun z h' => absurd hγ h'
    by_cases hk : ∃ k, coef n γ k ≠ 0
    · obtain ⟨k, hk⟩ := hk
      exact (mark_case (fun j => (hp.1.2.1 j).2.1) (P1189.tame_ae hp) (thins_ae H1 hp) hn hk κ).mono fun z hz _ => hz
    · push Not at hk
      exact (Measure.quasiMeasurePreserving_fst.ae (whole_case H2 H3 H4 H5 H6 H7 hp hn hk hγ κ)).mono fun z hz _ => hz z.2
  have hcount : Countable (IntVec (mosaicSchema (mosaicRequests c.key.requests)).chunks) := by unfold IntVec; infer_instance
  filter_upwards [ae_all_iff.2 fun γ => ae_all_iff.2 fun κ => key γ κ] with z hz hst γ κ hγ hev
  refine hz γ κ hγ ((hev.and hst).mono fun j hj => ?_)
  have H : finiteMosaicAdmissible (p.finite j z.1) (p.scale j) c.key.requests z.2 := hj.2.2.1
  exact ⟨H, (congrArg (· + κ) (comb_eq (γ := γ) hn H).symm).trans hj.1⟩

end CriticalFK.P1335
