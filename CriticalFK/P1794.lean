import CriticalFK.P1794Mark
import CriticalFK.P1629Compiler

/-! P1794: `P1629.Gap11`: at random size the discrepancies of a chart spread out. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1794
open I01 P1335

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
  {h : ℕ} {n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest} {γ : IntVec (mosaicSchema (mosaicRequests h)).chunks}

/-- With a mark: the sections tend to 0 on every sample whose levels are thin from some size on. -/
theorem mark_sample {ω : Ω} (g : P1189.Tame p ω) (hn : Chunks h n) {k : ℕ} (hk : coef n γ k ≠ 0) (κ : ℤ) {F : Set (List ℕ)} (hF : F.Finite)
    (ht : ∀ i : ℕ, ∀ᶠ j in atTop, Thin (1 / ((i:ℝ) + 1) * p.scale j) (p.finite j ω)) :
    Tendsto (fun j => mosaicMarkLaw {m | m.2 ∈ F ∧ Holds n γ κ (p.finite j ω) (p.scale j) m}) atTop (𝓝 0) := by
  by_cases hex : ∃ᶠ j in atTop, ∃ m, Holds n γ κ (p.finite j ω) (p.scale j) m
  swap
  · refine tendsto_const_nhds.congr' ((not_frequently.1 hex).mono fun j hj => ?_)
    beta_reduce
    rw [show {m : MosaicMarks | m.2 ∈ F ∧ Holds n γ κ (p.finite j ω) (p.scale j) m} = ∅ from
      eq_empty_iff_forall_notMem.2 fun m hm => hj ⟨m, hm.2⟩, measure_empty]
  obtain ⟨j₀, m₀, H₀⟩ := hex.exists
  obtain ⟨a₀, t₀, hat, htk⟩ := coef_mark hk
  obtain ⟨lo, hi, rfl, hmem⟩ := mem_times hat htk
  have S₀ : Slice (p.finite j₀ ω) (p.scale j₀) (mosaicRequests h) m₀ (n a₀).1 (n a₀).2 :=
    slice_of (hn.chunk a₀) ((P865.fine_of H₀.1).valid _ _ (hn.get a₀))
  have hint : 0 ≤ (lo:ℝ) ∧ (lo:ℝ) < hi := by
    have h1 : MosaicTime.Interior m₀ (.mark lo hi k) := by
      rcases hat with e | e <;> rw [e]
      · exact S₀.plain.1.1
      · exact S₀.plain.2.1
    exact ⟨h1.1, by exact_mod_cast h1.2.1⟩
  have hcut : (∀ t u, (n a₀).2 ≠ .central t u) → 0 < P1343.cut (n a₀).2 := by
    intro hne
    rcases rings_of (hn.chunk a₀) ((P865.fine_of H₀.1).valid _ _ (hn.get a₀)) with ⟨t, u, e⟩ | ⟨-, e, -, side, -, h1, -⟩
    · exact absurd e (hne t u)
    · exact h1
  obtain ⟨η, hη, hsize⟩ := size_ev g (n a₀).2 hcut
  have hw := sub_pos.2 hint.2
  have key : ∀ i : ℕ, ∀ᶠ j in atTop, mosaicMarkLaw {m | m.2 ∈ F ∧ Holds n γ κ (p.finite j ω) (p.scale j) m} ≤
      ENNReal.ofReal (1 / ((i:ℝ) + 1) / (η * (hi - lo))) * Measure.count F := fun i =>
    (hsize.and ((ht i).and (g.scale.eventually_gt_atTop 0))).mono fun j hj =>
      marks_le fun u l => mark_section_le hn hk κ hat hmem hint.1 hint.2 hj.2.2 hη hj.1 hj.2.1 u l
  have hlim : Tendsto (fun i : ℕ => ENNReal.ofReal (1 / ((i:ℝ) + 1) / (η * (hi - lo))) * Measure.count F) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i : ℕ => 1 / ((i:ℝ) + 1) / (η * (hi - lo))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (η * (hi - lo))
    have h2 := ENNReal.Tendsto.mul_const (b := Measure.count F) (ENNReal.tendsto_ofReal h1) (.inr (Measure.count_apply_lt_top.2 hF).ne)
    simpa using h2
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨i, hi⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim) δ hδ).exists
  exact (key i).mono fun j hj => hj.trans hi

/-- Without marks: from some size on the relation fails for all marks. -/
theorem whole_sample (H3 : RingFact) {ω : Ω} (g : P1189.Tame p ω) (hbit : ∀ j, (p.finite j ω).2.2.2 = false) (hn : Chunks h n)
    (h0 : ∀ k, coef n γ k = 0) (κ : ℤ) {d : ℕ} (hd : ∀ a, (n a).2.address.length ≤ d)
    (hb : ∀ i : ℕ, ∀ᶠ j in atTop, p.finite j ω ∉ ⋃ σ : Fin (stops n γ).card → Bool,
      {x | Rel (stops n γ).card (fun i => sgn (σ i) * γ (en n γ i)) (-κ) (1 / ((i:ℝ) + 1)) (p.scale j) d x}) :
    ∀ᶠ j in atTop, ∀ m, ¬ Holds n γ κ (p.finite j ω) (p.scale j) m := by
  by_contra hev
  have hex : ∃ᶠ j in atTop, ∃ m, Holds n γ κ (p.finite j ω) (p.scale j) m :=
    (not_eventually.1 hev).mono fun j hj => by simpa only [not_forall, not_not] using hj
  have hcut : ∀ a, ¬ Central (n a).2 → 0 < P1343.cut (n a).2 := by
    intro a hc
    obtain ⟨j, m, hj⟩ := hex.exists
    obtain ⟨e, side, E⟩ := exposed_at hn hj.1 hc
    exact E.large.1
  obtain ⟨i, hi⟩ := window_ev (n := n) g hcut
  obtain ⟨j, ⟨m, hj⟩, h1, h2⟩ := (hex.and_eventually (hi.and (hb i))).exists
  obtain ⟨σ, hσ⟩ := to_rel H3 (hbit j) hn hj.1 h0 hj.2 h1 hd
  exact h2 (mem_iUnion.2 ⟨σ, hσ⟩)

/-- The relation in a legal chart with bounded marks. -/
def Tie (c : FiniteChartCode) (bound : ℕ) (n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest)
    (γ : IntVec (mosaicSchema (mosaicRequests h)).chunks) (κ : ℤ) (P : ℝ) : Set (PalmSample × MosaicMarks) :=
  {w | boundedChartMarks c bound w.2 ∧ Holds n γ κ w.1 P w.2}

theorem tie_measurable (c : FiniteChartCode) (bound : ℕ) (κ : ℤ) (P : ℝ) : MeasurableSet (Tie c bound n γ κ P) :=
  (measurable_snd (P551.boundedChartMarks_measurable c bound)).inter (measurableSet_setOfPred.2 (holds_measurable κ P))

/-- **The probabilities tend to 0.** -/
theorem tie_rare (hE : PrimaryExtractionExists) (hM : MosaicLimitsExist) (H1 : LevelFact) (H2 : OrderFact) (H3 : RingFact) (H4 : NearFact)
    (H5 : SwapFact) (H6 : KernelFact) (H7 : CentralFact) (c : FiniteChartCode) (bound : ℕ) (hn : Chunks h n) (hγ : γ ≠ 0) (κ : ℤ) :
    Tendsto (fun P : ℝ => ((pairLaw P).prod mosaicMarkLaw) (Tie c bound n γ κ P)) atTop (𝓝 0) := by
  have hB : mosaicMarkLaw {m | boundedChartMarks c bound m} ≠ ∞ := (P1302.boundedMarks_finite c bound).ne
  by_cases hk : ∃ k, coef n γ k ≠ 0
  · obtain ⟨k, hk⟩ := hk
    refine of_sections hE hM (fun P => tie_measurable c bound κ P) hB (fun P w hw => hw.1)
      (Bad := fun i P => {x | ¬ Thin (1 / ((i:ℝ) + 1) * P) x}) (fun i => H1 _ (by positivity)) fun Ω _ p hp => ?_
    filter_upwards [P1189.tame_ae hp] with ω g hb
    have h1 := mark_sample (γ := γ) g hn hk κ (P551.rankBox_finite (mosaicRequests c.key.requests).length bound)
      fun i => (hb i).mono fun j hj => not_not.1 hj
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun j =>
      measure_mono fun m hm => ⟨⟨hm.1.1.1, hm.1.2⟩, hm.2⟩
  push Not at hk
  by_cases hS : (stops n γ).Nonempty
  swap
  · refine tendsto_const_nhds.congr fun P => ?_
    rw [show Tie c bound n γ κ P = ∅ from eq_empty_iff_forall_notMem.2 fun w hw => hS (stops_nonempty hn hw.2.1 hk hγ), measure_empty]
  set d := Finset.univ.sup fun a => (n a).2.address.length
  have hr : 0 < (stops n γ).card := Finset.card_pos.2 hS
  refine of_sections hE hM (fun P => tie_measurable c bound κ P) hB (fun P w hw => hw.1)
    (Bad := fun i P => ⋃ σ : Fin (stops n γ).card → Bool,
      {x | Rel (stops n γ).card (fun i => sgn (σ i) * γ (en n γ i)) (-κ) (1 / ((i:ℝ) + 1)) P d x}) (fun i => ?_) fun Ω _ p hp => ?_
  · have h1 : Tendsto (fun P : ℝ => ∑ σ : Fin (stops n γ).card → Bool,
        pairLaw P {x | Rel (stops n γ).card (fun i => sgn (σ i) * γ (en n γ i)) (-κ) (1 / ((i:ℝ) + 1)) P d x}) atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ∑ _σ : Fin (stops n γ).card → Bool, 0 by simp]
      refine tendsto_finsetSum _ fun σ _ => rare H2 H4 H5 H6 H7 hr (fun a => mul_ne_zero ?_ (Finset.mem_filter.1 (en_mem a)).2.1) (by positivity) ?_ d
      · unfold sgn; split_ifs <;> decide
      · rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ i := Nat.cast_nonneg _
        linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun P => measure_iUnion_fintype_le _ _
  · filter_upwards [P1189.tame_ae hp, bit_ae hp] with ω g g' hb
    refine tendsto_const_nhds.congr' ((whole_sample H3 g g' hn hk κ
      (fun a => Finset.le_sup (f := fun a => (n a).2.address.length) (Finset.mem_univ a)) hb).mono fun j hj => ?_)
    beta_reduce
    rw [show {m : MosaicMarks | (p.finite j ω, m) ∈ Tie c bound n γ κ (p.scale j)} = ∅ from
      eq_empty_iff_forall_notMem.2 fun m hm => hj m hm.2, measure_empty]

/-- **`P1629.Gap11`.** -/
theorem Gap11_of (hE : CriticalFK.I01.PrimaryExtractionExists) (hM : CriticalFK.I01.MosaicLimitsExist) : CriticalFK.P1629.Gap11 := by
  intro H1 H2 H3 H4 H5 H6 H7 c bound γ κ hγ
  obtain ⟨n, hinj, hn'⟩ := chunk_request c.key.requests
  have hn : Chunks c.key.requests n := ⟨hinj, fun a => (hn' a).1, fun a => (hn' a).2.1, fun a => (hn' a).2.2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tie_rare hE hM H1 H2 H3 H4 H5 H6 H7 c bound hn hγ κ)
    (fun _ => zero_le) fun P => measure_mono fun w hw => ?_
  have H : finiteMosaicAdmissible w.1 P c.key.requests w.2 := hw.1.2.1
  exact ⟨hw.1.1, H, (congrArg (· + κ) (comb_eq (γ := γ) hn H).symm).trans hw.2⟩

end CriticalFK.P1794
#print axioms CriticalFK.P1794.Gap11_of
