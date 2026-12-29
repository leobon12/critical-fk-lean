import CriticalFK.P187Law
import CriticalFK.P187Good
import CriticalFK.S08StatementsPeeling
import CriticalFK.S09StatementsBoundary

/-! Good subsequences: three countable families of bad events with vanishing probability. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P187
open S08 S09 P165

/-- First Borel–Cantelli along one subsequence, for countably many families. -/
lemma borel_cantelli {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {Q : Measure Ω}
    {B : ι → ℕ → Set Ω} (h : ∀ κ, Tendsto (fun n => Q (B κ n)) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂Q, ∀ κ, ∀ᶠ n in atTop, ω ∉ B κ (s n) := by
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  have h1 : ∀ n : ℕ, ∀ᶠ m in atTop, ∀ κ, f κ ≤ n → Q (B κ m) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    have hfin : {κ | f κ ≤ n}.Finite := (finite_Iic n).preimage hf.injOn
    refine (hfin.eventually_all.2 fun κ _ => ?_).mono fun m hm κ hκ => hm κ hκ
    exact (h κ).eventually (ge_mem_nhds (ENNReal.pow_pos (by simp) n))
  obtain ⟨s, hs, h2⟩ := extraction_forall_of_eventually h1
  refine ⟨s, hs, ae_all_iff.2 fun κ => ?_⟩
  have h3 : ∑' n, Q (B κ (s (n + f κ))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n) ?_
      (ENNReal.tsum_le_tsum fun n => ?_)
    · rw [ENNReal.tsum_geometric]; simp
    · refine (h2 (n + f κ) κ (by omega)).trans ?_
      exact pow_le_pow_of_le_one zero_le (by simp) (by omega)
  filter_upwards [ae_eventually_notMem h3] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨N + f κ, fun n hn => ?_⟩
  have := hN (n - f κ) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

lemma measurable_wordSet (S : Set (List F14.Step)) :
    MeasurableSet {ρ : FiniteExploration | ρ.word ∈ S} :=
  measurable_word MeasurableSet.of_discrete

/-- The part of `OccurrenceLaw` which is used; stable under subsequences. -/
structure Samp {Ω D : Type} [MeasurableSpace Ω] (Q : Measure Ω) (P : ℕ → ℝ)
    (b : ℕ → SideLengths) (r : ℕ → Ω → OccurrenceReadout) (β : Ω → S07.Branch D) : Prop where
  prob : IsProbabilityMeasure Q
  one : ∀ n, 1 < P n
  lim : Tendsto P atTop atTop
  mw : ∀ n, Measurable (fun ω => (r n ω).word)
  mr : ∀ n k, Measurable (fun ω => (r n ω).finiteRecord k)
  lw : ∀ n, Q.map (fun ω => (r n ω).word) = peelingSequenceLaw (b n)
  lr : ∀ n k, (Q.restrict {ω | Alive (b n) (r n ω).word k}).map
    (fun ω => (r n ω).finiteRecord k) = finiteExplorationLaw (b n) k
  ae : ∀ᵐ ω ∂Q, (∀ n, IncidenceReadout (b n) (r n ω)) ∧ LabelInput (β ω) ∧
    S07.Polarity (S07.branchPath (β ω)) ∧
    PreterminalJ1 (fun n => sequencePath (P n) (b n) (r n ω).word) (S07.branchPath (β ω))

variable {Ω D : Type} [MeasurableSpace Ω] {Q : Measure Ω} {P : ℕ → ℝ} {b : ℕ → SideLengths}
  {r : ℕ → Ω → OccurrenceReadout} {β : Ω → S07.Branch D}

lemma Samp.of_law [MeasurableSpace D] (h : OccurrenceLaw Q P b r β) : Samp Q P b r β := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h7, h8, h9.mono fun ω h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩

lemma Samp.comp (S : Samp Q P b r β) {k : ℕ → ℕ} (hk : StrictMono k) :
    Samp Q (P ∘ k) (b ∘ k) (r ∘ k) β where
  prob := S.prob
  one _ := S.one _
  lim := S.lim.comp hk.tendsto_atTop
  mw _ := S.mw _
  mr _ := S.mr _
  lw _ := S.lw _
  lr _ := S.lr _
  ae := S.ae.mono fun _ h => ⟨fun _ => h.1 _, h.2.1, h.2.2.1,
    fun t ht ε hε => hk.tendsto_atTop.eventually (h.2.2.2 t ht ε hε)⟩

namespace Samp

lemma rec_le (S : Samp Q P b r β) (n k : ℕ) (Z : Set FiniteExploration) :
    Q {ω | Alive (b n) (r n ω).word k ∧ (r n ω).finiteRecord k ∈ Z} ≤
      finiteExplorationLaw (b n) k Z := by
  rw [← S.lr n k]
  refine le_trans ?_ (Measure.le_map_apply (S.mr n k).aemeasurable Z)
  refine le_trans (measure_mono ?_) (Measure.le_restrict_apply _ _)
  exact fun ω h => ⟨h.2, h.1⟩

lemma rec_eq (S : Samp Q P b r β) (n k : ℕ) {Z : Set FiniteExploration} (hZ : MeasurableSet Z) :
    finiteExplorationLaw (b n) k Z =
      Q {ω | Alive (b n) (r n ω).word k ∧ (r n ω).finiteRecord k ∈ Z} := by
  rw [← S.lr n k, Measure.map_apply (S.mr n k) hZ, Measure.restrict_apply (S.mr n k hZ)]
  congr 1; ext ω; exact and_comm

lemma legal (S : Samp Q P b r β) (h10 : S08.L5_10b) :
    ∀ᵐ ω ∂Q, ∀ n, Legal (b n) (r n ω).word := by
  refine ae_all_iff.2 fun n => ?_
  have h := legal_ae (h10.2.2.1 (b n))
  rw [← S.lw n] at h
  exact ae_of_ae_map (S.mw n).aemeasurable h

lemma word_rec {b : SideLengths} {r : OccurrenceReadout} (hr : IncidenceReadout b r) {N i : ℕ}
    (hal : Alive b r.word N) (hi : i < N) : (r.finiteRecord N).word[i]? = r.word i := by
  rw [(hr.2.2.1 N).2.1, alive_letter hal hi]
  simp [hi]

lemma pe (S : Samp Q P b r β) : ∀ᵐ ω ∂Q, ∀ n i s j, Alive (b n) (r n ω).word (i + 1) →
    (r n ω).word i = some (.bridge s j) →
    ∃ E : S03.Disk j, ((r n ω).finiteRecord (i + 1)).payload i = some ⟨j, E⟩ := by
  have h1 : ∀ᵐ ω ∂Q, ∀ n i, ¬ (Alive (b n) (r n ω).word (i + 1) ∧ (r n ω).finiteRecord (i + 1) ∈
      {ρ | ∃ i s j, ρ.word[i]? = some (F14.Step.bridge s j) ∧
        ¬ ∃ E : S03.Disk j, ρ.payload i = some ⟨j, E⟩}) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
    exact measure_eq_zero_iff_ae_notMem.1
      (le_antisymm ((S.rec_le n (i + 1) _).trans (payload_null (b n) (i + 1)).le) zero_le)
  filter_upwards [h1, S.ae] with ω h2 h3 n i s j hal hw
  by_contra hE
  exact h2 n i ⟨hal, i, s, j, (word_rec (h3.1 n) hal (Nat.lt_succ_self i)).trans hw, hE⟩

/-- Positive limits of the starts. -/
lemma starts (S : Samp Q P b r β) : ∃ z, ConvergingStarts P b z := by
  have := S.prob
  obtain ⟨ω, -, hb, -, hc⟩ := S.ae.exists
  set v := S07.branchPath (β ω)
  have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < v.1 := by simpa using hb.1.1
  have key : ∀ a, Tendsto (fun n => ((b n).get a : ℝ) / P n) atTop
      (𝓝 (S07.sidePath v (cs a) 0)) := by
    intro a
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hc 0 h0 ε hε] with n ⟨l, _, h2⟩
    have h3 := h2 0 le_rfl
    have h4 : l 0 = 0 := l.map_bot
    rw [h4] at h3
    have h5 := (side_le_dist (cs a) _ _).trans_lt h3
    rw [sd_eq (S.one n), show count (P n) 0 = 0 by simp [count]] at h5
    simpa [sd, P187.ht, disp, Real.dist_eq, S07.sidePath] using h5
  have hpos := hb.1.2.2.2.1 0 h0
  exact ⟨(v.2.val 0), S.one, S.lim, hpos.1, hpos.2, key .left, key .right⟩

/-- Uniform smallness of the pinch probability for large perimeters. -/
lemma crit (S : Samp Q P b r β) (hF : S09.L5_12_fresh) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    {η : ℝ≥0∞} (hη : 0 < η) : ∀ᶠ n in atTop, ∀ p : ℕ, A * P n ≤ (p : ℝ) →
      S03.criticalDisk p (pinchEvent p ε) ≤ η := by
  obtain ⟨p₀, hp⟩ := eventually_atTop.1 ((hF.1 ε hε).eventually (ge_mem_nhds hη))
  filter_upwards [(S.lim.const_mul_atTop hA).eventually (eventually_ge_atTop (p₀ : ℝ))]
    with n hn p h
  exact hp p (by exact_mod_cast hn.trans h)

lemma np_zero (S : Samp Q P b r β) (hF : S09.L5_12_fresh)
    (hc : ∀ p, IsProbabilityMeasure (S03.criticalDisk p)) (q A ε : ℚ) :
    Tendsto (fun n => Q {ω | 0 < A ∧ 0 < ε ∧ Alive (b n) (r n ω).word (count (P n) (rt q)) ∧
      A * P n ≤ (((r n ω).frontier (count (P n) (rt q))).1 : ℝ) ∧
      ((r n ω).frontier (count (P n) (rt q))).2 ∈ pinchEvent _ (ε : ℝ)}) atTop (𝓝 0) := by
  have := S.prob
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  by_cases hA : 0 < A ∧ 0 < ε
  swap
  · refine Eventually.of_forall fun n => ?_
    convert zero_le (a := η)
    convert measure_empty (μ := Q)
    exact eq_empty_of_forall_notMem fun ω h => hA ⟨h.1, h.2.1⟩
  filter_upwards [S.crit hF (A := A) (ε := ε) (by exact_mod_cast hA.1) (by exact_mod_cast hA.2) hη]
    with n hn
  set K := count (P n) (rt q)
  have h1 := (S.rec_le n K _).trans (pay_le hc (b n) K K univ (η := η) hn)
  refine le_trans (measure_mono_ae ?_) (h1.trans (mul_le_of_le_one_right zero_le ?_))
  · filter_upwards [S.ae] with ω hω h
    exact ⟨h.2.2.1, trivial, _, ((hω.1 n).2.2.1 K).2.2, h.2.2.2⟩
  · rw [S.rec_eq n K (measurable_wordSet univ)]
    exact prob_le_one

lemma firstBig_congr {w w' : PeelingSequence} {k₁ k₂ i : ℕ} {A : ℝ}
    (h : ∀ m ≤ i, w m = w' m) : FirstBig w k₁ k₂ A i ↔ FirstBig w' k₁ k₂ A i := by
  unfold FirstBig Big
  rw [h i le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun m => forall_congr' fun _ => forall_congr' fun h2 => by rw [h m h2.le]

lemma dp_zero (S : Samp Q P b r β) (hF : S09.L5_12_fresh)
    (hc : ∀ p, IsProbabilityMeasure (S03.criticalDisk p)) (q₁ q₂ A ε : ℚ) :
    Tendsto (fun n => Q {ω | 0 < A ∧ 0 < ε ∧ ∃ i,
      FirstBig (r n ω).word (count (P n) (rt q₁)) (count (P n) (rt q₂)) (A * P n) i ∧
      Alive (b n) (r n ω).word (i + 1) ∧
      ∃ E, ((r n ω).finiteRecord (i + 1)).payload i = some E ∧
        E.2 ∈ pinchEvent E.1 (ε : ℝ)}) atTop (𝓝 0) := by
  have := S.prob
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  by_cases hA : 0 < A ∧ 0 < ε
  swap
  · refine Eventually.of_forall fun n => ?_
    convert zero_le (a := η)
    convert measure_empty (μ := Q)
    exact eq_empty_of_forall_notMem fun ω h => hA ⟨h.1, h.2.1⟩
  filter_upwards [S.crit hF (A := A) (ε := ε) (by exact_mod_cast hA.1) (by exact_mod_cast hA.2) hη]
    with n hn
  set k₁ := count (P n) (rt q₁)
  set k₂ := count (P n) (rt q₂)
  let W : ℕ → Set (List F14.Step) := fun i => {L | FirstBig (fun m => L[m]?) k₁ k₂ (A * P n) i}
  let F : ℕ → Set Ω := fun i => {ω | Alive (b n) (r n ω).word (i + 1) ∧
    FirstBig (r n ω).word k₁ k₂ (A * P n) i}
  have hWF : ∀ᵐ ω ∂Q, ∀ i, Alive (b n) (r n ω).word (i + 1) →
      (((r n ω).finiteRecord (i + 1)).word ∈ W i ↔ FirstBig (r n ω).word k₁ k₂ (A * P n) i) := by
    filter_upwards [S.ae] with ω hω i hal
    exact firstBig_congr fun m hm => word_rec (hω.1 n) hal (by omega)
  have hFm : ∀ i, MeasurableSet (F i) := by
    intro i
    have : MeasurableSet {w : PeelingSequence | Alive (b n) w (i + 1) ∧
        FirstBig w k₁ k₂ (A * P n) i} := by
      refine measurableSet_setOfPred.2 (measurable_finite (i + 1) _ fun w w' hw => ?_)
      unfold Alive
      rw [before_congr (b n) (i + 1) hw, firstBig_congr fun m hm => hw m (by omega)]
    exact S.mw n this
  have hterm : ∀ i, Q {ω | Alive (b n) (r n ω).word (i + 1) ∧ (r n ω).finiteRecord (i + 1) ∈
      {ρ | ρ.word ∈ W i ∧ ∃ E, ρ.payload i = some E ∧ A * P n ≤ (E.1 : ℝ) ∧
        E.2 ∈ pinchEvent E.1 (ε : ℝ)}} ≤ η * Q (F i) := by
    intro i
    refine (S.rec_le n (i + 1) _).trans ((pay_le hc (b n) (i + 1) i (W i) hn).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [S.rec_eq n (i + 1) (measurable_wordSet (W i))]
    refine measure_mono_ae ?_
    filter_upwards [hWF] with ω hω h
    exact ⟨h.1, (hω i h.1).1 h.2⟩
  have hdis : ∑ i ∈ Finset.range k₂, Q (F i) ≤ 1 := by
    rw [← measure_biUnion_finset ?_ fun i _ => hFm i]
    · exact prob_le_one
    · intro i _ j _ hij
      refine Set.disjoint_left.2 fun ω h1 h2 => ?_
      rcases lt_or_gt_of_ne hij with h | h
      · exact h2.2.2.2.2 i h1.2.1 h h1.2.2.2.1
      · exact h1.2.2.2.2 j h2.2.1 h h2.2.2.2.1
  refine le_trans (measure_mono_ae ?_) (le_trans (measure_biUnion_finset_le (Finset.range k₂)
    fun i => {ω | Alive (b n) (r n ω).word (i + 1) ∧ (r n ω).finiteRecord (i + 1) ∈
      {ρ | ρ.word ∈ W i ∧ ∃ E, ρ.payload i = some E ∧ A * P n ≤ (E.1 : ℝ) ∧
        E.2 ∈ pinchEvent E.1 (ε : ℝ)}}) ?_)
  · filter_upwards [hWF, S.pe] with ω h1 h2 h
    obtain ⟨-, -, i, h3, h4, E, h5, h6⟩ := h
    have h7 : ω ∈ ⋃ i ∈ Finset.range k₂, {ω | Alive (b n) (r n ω).word (i + 1) ∧
        (r n ω).finiteRecord (i + 1) ∈ {ρ | ρ.word ∈ W i ∧ ∃ E, ρ.payload i = some E ∧
          A * P n ≤ (E.1 : ℝ) ∧ E.2 ∈ pinchEvent E.1 (ε : ℝ)}} := by
      simp only [mem_iUnion]
      refine ⟨i, Finset.mem_range.2 h3.2.1, h4, (h1 i h4).2 h3, E, h5, ?_, h6⟩
      obtain ⟨s, j, e1, e2⟩ := h3.2.2.1
      obtain ⟨E', hE'⟩ := h2 n i s j h4 e1
      obtain rfl := Option.some.inj (h5.symm.trans hE')
      exact e2
    exact h7
  · refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right zero_le hdis

lemma sw_zero (S : Samp Q P b r β) (h10 : S08.L5_10b) (h51 : S08.E5_1) (h14 : S09.U5_14b)
    (h c M ε : ℚ) : Tendsto (fun n => Q {ω | (0 < h ∧ 0 < c ∧ c < M ∧ 0 < ε) ∧
      Alive (b n) (r n ω).word ⌈(rt h : ℝ) * F05.peelingTime (P n)⌉₊ ∧
      pre (r n ω).word ⌈(rt h : ℝ) * F05.peelingTime (P n)⌉₊ ∈
        {w | CompactSurvival (rt h) c M (scaledWordPath (P n)
            ((b n).left / P n, (b n).right / P n) w) ∧
          longSwitchString w (ε * F05.peelingTime (P n))}}) atTop (𝓝 0) := by
  by_cases hp : 0 < h ∧ 0 < c ∧ c < M ∧ 0 < ε
  swap
  · refine tendsto_const_nhds.congr fun n => ?_
    symm
    convert measure_empty (μ := Q)
    exact eq_empty_of_forall_notMem fun ω h => hp h.1
  obtain ⟨z, hz⟩ := S.starts
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h14 P b z hz (rt h) c M ε (Real.toNNReal_pos.2 (by exact_mod_cast hp.1))
      (by exact_mod_cast hp.2.1) (by exact_mod_cast hp.2.2.1) (by exact_mod_cast hp.2.2.2))
    (fun _ => zero_le) fun n => ?_
  beta_reduce
  rw [compactWordLaw, ← h51.2.2.2.2.2.1]
  refine le_trans ?_ (prefix_le (h10.2.2.1 (b n)) _ _)
  rw [← S.lw n]
  refine le_trans (measure_mono ?_) (Measure.le_map_apply (S.mw n).aemeasurable _)
  exact fun ω h => h.2

end Samp

/-- Almost every sample is good along one subsequence. -/
theorem exists_good (hF : S09.L5_12_fresh) (hc : ∀ p, IsProbabilityMeasure (S03.criticalDisk p))
    (h10 : S08.L5_10b) (h51 : S08.E5_1) (h14 : S09.U5_14b) (S : Samp Q P b r β) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂Q,
      Good (P ∘ s) (b ∘ s) (fun n => r (s n) ω) (β ω) := by
  obtain ⟨s, hs, h⟩ := borel_cantelli (Q := Q)
    (ι := (ℚ × ℚ × ℚ) ⊕ (ℚ × ℚ × ℚ × ℚ) ⊕ (ℚ × ℚ × ℚ × ℚ))
    (B := fun κ n => match κ with
      | .inl (q, A, ε) => {ω | 0 < A ∧ 0 < ε ∧
        Alive (b n) (r n ω).word (count (P n) (rt q)) ∧
        A * P n ≤ (((r n ω).frontier (count (P n) (rt q))).1 : ℝ) ∧
        ((r n ω).frontier (count (P n) (rt q))).2 ∈ pinchEvent _ (ε : ℝ)}
      | .inr (.inl (q₁, q₂, A, ε)) => {ω | 0 < A ∧ 0 < ε ∧ ∃ i,
        FirstBig (r n ω).word (count (P n) (rt q₁)) (count (P n) (rt q₂)) (A * P n) i ∧
        Alive (b n) (r n ω).word (i + 1) ∧
        ∃ E, ((r n ω).finiteRecord (i + 1)).payload i = some E ∧
          E.2 ∈ pinchEvent E.1 (ε : ℝ)}
      | .inr (.inr (h, c, M, ε)) => {ω | (0 < h ∧ 0 < c ∧ c < M ∧ 0 < ε) ∧
        Alive (b n) (r n ω).word ⌈(rt h : ℝ) * F05.peelingTime (P n)⌉₊ ∧
        pre (r n ω).word ⌈(rt h : ℝ) * F05.peelingTime (P n)⌉₊ ∈
          {w | CompactSurvival (rt h) c M (scaledWordPath (P n)
              ((b n).left / P n, (b n).right / P n) w) ∧
            longSwitchString w (ε * F05.peelingTime (P n))}}) (by
    rintro (⟨q, A, ε⟩ | ⟨q₁, q₂, A, ε⟩ | ⟨h, c, M, ε⟩)
    · exact S.np_zero hF hc q A ε
    · exact S.dp_zero hF hc q₁ q₂ A ε
    · exact S.sw_zero h10 h51 h14 h c M ε)
  refine ⟨s, hs, ?_⟩
  filter_upwards [h, S.ae, S.legal h10, S.pe] with ω h1 h2 h3 h4
  refine ⟨fun n => S.one _, S.lim.comp hs.tendsto_atTop, fun n => h2.1 _, h2.2.1, h2.2.2.1,
    fun n => h3 _, fun t ht ε hε => hs.tendsto_atTop.eventually (h2.2.2.2 t ht ε hε), ?_, ?_,
    fun n => h4 _, ?_⟩
  · intro q A ε hA hε
    filter_upwards [h1 (.inl (q, A, ε))] with n hn e1 e2 e3
    exact hn ⟨hA, hε, e1, e2, e3⟩
  · intro q₁ q₂ A ε hA hε
    filter_upwards [h1 (.inr (.inl (q₁, q₂, A, ε)))] with n hn i e1 e2 E e3 e4
    exact hn ⟨hA, hε, i, e1, e2, E, e3, e4⟩
  · intro x c M ε hx hc hM hε
    filter_upwards [h1 (.inr (.inr (x, c, M, ε)))] with n hn e1 e2
    exact hn ⟨⟨hx, hc, hM, hε⟩, e1, e2⟩

end CriticalFK.P187
