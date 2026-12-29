import CriticalFK.P187State
import CriticalFK.P187Words
import CriticalFK.P187Survive

/-! Good samples: a deterministic list of properties, stable under subsequences, which
gives the hypotheses of the common-state comparison at every horizon. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P187
open S08 S09 P165

/-- Time of a rational number. -/
abbrev rt (q : ℚ) : ℝ≥0 := Real.toNNReal q

structure Good {D : Type} (P : ℕ → ℝ) (b : ℕ → SideLengths) (r : ℕ → OccurrenceReadout)
    (β : S07.Branch D) : Prop where
  one : ∀ n, 1 < P n
  lim : Tendsto P atTop atTop
  hr : ∀ n, IncidenceReadout (b n) (r n)
  hb : LabelInput β
  hpol : S07.Polarity (S07.branchPath β)
  legal : ∀ n, Legal (b n) (r n).word
  conv : PreterminalJ1 (fun n => sequencePath (P n) (b n) (r n).word) (S07.branchPath β)
  np : ∀ q A ε : ℚ, 0 < A → 0 < ε → ∀ᶠ n in atTop, Alive (b n) (r n).word (count (P n) (rt q)) →
    A * P n ≤ (((r n).frontier (count (P n) (rt q))).1 : ℝ) →
    ((r n).frontier (count (P n) (rt q))).2 ∉ pinchEvent _ (ε : ℝ)
  dp : ∀ q₁ q₂ A ε : ℚ, 0 < A → 0 < ε → ∀ᶠ n in atTop, ∀ i,
    FirstBig (r n).word (count (P n) (rt q₁)) (count (P n) (rt q₂)) (A * P n) i →
    Alive (b n) (r n).word (i + 1) →
    ∀ E, ((r n).finiteRecord (i + 1)).payload i = some E → E.2 ∉ pinchEvent E.1 (ε : ℝ)
  pe : ∀ n i s j, Alive (b n) (r n).word (i + 1) → (r n).word i = some (.bridge s j) →
    ∃ E : S03.Disk j, ((r n).finiteRecord (i + 1)).payload i = some ⟨j, E⟩
  sw : ∀ h c M ε : ℚ, 0 < h → 0 < c → c < M → 0 < ε → ∀ᶠ n in atTop,
    Alive (b n) (r n).word ⌈(rt h : ℝ) * F05.peelingTime (P n)⌉₊ →
    ¬ (CompactSurvival (rt h) c M (scaledWordPath (P n) ((b n).left / P n, (b n).right / P n)
        (pre (r n).word ⌈(rt h : ℝ) * F05.peelingTime (P n)⌉₊)) ∧
      longSwitchString (pre (r n).word ⌈(rt h : ℝ) * F05.peelingTime (P n)⌉₊)
        (ε * F05.peelingTime (P n)))

variable {P : ℕ → ℝ} {b : ℕ → SideLengths} {D : Type} {β : S07.Branch D}
  {r : ℕ → OccurrenceReadout}

lemma Good.comp (G : Good P b r β) {k : ℕ → ℕ} (hk : StrictMono k) :
    Good (P ∘ k) (b ∘ k) (r ∘ k) β where
  one _ := G.one _
  lim := G.lim.comp hk.tendsto_atTop
  hr _ := G.hr _
  hb := G.hb
  hpol := G.hpol
  legal _ := G.legal _
  conv h hh ε hε := hk.tendsto_atTop.eventually (G.conv h hh ε hε)
  np q A ε h1 h2 := hk.tendsto_atTop.eventually (G.np q A ε h1 h2)
  dp q₁ q₂ A ε h1 h2 := hk.tendsto_atTop.eventually (G.dp q₁ q₂ A ε h1 h2)
  pe _ := G.pe _
  sw h c M ε h1 h2 h3 h4 := hk.tendsto_atTop.eventually (G.sw h c M ε h1 h2 h3 h4)

/-- One sequence of time changes for all precisions. -/
lemma exists_time_change {H : ℝ≥0} (G : Good P b r β) (hH : (H : ℝ≥0∞) < (S07.branchPath β).1) :
    ∃ l : ℕ → ℝ≥0 ≃o ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (∀ t ≤ H, |(l n t : ℝ) - t| < ε) ∧
      ∀ t ≤ H, dist (vectorEval (sequencePath (P n) (b n) (r n).word) (l n t))
        ((S07.branchPath β).2.val t) < ε := by
  let Φ : ℕ → ℕ → (ℝ≥0 ≃o ℝ≥0) → Prop := fun k n l =>
    (∀ t ≤ H, |(l t : ℝ) - t| < 1 / ((k : ℝ) + 1)) ∧
      ∀ t ≤ H, dist (vectorEval (sequencePath (P n) (b n) (r n).word) (l t))
        ((S07.branchPath β).2.val t) < 1 / ((k : ℝ) + 1)
  let K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => ∃ l, Φ k n l) n
  refine ⟨fun n => if h : ∃ l, Φ (K n) n l then h.choose else OrderIso.refl _, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [G.conv H hH (1 / ((k : ℝ) + 1)) (by positivity), eventually_ge_atTop k]
    with n h1 h2
  have h3 : ∃ l, Φ (K n) n l := Nat.findGreatest_spec (P := fun k => ∃ l, Φ k n l) h2 h1
  have h4 : k ≤ K n := Nat.le_findGreatest h2 h1
  have h5 : 1 / ((K n : ℝ) + 1) < ε := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h4)) hk
  simp only [h3, dite_true]
  exact ⟨fun t ht => (h3.choose_spec.1 t ht).trans h5, fun t ht => (h3.choose_spec.2 t ht).trans h5⟩

lemma pinch_mono {p : ℕ} {ε ε' : ℝ} (h : ε ≤ ε') : pinchEvent p ε' ⊆ pinchEvent p ε :=
  fun _ hD => le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) hD

lemma count_le_ceil {P : ℝ} (hP : 1 < P) (h : ℝ≥0) :
    count P h ≤ ⌈(h : ℝ) * F05.peelingTime P⌉₊ ∧
      ⌈(h : ℝ) * F05.peelingTime P⌉₊ ≤ count P h + 1 := by
  have hp := time_pos hP
  have e1 := (le_count hP).1 (le_refl (count P h))
  have e2 : ¬ count P h + 1 ≤ count P h := by omega
  rw [← NNReal.coe_le_coe, coe_tm hP, div_le_iff₀ hp] at e1
  rw [le_count hP, not_le, ← NNReal.coe_lt_coe, coe_tm hP, lt_div_iff₀ hp] at e2
  exact ⟨by exact_mod_cast e1.trans (Nat.le_ceil _), Nat.ceil_le.2 e2.le⟩

lemma Frame.mono {U : Ultrafilter ℕ} {w : ℕ → PeelingSequence} {v : S07.CornerPath} {H H₁ : ℝ≥0}
    {l : ℕ → ℝ≥0 ≃o ℝ≥0} (F : Frame U P b w v H₁ l) (h : H ≤ H₁) : Frame U P b w v H l where
  reg := F.reg
  one := F.one
  lim := F.lim
  life := lt_of_le_of_lt (by exact_mod_cast h) F.life
  near ε hε := (F.near ε hε).mono fun _ hn =>
    ⟨fun t ht => hn.1 t (ht.trans h), fun t ht => hn.2 t (ht.trans h)⟩

/-- Completed switches are short on a good sample. -/
lemma Good.short (G : Good P b r β) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {H H₁ : ℝ≥0} {l : ℕ → ℝ≥0 ≃o ℝ≥0} (F : FR U P b r β H₁ l) (h1 : H < H₁)
    (hal : ∀ H' < H₁, ∀ᶠ n in U, ∀ i, clock (l n) (P n) i ≤ H' → Alive (b n) (r n).word i) :
    Short U P b (fun n => (r n).word) H l := by
  intro ε hε
  obtain ⟨h, -, hh, hh1⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 h1
  obtain ⟨H₂, h2, h3⟩ := exists_between hh1
  obtain ⟨c₀, M₀, hc₀, hB⟩ := bounds F.reg F.life
  obtain ⟨c, c1, c2⟩ := exists_rat_btwn (half_pos hc₀)
  obtain ⟨M, m1, -⟩ := exists_rat_btwn (lt_add_one (max (M₀ + c₀ / 2) c))
  obtain ⟨ε', e1, e2⟩ := exists_rat_btwn hε
  have h0 : (0 : ℚ) < h := by
    have := zero_le.trans_lt hh
    rw [Real.toNNReal_pos] at this; exact_mod_cast this
  have hcM : c < M := by exact_mod_cast (le_max_right _ _).trans_lt m1
  obtain ⟨p, hat⟩ := at_rat F hh1
  have hnext := next_time F hat.1 hat.2.1
  filter_upwards [hU (G.sw h c M ε' h0 (by exact_mod_cast c1) hcM (by exact_mod_cast e1)),
    hal H₂ h3, F.state_value (half_pos hc₀), hat.2.1.eventually (gt_mem_nhds h2),
    hat.2.1.eventually (lt_mem_nhds hh), hnext.eventually (gt_mem_nhds h2)]
    with n g1 g2 g3 g4 g5 g6 s₀ s₁ e hs hch
  have hN := count_le_ceil (F.one n) (rt h)
  have hp := time_pos (F.one n)
  have hs1 : s₁ ≤ count (P n) (rt h) := by
    by_contra hcon
    exact absurd ((g5.trans_le (clock_mono (not_le.1 hcon).le)).trans_le hs) (lt_irrefl _)
  rw [div_lt_iff₀ hp]
  by_contra hcon
  refine g1 (g2 _ ((clock_mono hN.2).trans g6.le)) ⟨?_, ?_⟩
  · refine compact_of_bounds (F.one n) (b n) (r n).word hN.1 fun a m hm => ?_
    have hm' : clock (l n) (P n) m ≤ H₁ := ((clock_mono hm).trans g4.le).trans h3.le
    have f1 := abs_lt.1 (g3 m hm' a)
    have f2 := hB _ hm' (cs a)
    have f3 : M₀ + c₀ / 2 < M := (le_max_left _ _).trans_lt m1
    constructor <;> linarith [f1.1, f1.2, f2.1, f2.2]
  · refine long_of_chain (hs1.trans hN.1) hch (mul_pos e1 hp) ?_
    exact (mul_le_mul_of_nonneg_right e2.le hp.le).trans (not_lt.1 hcon)

/-- A good sample gives the hypotheses along every ultrafilter at every horizon. -/
theorem Good.hyp (G : Good P b r β) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {H : ℝ≥0}
    (hH : (H : ℝ≥0∞) < (S07.branchPath β).1) : ∃ l, Hyp U P b r β H l := by
  obtain ⟨H₁, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hH
  have h1 : H < H₁ := by exact_mod_cast h1
  obtain ⟨l, hl⟩ := exists_time_change G h2
  have F : FR U P b r β H₁ l := ⟨G.hb.1, G.one, G.lim.mono_left hU, h2, fun ε hε => hU (hl ε hε)⟩
  have hal := fun H' (h : H' < H₁) => survive F G.hb G.hpol G.legal h
  have F' := F.mono h1.le
  refine ⟨l, F', G.hb, G.hr, G.short hU F h1 hal, fun H' h => hal H' (h.trans h1), ?_, ?_, G.pe⟩
  · intro q hq ε hε
    obtain ⟨ε', e1, e2⟩ := exists_rat_btwn hε
    obtain ⟨p, hat⟩ := at_rat F' hq
    have hpos := state_pos F' hat .left
    obtain ⟨A, a1, a2⟩ := exists_rat_btwn hpos
    filter_upwards [hU (G.np q A ε' (by exact_mod_cast a1) (by exact_mod_cast e1)), hal H h1,
      hat.2.1.eventually (gt_mem_nhds hq), (F'.at_limit hat .left).eventually (lt_mem_nhds a2)]
      with n g1 g2 g3 g4
    have hal := g2 _ g3.le
    refine fun h => g1 hal ?_ (pinch_mono e2.le h)
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hal
    rw [((G.hr n).1 _ c hc).1]
    rw [sd, lt_div_iff₀ (zero_lt_one.trans (G.one n)), ← ht_eq hc] at g4
    refine g4.le.trans ?_
    simp only [SideLengths.get, SideLengths.perimeter]
    push_cast
    have : (0 : ℝ) ≤ c.right := Nat.cast_nonneg _
    linarith
  · intro q₁ q₂ A hA ε hε
    obtain ⟨ε', e1, e2⟩ := exists_rat_btwn hε
    filter_upwards [hU (G.dp q₁ q₂ A ε' hA (by exact_mod_cast e1))] with n g i hi hal E hE h
    exact g i hi hal E hE (pinch_mono e2.le h)

end CriticalFK.P187
