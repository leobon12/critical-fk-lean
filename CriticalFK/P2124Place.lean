import CriticalFK.P2124Locate
import CriticalFK.P1693

/-! P2124: entries with a rank, given the key: absent, or at one jump of one sweep (`Located`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal Classical ENNReal
namespace CriticalFK.P2124
open I01 S08 P564 P1153 P1192 P1693

/-- What is read at an entry which is no terminal. -/
def readOf (x : PalmSample) (o : Option (FanCaller (ST1.representative x.2.1.1.1))) : EntryMode × Option ℕ :=
  ((o.map (callerMode x.2.1)).getD freshMode, o.map (·.disk.filling.1))

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ}
  {s : ChartScales}

/-- **Location.** -/
theorem located_of (h : IsBlockExtraction p F L) (hc : c.Separable) (hs : Regular c s) {ss : List ℕ} (hss : ∀ k ∈ ss, IsRank c k) (hne : ss ≠ [])
    {r : ℕ} {R : EntryRead} (hR : ∀ x P m, c.Realized x P m → R x P m = readOf x ((sorted c x P m ss)[r]?.join))
    (hbal : Surely p c bound s fun j z => Bal c ss (p.finite j z.1) (p.scale j) z.2) : ∃ sp, Located p c bound s R sp := by
  by_cases hκ : ∃ κ, AlongKeys p c bound s κ
  swap
  · obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨i, a, u, v, hi, -⟩ := hss k hk
    exact ⟨⟨i, .left, true, 1, 0, 0⟩, one_pos, le_rfl, ⟨a, u, v, hi⟩, fun ε _ κ h => absurd ⟨κ, h⟩ hκ⟩
  obtain ⟨κ₀, hκ₀⟩ := hκ
  let T : ℝ≥0 := ss.toFinset.sup fun k => (s.2.1 k).toNNReal
  obtain ⟨K, κ, δ, J, k, θ, k1, k2, k3, k4, k5, k6, k7⟩ := choose_spot hs hss hne r (T + 1)
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, (tsub_add_cancel_of_le (le_trans le_add_self k1)).symm⟩
  have hT : ∀ k ∈ ss, s.2.1 k + 1 ≤ K' := fun k hk => by
    have h1 : (s.2.1 k).toNNReal ≤ T := Finset.le_sup (f := fun k => (s.2.1 k).toNNReal) (List.mem_toFinset.2 hk)
    have h2 : T + 1 ≤ K' := le_of_add_le_add_right k1
    have h3 := (Real.le_coe_toNNReal (s.2.1 k)).trans (NNReal.coe_le_coe.2 h1)
    have h4 := NNReal.coe_le_coe.2 h2
    push_cast at h4
    linarith
  obtain ⟨hk, hθ⟩ := mem_jumpList.1 (List.mem_of_getElem? k7)
  obtain ⟨i, a, u, v, hi, hik⟩ := hss k hk
  have hg0 : 0 < |G (s.2.2 k) θ| := k2.trans ((k4 k θ).1 hθ).2
  have hθ0 : 0 < θ := pos_iff_ne_zero.2 fun h => by rw [h, G_zero, abs_zero] at hg0; exact lt_irrefl _ hg0
  obtain ⟨U, hU⟩ := (𝓝 s).exists_antitone_basis
  let B : ℕ → ℕ → Ω × MosaicMarks → Prop := fun N j z =>
    (c.Realized (p.finite j z.1) (p.scale j) z.2 ∧ KeyTypical c (p.scale j) (rawChartKey c (p.finite j z.1) (p.scale j) z.2) ∧
      finiteScales c (p.finite j z.1) (p.scale j) z.2 ∈ U N ∧ (N : ℝ) < p.scale j) ∧ Bal c ss (p.finite j z.1) (p.scale j) z.2
  have hB : ∀ N, Surely p c bound s (B N) := fun N => (P2123.surely_near h hc (hU.mem N) N).and hbal
  have hlim : ∀ (Q : ℕ → ℕ) (z : ℕ → Ω × MosaicMarks), (∀ n, B n (Q n) (z n)) →
      Tendsto (fun n => finiteScales c (p.finite (Q n) (z n).1) (p.scale (Q n)) (z n).2) atTop (𝓝 s) := fun Q z hz =>
    hU.tendsto fun n => (hz n).1.2.2.1
  refine ⟨jumpSpot i (s.2.2 k) θ, hg0, ?_, ⟨a, u, v, hi⟩, fun ε hε => surely_of_seq hB fun Q z hQ hz => ?_⟩
  · choose Q hQ z hz using fun N => exists_of_surely h hκ₀ (hB N) N
    have h1 := tendsto_pi_nhds.1 (hlim Q z hz).snd_nhds.snd_nhds k
    exact neg_nonneg.2 (valley_nonpos (h.1.1.1.comp (tendsto_atTop_mono hQ tendsto_id)) h1 _ hθ0)
  · obtain ⟨n, d, j, h1, h2, h3⟩ := (located_seq hss hT k2 k3 k4 k5 k6 k7 hi hik (h.1.1.1.comp (tendsto_atTop_mono hQ tendsto_id))
      (fun n => (hz n).1.1) (fun n => (hz n).2) (hlim Q z hz) hε).exists
    refine ⟨n, ?_⟩
    have h1 : (sorted c (p.finite (Q n) (z n).1) (p.scale (Q n)) (z n).2 ss)[r]? = some (some d) := h1
    have e : R (p.finite (Q n) (z n).1) (p.scale (Q n)) (z n).2 = (callerMode (p.finite (Q n) (z n).1).2.1 d, some j) := by
      rw [hR _ _ _ (hz n).1.1, h1]
      simp only [readOf, Option.join_some, Option.map_some, Option.getD_some, h2]
    rw [e]; exact h3

/-- All entries which are no terminals. -/
theorem place (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) (hs : Regular c s) (b : Option (Fin c.blocks)) (i : ℕ)
    (hT : ¬ P560.TermIndex c b i) (hbal : ∀ ss : List ℕ, (∀ b', b = some b' → ss = (compiledLayout c b').sweeps) →
      Surely p c bound s fun j z => Bal c ss (p.finite j z.1) (p.scale j) z.2) :
    EntryConverges p c bound s (cutRead c b i) ∨ ∃ sp, Located p c bound s (cutRead c b i) sp := by
  have none_ : (∀ x P m, c.Realized x P m → cutEntry c x P m b i = none ∧ cutSign c x P m b i = none) → EntryConverges p c bound s (cutRead c b i) := fun hn => by
    obtain ⟨g, g1, g2⟩ := absent_converges (p := p) (c := c) (bound := bound) (s := s)
    refine ⟨g, g1, fun ε hε K => ((g2 ε hε K).and (surely_real h B)).mono fun j z hz => ?_⟩
    obtain ⟨h1, h2⟩ := hn _ _ _ hz.2.1
    have : cutRead c b i (p.finite j z.1) (p.scale j) z.2 = (freshMode, none) := by
      simp only [cutRead, h1, h2]; rfl
    rw [this]; exact hz.1
  have rank_ : ∀ (ss : List ℕ) (r : ℕ), (∀ b', b = some b' → ss = (compiledLayout c b').sweeps) →
      (∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
        cutEntry c x P m b i = ((ss.flatMap (entries x P c.key.requests m)).mergeSort fun a b => decide (osz a ≥ osz b))[r]?.join ∧
        cutSign c x P m b i = none) → EntryConverges p c bound s (cutRead c b i) ∨ ∃ sp, Located p c bound s (cutRead c b i) sp := fun ss r hb hi => by
    set ss' := ss.filter fun s => decide (IsRank c s) with hss
    have hs' : ∀ s ∈ ss', IsRank c s := fun s hs => by simpa using (List.mem_filter.1 hs).2
    have hsort : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
        cutEntry c x P m b i = (sorted c x P m ss')[r]?.join ∧ cutSign c x P m b i = none := fun x P m hR => by
      have h1 := hi x P m hR
      rw [flatMap_ranks] at h1
      exact h1
    by_cases hne : ss' = []
    · refine .inl (none_ fun x P m hR => ⟨?_, (hsort x P m hR).2⟩)
      rw [(hsort x P m hR).1, hne, sorted, List.flatMap_nil, List.mergeSort_nil]; rfl
    · refine .inr (located_of h hc hs hs' hne (r := r) (fun x P m hR => ?_) ((hbal ss hb).mono fun j z hz k hk => hz k (List.mem_of_mem_filter hk)))
      obtain ⟨h1, h2⟩ := hsort x P m hR
      simp only [cutRead, h1, h2]; rfl
  cases b with
  | some b => exact rank_ _ _ (fun b' hb => by cases hb; rfl) fun x P m hR => block_entry hR b (not_lt.1 hT)
  | none =>
    rcases index_cases c none i hT with ⟨ss, r, hi⟩ | hi
    · exact rank_ ss r (fun b' hb => by cases hb) hi
    · exact .inl (none_ hi)

end CriticalFK.P2124
