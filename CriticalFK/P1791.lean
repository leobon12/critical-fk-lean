import CriticalFK.P1791Defs
import CriticalFK.P1791Marks
import CriticalFK.P1697Labels
import CriticalFK.P1693Mode

/-! P1791: the source of a named caller whose route is known: `P1695.Gap5` for trees whose sources are at most 1. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1791
open I01 S08 P1153 P1159 P1163 P560 P594 P1697
open P1696 (V V_le along piece)

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {e a : S12.Address}

theorem source_fin {x : PalmSample} {P U : ℝ} {d} (h : finiteCaller x a = some d) :
    sourceOf (finitePrimary x P U a) = if d.fresh = true ∧ 0 < d.disk.filling.1 then sourceSeed x.2.1.2 d.disk.key else 0 := by
  simp only [sourceOf, finitePrimary, h, callerNode, Sum.elim_inr]

/-- A caller which is not fresh has the source 0. -/
theorem stale_source (h : Run c P x m t C) (hf : ∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a)
    (hs : ∀ᶠ n in atTop, ∀ d, mosaicCaller (x n) e = some d → ¬ d.fresh = true) : sourceOf (t a) = 0 := by
  refine tendsto_nhds_unique (source_lim h a) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hf, hs, caller_ev h a] with n h1 h2 ⟨d, h3, _⟩
  exact ((source_fin h3).trans (ite_eq_right fun h4 => h2 d (h1.trans h3) h4.1)).symm

/-- A fresh caller: its source is positive, and it is known up to an integer from the axis A of its mark. -/
theorem fresh_source (h : Run c P x m t C) (hf : ∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a)
    (hs : ∀ᶠ n in atTop, ∀ d, mosaicCaller (x n) e = some d → d.fresh = true) {i : ℕ}
    (hi : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks) (d), mosaicCaller x e = some d → (finiteScales c x P m).1 i = (d.sourceIndex : ℝ) / P) :
    0 < sourceOf (t a) ∧ ∃ k : ℤ, C.1.1 i - sourceOf (t a) * perimOf (t a) = k * perimOf (t a) := by
  obtain ⟨δ, hδ, hgap⟩ := h.seeds a
  have hA : Tendsto (fun n => (finiteScales c (x n) (P n) (m n)).1 i) atTop (𝓝 (C.1.1 i)) := tendsto_pi_nhds.1 h.cut.fst_nhds.fst_nhds i
  constructor
  · refine hδ.trans_le (ge_of_tendsto (source_lim h a) ?_)
    filter_upwards [hf, hs, hgap, caller_ev h a] with n h1 h2 h3 ⟨d, h4, h5, _⟩
    have h6 := h2 d (h1.trans h4)
    exact (h3 d h4 h6).trans_eq ((source_fin h4).trans (ite_eq_left ⟨h6, h5⟩)).symm
  · have hp := P1693.per_ev h.fine.good h.seq (fun j => (h.place j).some) a
    refine whole (hA.sub ((source_lim h a).mul hp)) hp (P1693.per_pos h.fine.good a) (scale_zero h 1) ?_
    filter_upwards [hf, hgap, caller_ev h a] with n h1 h3 ⟨d, h4, h5, _⟩
    have h0 : 0 < P n := one_pos.trans (h.big n)
    obtain ⟨z, hz⟩ := source_place (P := P n) (U := pairAreaUnit (P n)) (h1.trans h4) h4 h5 fun hd => hδ.le.trans (h3 d h4 hd)
    refine ⟨z, ?_⟩
    have e1 : (P1693.osz (finiteCaller (x n) a) : ℝ) = d.disk.filling.1 := by simp [P1693.osz, h4]
    rw [hi _ _ _ d (h1.trans h4), e1, show (d.sourceIndex : ℝ) / P n - sourceOf (fin P x n a) * (d.disk.filling.1 / P n) - z * (d.disk.filling.1 / P n) =
      (d.sourceIndex - sourceOf (fin P x n a) * d.disk.filling.1 - z * d.disk.filling.1) / P n by ring, abs_div, abs_of_pos h0]
    exact div_le_div_of_nonneg_right hz h0.le

/-- **A caller which is stopped at its start** has the source of the entry of the terminal. -/
theorem start_source (h : Run c P x m t C) (hf : ∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a)
    {i : ℕ} {b ι} (hb : TermIndex c b ι) (hent : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks),
      cutEntry c x P m b ι = terminalEntry x (piece c x P m i (.terminal e .start))) : sourceOf (t a) = sourceOf (C.2.2 b ι []) := by
  have hc : Continuous fun T : S12.PrimaryInput => sourceOf (T []) := P1693.source_continuous.comp (continuous_apply _)
  refine tendsto_nhds_unique ((source_lim h a).mono_left V_le) (((hc.tendsto _).comp (P1696.entry_lim h b ι)).congr' ?_)
  obtain ⟨δ, hδ, hl⟩ := h.long
  filter_upwards [along hl, along hf, along (caller_ev h a)] with n h3 h4 ⟨d, h5, h6, _⟩
  obtain ⟨d', h7, -⟩ := P1696.entry_long (h.big n) hδ (h3.2 b ι hb)
  simp only [Function.comp, h7, Option.map_some, Option.getD_some]
  rw [source_fin h5]
  rw [hent] at h7
  change sourceOf (.inr (callerNode (x n).2.1 d' _ _ _)) = _
  simp only [sourceOf, Sum.elim_inr, callerNode]
  unfold terminalEntry at h7
  obtain ⟨d'', q1, h7⟩ := Option.bind_eq_some_iff.1 h7
  obtain ⟨D, -, h7⟩ := Option.bind_eq_some_iff.1 h7
  have q1 : mosaicCaller (x n) e = some d'' := q1
  cases (h4.trans h5).symm.trans q1
  split_ifs at h7 with h8
  · cases h7; rfl
  · cases h7
    have h9 : ¬ d.fresh = true := fun h => h8 ⟨rfl, h⟩
    simp [h9]

/-- **`P1695.Gap5` for trees whose sources are at most 1.** The chain of the run is not used. -/
theorem Gap5Repaired_of : Gap5Repaired := by
  intro h1 _ c e P x m t t' P' x' m' C a a' v v' hsh hsh' S S' hpath
  have h := S.run.run
  have h' := S'.run.run
  have ev : v.2.2.2.1 = sourceOf (t a) := by rw [S.node]; rfl
  have ev' : v'.2.2.2.1 = sourceOf (t' a') := by rw [S'.node]; rfl
  rw [ev, ev']
  rcases explored_cases h h1.1 S.mem S.spot with he | ⟨i, hi⟩
  swap
  · obtain ⟨b, ι, hb, hent⟩ := P1696.term_spot (h.real 0) hi
    rw [start_source h S.spot hb hent, start_source h' S'.spot hb hent]
  have fresh : ∀ {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks}, (∀ n, c.Realized (x n) (P n) (m n)) →
      ∀ n d, mosaicCaller (x n) e = some d → (d.fresh = true ↔ (e, 0) ∈ c.key.marks) := fun hR n d hd =>
    fresh_iff_mark (hR n) he hd fun r hr => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
      exact P1159.caller_at hR hi n
  by_cases hm : (e, 0) ∈ c.key.marks
  · obtain ⟨i, hi⟩ := mark_axis hm
    obtain ⟨p0, k, hk⟩ := fresh_source h S.spot (.of_forall fun n d hd => (fresh h.real n d hd).2 hm) hi
    obtain ⟨p0', k', hk'⟩ := fresh_source h' S'.spot (.of_forall fun n d hd => (fresh h'.real n d hd).2 hm) hi
    have hT := P1693.per_pos h'.fine.good a'
    have hper : perimOf (t a) = perimOf (t' a') := by
      have e1 : perimOf (t a) = path v 0 0 + path v 0 1 := by rw [S.node]; rfl
      have e2 : perimOf (t' a') = path v' 0 0 + path v' 0 1 := by rw [S'.node]; rfl
      rw [e1, e2, hpath]
    rw [hper] at hk
    have h2 : sourceOf (t a) - sourceOf (t' a') = ((k' - k : ℤ) : ℝ) := by
      push_cast
      exact mul_right_cancel₀ hT.ne' (by linarith)
    have h3 := hsh a
    have h4 := hsh' a'
    have h5 : k' - k < 1 := by exact_mod_cast (show ((k' - k : ℤ) : ℝ) < 1 by linarith)
    have h6 : -1 < k' - k := by exact_mod_cast (show (-1 : ℝ) < ((k' - k : ℤ) : ℝ) by linarith)
    rw [show k' - k = 0 by omega, Int.cast_zero] at h2
    linarith
  · rw [stale_source h S.spot (.of_forall fun n d hd hf => hm ((fresh h.real n d hd).1 hf)),
      stale_source h' S'.spot (.of_forall fun n d hd hf => hm ((fresh h'.real n d hd).1 hf))]

end CriticalFK.P1791
#print axioms CriticalFK.P1791.Gap5Repaired_of
