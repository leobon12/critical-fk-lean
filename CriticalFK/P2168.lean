import CriticalFK.P2168Typical
import CriticalFK.P2168Coin
import CriticalFK.P2126Plan

/-! P2168: `P2126.Gap5`: the coins of the ranked disks are fixed by the key. An entry which is no terminal is absent (false) or stands at one
jump of one sweep (`P2124.located_of`), and then `located_coin` gives its coin. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal Classical ENNReal
namespace CriticalFK.P2168
open I01 S08 P564 P1192 P1693 P2124 P2126

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ}
  {s : ChartScales}

theorem bal_of {x : PalmSample} {P : ℝ} {m : MosaicMarks} (h : SweepsBalanced c x P m) (ss : List ℕ) : Bal c ss x P m := by
  intro k _ q hq e he σ runs hs
  obtain ⟨i, n, y, z, -, -, h1, h2⟩ := piece_rank hq
  exact h q h2 (by rw [h1]; rfl) e he σ runs hs

/-- **The coin of every entry which is no terminal is a constant.** -/
theorem entry_coin (h : IsBlockExtraction p F L) (hc : c.Separable) (hs : Regular c s) (b : Option (Fin c.blocks)) (i : ℕ)
    (hT : ¬ P560.TermIndex c b i) (hbal : Surely p c bound s fun j z => SweepsBalanced c (p.finite j z.1) (p.scale j) z.2) :
    ∃ v, CoinFixed p c bound s (cutRead c b i) v := by
  have none_ : (∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m → cutEntry c x P m b i = none ∧ cutSign c x P m b i = none) →
      ∃ v, CoinFixed p c bound s (cutRead c b i) v := fun hn => by
    refine ⟨some false, (surely_real h P2123.borel).mono fun j z hz => ?_⟩
    obtain ⟨h1, h2⟩ := hn _ _ _ hz.1
    simp only [readCoin, cutRead, h1, h2]; rfl
  rcases index_cases c b i hT with ⟨ss, r, hi⟩ | hi
  swap
  · exact none_ hi
  set ss' := ss.filter fun s => decide (IsRank c s) with hss
  have hs' : ∀ s ∈ ss', IsRank c s := fun s hs => by simpa using (List.mem_filter.1 hs).2
  have hsort : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
      cutEntry c x P m b i = (sorted c x P m ss')[r]?.join ∧ cutSign c x P m b i = none := fun x P m hR => by
    have h1 := hi x P m hR
    rw [flatMap_ranks] at h1
    exact h1
  by_cases hne : ss' = []
  · refine none_ fun x P m hR => ⟨?_, (hsort x P m hR).2⟩
    rw [(hsort x P m hR).1, hne, sorted, List.flatMap_nil, List.mergeSort_nil]; rfl
  · obtain ⟨sp, hL⟩ := located_of h hc hs hs' hne (r := r) (R := cutRead c b i) (fun x P m hR => by
      obtain ⟨h1, h2⟩ := hsort x P m hR
      simp only [cutRead, h1, h2]; rfl) (hbal.mono fun j z hz => bal_of hz ss')
    exact located_coin h hc hs hL hbal

/-- **The task.** -/
theorem Gap5_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) : CriticalFK.P2126.Gap5 := by
  intro Ω _ p F L h c hc bound
  refine ⟨{s | Regular c s}, regular_ae h1 h2 h hc bound, fun s hs hbal => ⟨fun b i hi => ?_, fun i a u v hr _ => ?_⟩⟩
  · exact entry_coin h hc hs (some b) i (not_lt.2 hi) hbal
  · refine entry_coin h hc hs none i ?_ hbal
    rintro ⟨-, -, a', t, h3⟩
    exact absurd (hr.symm.trans h3) (by simp)

end CriticalFK.P2168
#check (CriticalFK.P2168.Gap5_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2126.Gap5)
#print axioms CriticalFK.P2168.Gap5_of
