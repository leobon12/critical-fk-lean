import CriticalFK.P2124Margin
import CriticalFK.P2124Place
import CriticalFK.P2124Regular
import CriticalFK.P1694Read
import CriticalFK.P967Disks
import CriticalFK.P1192Plan
import MoT.S13T2F

/-! P2124: `P1192.Gap6` and `P1192.Gap7`. The disks of the sweeps of one block, and of one sweep outside of the blocks, ranked by perimeter,
converge at almost every limit scale. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2124
open I01 P564 P1192

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}

/-- **Almost every limit scale is regular.** -/
theorem regular_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h : IsBlockExtraction p F L) (hc : c.Separable) :
    ∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), Regular c s := by
  obtain ⟨R, mR, r1, r2⟩ := P560.reached (.inl h.1) h.2.1.1 h.2.2.2 P967.cut_borel P967.readout_borel h1 h3 (P1691.Gap2_of h1 h3)
    (P1692.Gap3_of h1 h3 P560.Gap1_of_shared) hc
  have r2 := (ae_allCharts p c _).1 r2 bound
  obtain ⟨-, hfinL, -, -⟩ := h.2.2.2.2.2 c bound
  have := P591.cut_standard c
  have i4 : StandardBorelSpace S12.PrimaryInput := inferInstance
  have mt : Measurable fun ω => (p.limit ω).tree := (P560.Kind.basic (.inl h.1)).2.1
  have mF : Measurable (P560.limitTreeCut p L c) := (mt.comp measurable_fst).prodMk (h.2.2.2.2.1 c)
  have mg : Measurable fun v : S12.PrimaryInput × ChartCut c => v.2.1 := measurable_snd.fst
  have hR : ∀ᵐ v ∂(limitChartMeasure p c bound).map (P560.limitTreeCut p L c), v ∈ R := (ae_map_iff mF.aemeasurable mR).2 r2
  have hi := MoT.S13T2.ae_mem_image mg hR
  rw [Measure.map_map mg mF] at hi
  refine hi.mono ?_
  rintro s ⟨v, hv, rfl⟩
  obtain ⟨P, x, m, hr⟩ := r1 v hv
  exact regular_of_run hr

/-- The rings of the sweeps of a block are in the key. -/
theorem bal_block (h : IsBlockExtraction p F L) (hc : c.Separable) (b : Fin c.blocks) :
    Surely p c bound s fun j z => Bal c (compiledLayout c b).sweeps (p.finite j z.1) (p.scale j) z.2 := by
  refine (P2123.surely_near h hc univ_mem 0).mono fun j z hz k hk q hq e he sd runs hst => ?_
  obtain ⟨-, ⟨-, hT⟩, -, -⟩ := hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
  have hw := P1693.word_some (P := p.scale j) hq
  have hlen : n < (actualSweep (p.finite j z.1) (p.scale j) c.key.requests z.2 (compiledLayout c b).sweeps[i]).length := by
    rw [hw, List.length_map]; exact hn
  refine hT b ⟨i, hi⟩ ⟨n, hlen⟩ sd runs ?_
  change ((actualSweep (p.finite j z.1) (p.scale j) c.key.requests z.2 (compiledLayout c b).sweeps[i])[n]'hlen).2.1 = _
  have : (actualSweep (p.finite j z.1) (p.scale j) c.key.requests z.2 (compiledLayout c b).sweeps[i])[n]'hlen = eventDecoration q.events[n] := by
    have h1 := congrArg (·[n]?) hw
    simp only [List.getElem?_map, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hlen, Option.map_some] at h1
    exact Option.some.inj h1
  rw [this]; exact hst

/-- The same from the hypothesis on all sweeps. -/
theorem bal_all {x : PalmSample} {P : ℝ} {m : MosaicMarks} (h : SweepsBalanced c x P m) (ss : List ℕ) : Bal c ss x P m := fun k _ q hq e he sd runs hst => by
  have := List.mem_filter.1 (List.mem_of_getElem? hq)
  exact h q this.1 (by simpa using this.2) e he sd runs hst

/-- The good limit scales. -/
def Good (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) : Set ChartScales :=
  {s | Regular c s ∧ ((∃ κ, AlongKeys p c bound s κ) → Firms p c bound s)}

theorem good_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h : IsBlockExtraction p F L) (hc : c.Separable) :
    ∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), s ∈ Good p c bound :=
  (regular_ae h1 h3 h hc).and (firms_ae h1 h3 h hc)

/-- **`P1192.Gap6`.** -/
theorem Gap6_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1192.Gap6 := by
  intro Ω _ p F L h c hc bound
  refine ⟨Good p c bound, good_ae h1 h3 h hc, fun s hs hst b i hi => ?_⟩
  rcases place (bound := bound) h hc P2123.borel hs.1 (some b) i (not_lt.2 hi) (fun ss hss => by rw [hss b rfl]; exact bal_block h hc b) with hE | ⟨sp, hL⟩
  · exact hE
  · obtain ⟨a, u, v, ha⟩ := hL.sweep
    exact located_converges h hc P2123.borel hs.2 (hst _ a u v ha) hL

/-- **`P1192.Gap7`.** -/
theorem Gap7_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1192.Gap7 := by
  intro Ω _ p F L h c hc bound
  refine ⟨Good p c bound, good_ae h1 h3 h hc, fun s hs hst hb i a u v hi hn => ?_⟩
  have hT : ¬ P560.TermIndex c none i := by
    rintro ⟨-, -, a', t', ht⟩
    have := ht.symm.trans hi
    cases this
  rcases place (bound := bound) h hc P2123.borel hs.1 none i hT (fun ss _ => hb.mono fun j z hz => bal_all hz ss) with hE | ⟨sp, hL⟩
  · exact hE
  · obtain ⟨a, u, v, ha⟩ := hL.sweep
    exact located_converges h hc P2123.borel hs.2 (hst _ a u v ha) hL

end CriticalFK.P2124
#print axioms CriticalFK.P2124.Gap6_of
#print axioms CriticalFK.P2124.Gap7_of
