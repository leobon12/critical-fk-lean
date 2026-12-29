import CriticalFK.P2144Guide
import CriticalFK.P1771
import CriticalFK.P2046Plan

/-! P2144: **`P2046.Gap7`**, guides exist. At almost every sample the finite maps form a run (`P1772.late_run`), its limit trees are `Fair` (`fair_ae`), so every
entry which continues a list has the facts of `P2144Facts`, and a guide can be chosen (`guide_of`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2144
open S08 I01 P1153 P1159 P1163 P1696 P1694 P1624 P1771
open P560 hiding below subtree rekey
open P1691 (side)
open P1697 (Typ)

/-- Entries which are no terminals stand at a node of the limit tree, or are empty. -/
theorem sweep_at {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
    (r : Run c P x m t C) {b i} (hT : ¬ TermIndex c b i) : C.2.2 b i = S12.emptyPrimary ∨ ∃ l, C.2.1 b i = P1693.modeAt (t l) ∧ C.2.2 b i = subtree l t := by
  rcases P1693.index_cases c b i hT with ⟨ss, n, hs⟩ | hs
  swap
  · exact .inl (P1693.entry_none r (.of_forall fun j => (hs _ _ _ (r.real j)).1) (.of_forall fun j => (hs _ _ _ (r.real j)).2)).2
  set ss' := ss.filter fun s => decide (P1693.IsRank c s)
  have hs' : ∀ s ∈ ss', P1693.IsRank c s := fun s hs => by simpa using (List.mem_filter.1 hs).2
  have hsort : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
      cutEntry c x P m b i = (P1693.sorted c x P m ss')[n]?.join ∧ cutSign c x P m b i = none := fun x P m hR => by
    have h1 := hs x P m hR
    rw [P1693.flatMap_ranks] at h1
    exact h1
  by_cases hne : ss' = []
  · exact .inl (P1693.entry_none r (.of_forall fun j => by
      rw [(hsort _ _ _ (r.real j)).1, hne, P1693.sorted, List.flatMap_nil, List.mergeSort_nil]; rfl) (.of_forall fun j => (hsort _ _ _ (r.real j)).2)).2
  · obtain ⟨κ, l, hκ, hl⟩ := P1693.ranks_long r hs' hne n
    exact .inr ⟨l, P1693.entry_at r ((P1693.rank_ev r hs' hκ hl).mono fun j hj => by rw [(hsort _ _ _ (r.real j)).1, hj]; rfl)
      (.of_forall fun j => (hsort _ _ _ (r.real j)).2)⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- **All entries along a run.** -/
theorem entry_facts (T : Typ p ω) (hF : ∀ s, Fair (side (p.limit ω).tree s)) {c : FiniteChartCode} {N : ℕ} {m : MosaicMarks} {C : ChartCut c}
    (r : Run c (fun j => p.scale (j + N)) (fun j => p.finite (j + N) ω) (fun _ => m) (p.limit ω).tree C)
    (K : Known (p.limit ω).tree) (hv : ∀ a, Level (seen ((p.limit ω).tree a))) (b ι) (h0 : (C.2.1 b ι).1 = false) (h1 : C.2.2 b ι [] ≠ .inl ()) :
    Facts (C.2.1 b ι) (C.2.2 b ι) := by
  have hok := entry_ok r K hv b ι
  by_cases hb : TermIndex c b ι
  · obtain ⟨i, e, s, hreq, hread⟩ := read_both (r.real 0) hb
    have hn : e ∈ names c := P1578.names_of (List.mem_of_getElem? hreq) rfl .refl
    obtain ⟨a, v, h2, h3, -⟩ := common r r hn
    have Q : Ctx c _ _ _ _ C i e s a v := ⟨r, K.proper, hreq, h2, h3⟩
    by_cases hf : s = .start ∧ sourceOf ((p.limit ω).tree a) ≠ 0
    · obtain ⟨q1, -⟩ := fresh_entry Q (fun x P m => (hread x P m).1) (fun x P m => (hread x P m).2) hf.1 hf.2
      rw [q1] at h0; cases h0
    · obtain ⟨θ, S⟩ := site_of Q hb (fun x P m => (hread x P m).1) hf
      exact site_facts T (fun a v hv t ht => low K.proper hv t ht) hF S K (hv a) fun x P m => (hread x P m).2
  · rcases sweep_at r hb with h2 | ⟨l, h2, h3⟩
    · rw [h2] at h1; exact absurd rfl h1
    · obtain ⟨u, hu, -⟩ := r.fine.good.node l
      rw [h3] at hok ⊢
      refine subtree_facts r K hF (two_labels T (fun s => (hF s).neat) l) hu ?_ hok h0
      rw [h2, hu] at h0 ⊢
      unfold P1693.modeAt at h0 ⊢
      split_ifs at h0 ⊢
      · rfl
      · cases h0

/-- **Guides exist.** -/
theorem Gap7_of : CriticalFK.P2046.Gap7 := by
  intro hB C e h
  obtain ⟨h1, h3, -⟩ := hB
  have hb := C.blocks
  have hp := P599.marked_of_surface C.kind C.x hb.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨B, -, hg, hB⟩ := P1469.good_set h1 h3 hp
  refine (ae_allCharts C.x.primary C.c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent C.x.primary C.c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable C.x.primary C.c bound j (X.finite j)))
  have hω : ∀ᵐ ω ∂C.x.primary.law, (Known (C.x.primary.limit ω).tree ∧ ∀ a, Level (seen ((C.x.primary.limit ω).tree a))) ∧ Typ C.x.primary ω ∧
      ∀ s, Fair (side (C.x.primary.limit ω).tree s) := by
    filter_upwards [known_ae h1 h3 hp, P964.base_ae X, X.conv, P964.keyed_ae h1 h3 X, fair_ae h1 h3 hp] with ω a1 a2 a3 a4 a5
    exact ⟨a1, ⟨a2, a3, a4⟩, a5⟩
  have hR : ∀ᵐ z ∂limitChartMeasure C.x.primary C.c bound, _ := ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hω)
  filter_upwards [P1469.whole_ae h1 h3 hp C.sep hg hB bound, (ae_allCharts C.x.primary C.c _).1 (P1772.cut_limit h1 h3 hb C.sep) bound, hR, ae_restrict_mem hS]
    with z a1 a2 a3 hz hh
  obtain ⟨w, hw⟩ := a1 hz
  obtain ⟨N, -, r⟩ := P1772.late_run (hw.strong hg X.scale) a2
  exact guide_of h _ hh fun h0 h2 => entry_facts a3.2.1 a3.2.2 r a3.1.1 a3.1.2 (some C.b) e h0 h2

end CriticalFK.P2144
#check (CriticalFK.P2144.Gap7_of : CriticalFK.P2046.Gap7)
#print axioms CriticalFK.P2144.Gap7_of
