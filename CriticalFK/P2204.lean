import CriticalFK.P2204Pack
import CriticalFK.P2205Kinds
import CriticalFK.P2025Plan
import CriticalFK.P1800

/-! P2204: **`P2025.Gap6`**: shape of the branches between two interfaces of a block, at almost every stable chart with a normal code. `rows_iff`: the rows between two interfaces are the numbers of the branches;
`shape_of`: a good sample; `stable_ae`: what holds for all stable codes holds at almost every stable chart. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2204
open I01 S08 S03 P965 P1338 P1624 P2025
open P866 (Steady OnStable)
open P1801 (Plain)

/-- Rows between two interfaces: the direction is that of the transport, and all branches are there. -/
theorem rows_iff {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) {s t : BoundaryPort} {rev : Bool} {k0 : ℕ}
    (h : SlotRowQuery.transport s t rev k0 ∈ c.rows[b]) :
    rev = transportReversed (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) ∧
      ∀ k, SlotRowQuery.transport s t rev k ∈ c.rows[b] ↔ k < (transportValues (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) rev).length := by
  have no : ∀ k, SlotRowQuery.transport s t rev k ∉ (c.groups.getD b.val []).flatMap (pieceRows c.key.requests) := by
    intro k hr
    obtain ⟨j, -, hr⟩ := List.mem_flatMap.1 hr
    unfold pieceRows at hr
    split at hr
    · simp only [List.mem_append] at hr
      rcases hr with (hr | hr) | hr <;> split_ifs at hr <;> simp at hr
    · simp at hr
  have form : ∀ k, SlotRowQuery.transport s t rev k ∈ c.rows[b] ↔ s ∈ (c.groups.getD b.val []).flatMap (piecePorts · true) ∧ t ∈ (c.groups.getD b.val []).flatMap (piecePorts · false) ∧
      rev = transportReversed (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) ∧
        k < (transportValues (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) rev).length := by
    intro k
    rw [rows_eq hx b, List.mem_dedup, List.mem_append, or_iff_right (no k)]
    unfold transportRows
    constructor
    · intro hr
      obtain ⟨s', hs, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨t', ht, hr⟩ := List.mem_flatMap.1 hr
      obtain ⟨k', hk, hr⟩ := List.mem_flatMap.1 hr
      simp only [List.mem_cons, SlotRowQuery.transport.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hr
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
      exact ⟨hs, ht, rfl, List.mem_range.1 hk⟩
    · rintro ⟨hs, ht, e, hk⟩
      rw [e] at hk ⊢
      exact List.mem_flatMap.2 ⟨s, hs, List.mem_flatMap.2 ⟨t, ht, List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_cons_self⟩⟩⟩
  obtain ⟨h1, h2, h3, -⟩ := (form k0).1 h
  exact ⟨h3, fun k => by rw [form]; exact ⟨fun h => h.2.2.2, fun h => ⟨h1, h2, h3, h⟩⟩⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- **One good sample.** -/
theorem shape_of {x : RawSurfaceData Ω} {L : BlockLimits Ω} {c : FiniteChartCode} {b : Fin c.blocks} {s : Ω × MosaicMarks} (G : Good x.primary s.1 c.key.requests s.2)
    (hR : ∀ᶠ j in atTop, c.Realized (x.primary.finite j s.1) (x.primary.scale j) s.2) (hN : P1629.Normal c) (hS : Steady c) (hP : Plain c)
    (hW : ∀ i k i' k' : ℕ, ∀ᶠ j in atTop, P2117.Natural (P2117.way k k') (chartInterface (x.primary.finite j s.1) (x.primary.scale j) c.key.requests s.2 (i, true, k))
      (chartInterface (x.primary.finite j s.1) (x.primary.scale j) c.key.requests s.2 (i', false, k'))) : BranchShape x L c b s := by
  rintro p q rev ⟨k0, hk0⟩
  obtain ⟨j0, hx0⟩ := hR.exists
  obtain ⟨i, -, u, hu, l, -, v, hv, rev', k', h1, -⟩ := row_form hx0 hk0 (.inl ⟨_, _, _, _, rfl⟩)
  simp only [reduceCtorEq, or_false, SlotRowQuery.transport.injEq] at h1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
  obtain ⟨g1, g2⟩ := P2205.row_kinds hx0 hk0
  obtain ⟨r, hi, hr⟩ : ∃ r, (mosaicRequests c.key.requests)[i]? = some r ∧ (r.isSweep = true ∨ r.isChunk = true) := by
    rcases g1 with ⟨r, h, h'⟩ | ⟨r, h, h'⟩
    · exact ⟨r, h, .inl h'⟩
    · exact ⟨r, h, .inr h'⟩
  obtain ⟨r', hl⟩ : ∃ r', (mosaicRequests c.key.requests)[l]? = some r' := by rcases g2 with ⟨r, h, -⟩ | ⟨r, h, -⟩ | ⟨r, h, -⟩ <;> exact ⟨r, h⟩
  have hσ : ∀ᶠ j in atTop, Turned rev (i, true, u) (l, false, v) (chartInterface (x.primary.finite j s.1) (x.primary.scale j) c.key.requests s.2 (i, true, u))
      (chartInterface (x.primary.finite j s.1) (x.primary.scale j) c.key.requests s.2 (l, false, v)) := by
    filter_upwards [hR, hW i u l v] with j hx h
    have := rev_of h
    rw [← (rows_iff hx hk0).1] at this
    exact this
  have H := pack_of G hR hN hS hP hu hv hi hr hl hσ
  obtain ⟨n, a1, a2, a3, a4, a5⟩ := H.shape
  have row : ∀ k, SlotRowQuery.transport (i, true, u) (l, false, v) rev k ∈ c.rows[b] ↔ k < n := by
    obtain ⟨j, hx, hj⟩ := (hR.and a1).exists
    intro k
    rw [(rows_iff hx hk0).2 k, ← hj]
  refine ⟨fun k hk => a2 k ((row k).1 hk), fun k k' hkk _ hk' ω ω' h h' => .inl (a3 k k' hkk ((row k').1 hk') ω ω' h h'), fun w α ω hA => ?_, ?_⟩
  · refine ⟨g1, ?_, ?_⟩
    · rcases g2 with h | h | ⟨r1, h, h'⟩
      · exact .inl h
      · exact .inr h
      · exact (Arc.moves H.scale (F := face x c s (i, true, u)) (G := face x c s (l, false, v)) hA ((jump_dich G h h' v).mono fun j hj a ha => hj a.1 a.2 ha)).elim
    · obtain ⟨k, hk, k1, k2⟩ := a4 w α ω hA
      exact ⟨k, (row k).2 hk, k1, k2⟩
  · rintro k k' ω ω' w hk hk' ⟨-, α, h⟩ ⟨-, α', h'⟩ k1 k2
    exact a5 k k' α ω α' ω' w ((row k).1 hk) ((row k').1 hk') h h' k1 k2

/-- What holds for all stable codes holds at almost every stable chart. -/
theorem stable_ae {Q : FiniteChartCode → Prop} (h : OnStable Q) {p : PrimaryData Ω} (hp : Extraction p) (hm : HasMosaicLimits p) {c : FiniteChartCode} {bound : ℕ}
    (hS : MeasurableSet (stableChartEvent p c bound)) : ∀ᵐ _ ∂limitChartMeasure p c bound, Q c := by
  by_cases hq : Q c
  · exact .of_forall fun _ => hq
  have := P599.marks_sfinite
  have h0 : (p.law.prod mosaicMarkLaw) (stableChartEvent p c bound) = 0 := by
    rw [Measure.measure_prod_null hS]
    filter_upwards [h Ω p hp hm] with ω h1
    refine measure_mono_null ?_ (ae_iff.1 h1)
    intro m hz hc
    have hz : ∀ᶠ j in atTop, (ω, m) ∈ finiteChartEvent p c bound j := hz
    exact hq (hc c (hz.mono fun j hj => hj.2))
  rw [limitChartMeasure, Measure.restrict_eq_zero.2 h0, ae_zero]
  exact Filter.eventually_bot

/-- **`P2025.Gap6`: the shape of the branches.** -/
theorem Gap6_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2025.Gap6 := by
  intro κ Ω _ x T F L hb c _ _
  have hp := P599.marked_of_surface κ x hb.1
  have X := (P1468.kind_ae hT hF hp).1
  have hE := P1469.extraction_of hp
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (X.finite j)))
  have hQ : OnStable fun c => P1629.Normal c → Steady c ∧ Plain c := by
    intro Ω _ p hp hm
    filter_upwards [P1800.Gap4_of hT hF Ω p hp hm, P1801.plain_ae hT hF Ω p hp hm] with ω a1 a2
    filter_upwards [a1, a2] with m b1 b2 c hc hN
    exact ⟨b1 c hc hN, (b2 c hc hN (b1 c hc hN)).1⟩
  filter_upwards [stable_ae hQ hE.1 hE.2 hS, ae_restrict_of_ae (P1338.good_ae hT hF hE.1 hE.2 c.key.requests), ae_restrict_of_ae (P2117.natural_ae hT hF hE.1 hE.2 c.key.requests), ae_restrict_mem hS]
    with z a1 a2 a3 hz b hN
  have hR : ∀ᶠ j in atTop, c.Realized (x.primary.finite j z.1) (x.primary.scale j) z.2 :=
    (show ∀ᶠ j in atTop, z ∈ finiteChartEvent x.primary c bound j from hz).mono fun j hj => hj.2
  have hA : eventuallyAdmissible x.primary z.1 c.key.requests z.2 := hR.mono fun j hj => hj.1
  exact shape_of (a2 hA) hR hN (a1 hN).1 (a1 hN).2 (a3 hA)

end CriticalFK.P2204
#print axioms CriticalFK.P2204.Gap6_of
