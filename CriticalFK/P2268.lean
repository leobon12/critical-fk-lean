import CriticalFK.P2268Rule
import CriticalFK.P2205Plan

/-! P2268: **`P2205.Gap1`: a label which a passage or a terminal sees alone is its active slot.** It has the number 0; if the other list exists, it goes on along the source from this slot.
Near the active slot a source lies along one side only (`P2268See`, `P2268Root`), both lists contain the active slot (`P2268Eat`), and a branch which does not end with an arc is the slot 0 (`P2268List`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2268
open I01 S08 P799 P965 P1645 P872 P1647 P2264 P1624 P2025

/-- A row at one size. -/
theorem row_late {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) {i u l v : ℕ} {rev : Bool} {k : ℕ}
    (hr : SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b]) :
    transportReversed (chartInterface x P c.key.requests m (i,true,u)) (chartInterface x P c.key.requests m (l,false,v)) = rev ∧
      k < (transportValues (chartInterface x P c.key.requests m (i,true,u)) (chartInterface x P c.key.requests m (l,false,v)) rev).length := by
  rw [rows_eq hx b, List.mem_dedup, List.mem_append] at hr
  rcases hr with hr | hr
  · exfalso
    obtain ⟨j, -, hr⟩ := List.mem_flatMap.1 hr
    unfold pieceRows at hr
    split at hr
    · simp only [List.mem_append] at hr
      rcases hr with (hr | hr) | hr <;> split_ifs at hr <;> simp at hr
    · simp at hr
  obtain ⟨p, -, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨q, -, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨k', hk, hr⟩ := List.mem_flatMap.1 hr
  simp only [List.mem_cons, SlotRowQuery.transport.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hr
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
  exact ⟨rfl, List.mem_range.1 hk⟩

/-- **`P2205.Gap1`.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2205.Gap1 := by
  intro κ Ω _ x T F L hb c hc hR
  have hp := P599.marked_of_surface κ x hb.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨he, hm⟩ := P1469.extraction_of hp
  have real : ∀ᵐ z ∂allChartMeasure x.primary c, ∀ᶠ j in atTop, c.Realized (x.primary.finite j z.1) (x.primary.scale j) z.2 := by
    refine (ae_allCharts x.primary c _).2 fun bound => ?_
    have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
      (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (X.finite j)))
    filter_upwards [ae_restrict_mem hS] with z hz
    exact Eventually.mono hz fun j hj => hj.2
  filter_upwards [real, P2205.kinds_ae h1 h3 κ Ω x T F L hb c hc hR, ae_restrict_of_ae (P2264.sure_ae h1 h3 he hm c.key.requests),
    ae_restrict_of_ae (P1644.set3_ae h1 h3 he hm)] with z a1 a2 a3 a4 b i u l v rev k ω δ hk kl hω hδ hn
  have Z := a3 (a1.mono fun j hj => hj.1)
  obtain ⟨hu, hv⟩ : u < 2 ∧ v < 2 := by
    obtain ⟨j, hj⟩ := a1.exists
    obtain ⟨i₁, -, u₁, hu₁, l₁, -, v₁, hv₁, rev₁, k₁, h, -⟩ := P2025.row_form hj hk (.inl ⟨_, _, _, _, rfl⟩)
    simp only [SlotRowQuery.transport.injEq, Prod.mk.injEq, true_and, reduceCtorEq, or_false] at h
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, -, -⟩ := h
    exact ⟨hu₁, hv₁⟩
  obtain ⟨r, hi, ki⟩ : ∃ r, (mosaicRequests c.key.requests)[i]? = some r ∧ (r.isSweep = true ∨ r.isChunk = true) := by
    rcases (a2 b i u l v rev k hk).1 with ⟨r, hr, h⟩ | ⟨r, hr, h⟩
    exacts [⟨r, hr, .inl h⟩, ⟨r, hr, .inr h⟩]
  obtain ⟨r', hl, kl⟩ : ∃ r', (mosaicRequests c.key.requests)[l]? = some r' ∧ (r'.isSweep = true ∨ ∃ a t, r' = .terminal a t) := by
    rcases kl with ⟨r, hr, h⟩ | ⟨r, hr, h⟩
    exacts [⟨r, hr, .inl h⟩, ⟨r, hr, .inr h⟩]
  have rows := a1.mono fun j hj => row_late hj hk
  obtain ⟨q1, q2⟩ := lead_core X.scale (source_cons Z a4 hl kl hi ki hu) (fun v hv => (pair_of Z a4 hl kl hi ki hu hv).sort) hv (pair_of Z a4 hl kl hi ki hu hv) (σ := rev) (k := k)
    (rows.mono fun j hj => hj.2) (rows.mono fun j hj => hj.1) hω hδ fun h => hn ⟨hω, h⟩
  refine ⟨q1, q2.imp id fun ⟨w0, e⟩ => ⟨w0, ?_⟩⟩
  rintro ω' ⟨rev', v', α, β, ⟨-, h2, h8, -, h5, -⟩, -, -, -⟩
  have h6 : P2025.lower rev' v' α β < P2025.lower rev' v' β α := by cases rev' <;> simp only [P2025.lower, Bool.false_eq_true, ite_true, ite_false] <;> linarith
  set A := P2025.lower rev' v' α β
  set B := P2025.lower rev' v' β α
  have h7 : 0 < (B - A) / 3 := by linarith
  obtain ⟨j, b1, b2, b3⟩ := ((h5 (A + (B - A) / 3) (A + 2 * ((B - A) / 3)) (by linarith) (by linarith) (by linarith)).and (e.and ((X.scale.const_mul_atTop h7).eventually_ge_atTop 1))).exists
  have p0 : 0 < x.primary.scale j := by by_contra h; nlinarith
  have f0 : 0 ≤ (A + (B - A) / 3) * x.primary.scale j := by positivity
  obtain ⟨a, ha, -⟩ := b1 ⌈(A + (B - A) / 3) * x.primary.scale j⌉₊ (Nat.le_ceil _) (by have := (Nat.ceil_lt_add_one f0).le; linarith)
  unfold face at ha
  rw [b2] at ha; cases ha

end CriticalFK.P2268
#check (CriticalFK.P2268.Gap1_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2205.Gap1)
#print axioms CriticalFK.P2268.Gap1_of
