import CriticalFK.P1345Row
import CriticalFK.P1345PortVals
import CriticalFK.P1345Plan
import CriticalFK.P866Affine
import CriticalFK.P1338Low

/-! P1345: **assembly of `P1345.Gap1`** from the statement `Trichotomy` about the common labels of two ports (P1338). -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 S08 P881 P799 P965 P1645 P1647 P1514

/-- The common labels of a creating port S and of a port T of the request r': none; or only the active slot (0) and the target of a terminal which does not
stand at the start; or more than any number. -/
def Three {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (r' : MosaicRequest) (S T : ℕ → List (ℕ × ℕ)) : Prop :=
  (∀ᶠ j in atTop, ∀ e b, ¬ Common (S j) (T j) e b) ∨
  (∀ᶠ j in atTop, ∀ e b, Common (S j) (T j) e b → b = 0 ∨ ∃ t, t ≠ .start ∧ r' = .terminal r'.address t ∧
    b = sideLen (p.finite j ω) r'.address (stp p ω h m r'.address t j) .left + 1) ∨ Many S T

/-- **What is still open** (P1338): `Three` for all ports of a good sample. -/
def Trichotomy : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks), P1338.Good p ω h m → ∀ (i i' : ℕ) (r r' : MosaicRequest),
    (mosaicRequests h)[i]? = some r → (mosaicRequests h)[i']? = some r' → ∀ k k' : ℕ,
      Three p ω h m r' (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k')

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks}
  {δ : IntVec c.key.schema.chunks} {y : IntVec c.key.schema.first.length}

/-- The places of the second case have bounded values. -/
theorem Three.dich (H : Ctx p c z δ y) {S T : ℕ → List (ℕ × ℕ)} {i' : ℕ} {r' : MosaicRequest} (hi' : (mosaicRequests c.key.requests)[i']? = some r')
    (h : Three p z.1 c.key.requests z.2 r' S T) : Dich p c z δ y r'.address S T := by
  have C := cls H.env.set r'.address
  have zero : Gd p c z δ y r'.address 11 fun _ => 0 := ⟨C.const 0, 0, by norm_num, .const 0⟩
  rcases h with h | h | h
  · exact .inl ⟨[], fun _ h => (List.not_mem_nil h).elim, h.mono fun j hj e b h1 => (hj e b h1).elim⟩
  · by_cases ht : ∃ t, t ≠ .start ∧ r' = .terminal r'.address t
    · obtain ⟨t, h0, h1⟩ := ht
      have hc : IsCut c.key.requests r'.address t := .stop (List.mem_of_getElem? (h1 ▸ hi'))
      obtain ⟨v, v1, v2⟩ := terminal_val H (n := r'.address) (by rw [← h1]; exact hi') h0 .left
      have := abs_le.1 v1
      refine .inl ⟨[fun _ => 0, fun j => sideLen (p.finite j z.1) r'.address (stp p z.1 c.key.requests z.2 r'.address t j) .left + 1], fun g hg => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact zero
        · exact ⟨C.addc (seen_len hc .left) 1, v + 1, by rw [abs_le]; constructor <;> omega, v2.add (.const 1)⟩
      · filter_upwards [h] with j hj e b h2
        rcases hj e b h2 with rfl | ⟨t', -, h3, rfl⟩
        · exact ⟨_, .head _, rfl⟩
        · have h4 := h1.symm.trans h3
          simp only [MosaicRequest.terminal.injEq, true_and] at h4
          subst h4
          exact ⟨_, .tail _ (.head _), by push_cast; rfl⟩
    · refine .inl ⟨[fun _ => 0], fun g hg => by rw [List.mem_singleton.1 hg]; exact zero, h.mono fun j hj e b h2 => ⟨_, .head _, ?_⟩⟩
      rcases hj e b h2 with rfl | ⟨t, h3, h4, -⟩
      · rfl
      · exact (ht ⟨t, h3, h4⟩).elim
  · exact .inr h

/-- **One transport row** at one good sample. -/
theorem row_bounded (H : Ctx p c z δ y) (hδ : UnitPoint c δ)
    (h3 : ∀ (i i' : ℕ) (r r' : MosaicRequest), (mosaicRequests c.key.requests)[i]? = some r → (mosaicRequests c.key.requests)[i']? = some r' → ∀ k k' : ℕ,
      Three p z.1 c.key.requests z.2 r' (fun j => chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i, true, k))
        fun j => chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i', false, k'))
    {q : P866.Row} (hq : q.In c) :
    ∃ n : ℤ, |n| ≤ 140 ∧ VOn p c z δ y (fun j => (chartTransport (p.finite j z.1) (p.scale j) c.key.requests z.2 q.source q.consumer q.rev q.branch).getD 0) n := by
  have ro := H.real.mono fun j hj => P866.row_origin hq hj
  have hr : ∀ᶠ j in atTop, q.rev = transportReversed (chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 q.source)
      (chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 q.consumer) ∧
      q.branch < (transportValues (chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 q.source)
        (chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 q.consumer) q.rev).length := ro.mono fun j ⟨_, _, _, _, h1, h2⟩ => ⟨h1, h2⟩
  obtain ⟨j, ⟨g, -, k1, k2, -, hlt⟩⟩ := ro.exists
  have hs := (P866.port_kind k1).1
  have ht := (P866.port_kind k2).1
  obtain ⟨⟨i, o, k⟩, ⟨i', o', k'⟩, rev, b⟩ := q
  dsimp only at hs ht hr hlt ⊢
  subst hs ht
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt hlt)
  obtain ⟨e, b', ⟨v, h1, h2⟩, -⟩ := mem_values.1 hx
  have get : ∀ {a : ℕ} {o : Bool} {k : ℕ} {w : ℕ × ℕ}, w ∈ chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (a, o, k) →
      ∃ r, (mosaicRequests c.key.requests)[a]? = some r := by
    intro a o k w hw
    cases hr : (mosaicRequests c.key.requests)[a]? with
    | some r => exact ⟨r, rfl⟩
    | none => simp [chartInterface, P865.pieces_get, P865.pieceAt, hr] at hw
  obtain ⟨r, hi⟩ := get h1
  obtain ⟨r', hi'⟩ := get h2
  exact row_core (cls H.env.set r'.address) (port_vals H.env hi hi' k k') (port_cov H hδ hi hi' k k') ((h3 i i' r r' hi hi' k k').dich H hi') hr

/-- **`P1345.Gap1`** from the trichotomy; the bound is 140. -/
theorem Gap1_from (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h3 : Trichotomy) : CriticalFK.P1345.Gap1 := by
  intro Ω _ p hp
  refine ⟨140, fun c hc bound => ?_⟩
  filter_upwards [P1338.good_ae hT hF (.inl hp.1) hp.2 c.key.requests] with z hz hs hW hB δ hδ y hy b q hq hk
  have real : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := Filter.Eventually.mono hs fun j hj => hj.2
  have G := hz (real.mono fun j hj => hj.1)
  have H : Ctx p c z δ y := ⟨G.env, real, hW, hB, hy⟩
  obtain ⟨s, t, rev, r, hk⟩ := hk
  have hin : P866.Row.In ⟨s, t, rev, r⟩ c := ⟨b, by rcases hk with rfl | rfl <;> [exact .inl hq; exact .inr hq]⟩
  obtain ⟨n, hn, e, h1, h2⟩ := row_bounded H hδ (h3 Ω p z.1 c.key.requests z.2 G) hin
  refine ⟨n, by exact_mod_cast hn, e, ?_, h2⟩
  filter_upwards [h1] with j hj
  rw [← hj]
  rcases hk with rfl | rfl <;> rfl

end CriticalFK.P1345
