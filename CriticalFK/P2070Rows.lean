import CriticalFK.P2070Atoms

/-! P2070: all rows have one expression for both codes (`rows_twin`), from the ledger and the three steps of the way of a slot: source to first rim, rim to rim, rim to consumer. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 P866
open P1995 (SameForm SameRequest)

/-- **From the source to the first rim**: `P1629.Gap8` for two codes. -/
def SourceTwin (c c' : FiniteChartCode) : Prop :=
  ∀ q : Row, q.In c → ∀ a a', Mate c c' a a' → a <+: q.address c → OnRim c q a → (∀ b, b <+: a → b ≠ a → OffRim c q b) →
    TwinOn c c' (fun x P m => rimPos x a (slot c q x P m) - sourcePos c q x P m) fun x P m => rimPos x a' (slot c' q x P m) - sourcePos c' q x P m

/-- **From rim to rim**: `P1629.Gap9` for two codes. -/
def StepTwin (c c' : FiniteChartCode) : Prop :=
  ∀ q : Row, q.In c → ∀ a n a' n', Mate c c' (a ++ [n]) (a' ++ [n']) → a ++ [n] <+: q.address c → OnRim c q a → OnRim c q (a ++ [n]) →
    TwinOn c c' (fun x P m => rimPos x (a ++ [n]) (slot c q x P m) - rimPos x a (slot c q x P m))
      fun x P m => rimPos x (a' ++ [n']) (slot c' q x P m) - rimPos x a' (slot c' q x P m)

/-- **The consumer**: `P1629.Gap10` for two codes. -/
def ConsumerTwin (c c' : FiniteChartCode) : Prop :=
  ∀ q : Row, q.In c →
    (OnRim c q (q.address c) → TwinOn c c' (fun x P m => consumerPos c q x P m - rimPos x (q.address c) (slot c q x P m))
      fun x P m => consumerPos c' q x P m - rimPos x (q.address c') (slot c' q x P m)) ∧
    ((∀ a, a <+: q.address c → OffRim c q a) → TwinOn c c' (fun x P m => consumerPos c q x P m - sourcePos c q x P m)
      fun x P m => consumerPos c' q x P m - sourcePos c' q x P m)

variable {c c' : FiniteChartCode}

theorem consumer_lt {q : Row} (hq : q.In c) {x P m} (hx : c.Realized x P m) : q.consumer.1 < (reqs c).length :=
  P1801.port_lt (P1801.mem_comm.1 (wit_mem hq hx)).2.1

/-- `P866.telescope` for two codes. -/
theorem telescope2 (hf : SameForm (reqs c) (reqs c')) {q : Row} (hq : q.In c) (h2 : StepTwin c c') (hon : ∀ a n, a ++ [n] <+: q.address c → OnRim c q a → OnRim c q (a ++ [n])) (a₀ : S12.Address)
    (h0 : OnRim c q a₀) (A : S12.Address) (hA : Mate c c' (q.address c) A)
    (h0' : ∀ a', Mate c c' a₀ a' → TwinOn c c' (fun x P m => rimPos x a₀ (slot c q x P m) - sourcePos c q x P m) fun x P m => rimPos x a' (slot c' q x P m) - sourcePos c' q x P m) :
    ∀ d : List ℕ, a₀ ++ d <+: q.address c → OnRim c q (a₀ ++ d) ∧ ∀ a', Mate c c' (a₀ ++ d) a' →
      TwinOn c c' (fun x P m => rimPos x (a₀ ++ d) (slot c q x P m) - sourcePos c q x P m) fun x P m => rimPos x a' (slot c' q x P m) - sourcePos c' q x P m := by
  intro d
  induction d using List.reverseRecOn with
  | nil => intro _; simpa using ⟨h0, h0'⟩
  | append_singleton d n ih =>
    intro hd
    rw [← List.append_assoc] at hd ⊢
    obtain ⟨h1, h3⟩ := ih ((List.prefix_append _ _).trans hd)
    have h4 := hon _ n hd h1
    refine ⟨h4, fun a' ha => ?_⟩
    have hl := mate_length hf ha
    obtain ⟨b, n', rfl⟩ : ∃ b n', a' = b ++ [n'] := by
      rcases List.eq_nil_or_concat a' with rfl | ⟨b, n', rfl⟩
      · simp at hl
      · exact ⟨b, n', by simp⟩
    have hb : Mate c c' (a₀ ++ d) b := by
      have := mate_take hf ha (a₀ ++ d).length
      rw [List.take_left] at this
      have e : (a₀ ++ d).length = b.length := by simp only [List.length_append, List.length_singleton] at hl ⊢; omega
      rwa [e, List.take_left] at this
    exact ((h2 q hq _ n b n' ha hd h1 h4).add (h3 b hb)).congr (fun _ _ _ _ => by ring) fun _ _ _ _ => by ring

/-- `P866.positions_of` for two codes. -/
theorem positions2 (hf : SameForm (reqs c) (reqs c')) (hl : Lifts c) {q : Row} (hq : q.In c) (hr : q.consumer.1 < (reqs c).length) (h1 : SourceTwin c c') (h2 : StepTwin c c') (h3 : ConsumerTwin c c')
    (hon : ∀ a n, a ++ [n] <+: q.address c → OnRim c q a → OnRim c q (a ++ [n])) :
    TwinOn c c' (fun x P m => consumerPos c q x P m - sourcePos c q x P m) fun x P m => consumerPos c' q x P m - sourcePos c' q x P m := by
  have hA : Mate c c' (q.address c) (q.address c') := by
    obtain ⟨r', k1, -⟩ := form_get hf (List.getElem?_eq_getElem hr)
    unfold Row.address
    rw [k1, List.getElem?_eq_getElem hr]
    exact mate_address hf (List.getElem?_eq_getElem hr) k1
  by_cases h : ∃ a, a <+: q.address c ∧ OnRim c q a
  · obtain ⟨a, g1, g2, g3⟩ := shortest h
    obtain ⟨d, hd⟩ := g1
    have hoff : ∀ a', a' <+: a → a' ≠ a → OffRim c q a' := fun a' ha hne => (rim_dichotomy hl hq (ha.trans ⟨d, hd⟩)).resolve_left (g3 a' ha hne)
    obtain ⟨h4, h5⟩ := telescope2 hf hq h2 hon a g2 _ hA (fun a' ha => h1 q hq a a' ha ⟨d, hd⟩ g2 hoff) d (hd ▸ List.prefix_rfl)
    rw [hd] at h4 h5
    exact (((h3 q hq).1 h4).add (h5 _ hA)).congr (fun _ _ _ _ => by ring) fun _ _ _ _ => by ring
  · exact (h3 q hq).2 fun a ha => (rim_dichotomy hl hq ha).resolve_left fun h' => h ⟨a, ha, h'⟩

/-- `P866.row_affine` for two codes. -/
theorem row_twin {q : Row} (hq : q.In c) (hq' : q.In c') (hd : Directed c) (hd' : Directed c')
    (h : TwinOn c c' (fun x P m => consumerPos c q x P m - sourcePos c q x P m) fun x P m => consumerPos c' q x P m - sourcePos c' q x P m) :
    TwinOn c c' (fun x P m => pairValue q.rev (wit c q x P m)) fun x P m => pairValue q.rev (wit c' q x P m) := by
  by_cases hr : q.rev = q.natural
  · have key : ∀ (c : FiniteChartCode) x P m, pairValue q.rev (wit c q x P m) = P866.sgn q.consumer.2.2 * (consumerPos c q x P m - sourcePos c q x P m) := by
      intro c x P m
      simp only [pairValue, hr, Row.natural, consumerPos, sourcePos]
      rcases P866.sgn_cases q.source.2.2 with h1 | h1 <;> rcases P866.sgn_cases q.consumer.2.2 with h2 | h2 <;>
        simp [h1, h2] <;> ring
    exact (h.sgn q.consumer.2.2).congr (fun x P m _ => key c x P m) fun x P m _ => key c' x P m
  · have h0 := (hd q hq).resolve_left hr
    have h0' := (hd' q hq').resolve_left hr
    have key : ∀ (c : FiniteChartCode), (∀ x P m, c.Realized x P m → (wit c q x P m).2.2 = 0) → ∀ x P m, c.Realized x P m →
        ((wit c q x P m).1.2 : ℤ) = -(P866.sgn q.source.2.2 * (consumerPos c q x P m - sourcePos c q x P m)) := by
      intro c h0 x P m hx
      simp only [consumerPos, sourcePos, h0 x P m hx]
      rcases P866.sgn_cases q.source.2.2 with h1 | h1 <;> simp [h1]
    have hs : TwinOn c c' (fun x P m => ((wit c q x P m).1.2 : ℤ)) fun x P m => ((wit c' q x P m).1.2 : ℤ) := (h.sgn q.source.2.2).neg.congr (key c h0) (key c' h0')
    cases hr : q.rev
    · exact hs.neg.congr (fun x P m hx => by simp [pairValue, h0 x P m hx]) fun x P m hx => by simp [pairValue, h0' x P m hx]
    · exact hs.congr (fun x P m hx => by simp [pairValue, h0 x P m hx]) fun x P m hx => by simp [pairValue, h0' x P m hx]

/-- **All rows.** -/
theorem rows_twin (K : Kin c c') (hl : Lifts c) (hd : Directed c) (hd' : Directed c') (hL : Ledger2 c c') (h1 : SourceTwin c c') (h2 : StepTwin c c') (h3 : ConsumerTwin c c') : RowsTwin c c' := by
  obtain ⟨x0, P0, m0, hx0⟩ := K.real
  have led := P1803.Gap7_of c K.normal K.steady
  have key : ∀ q : Row, q.In c → ∃ e e', SameExpr (Col c c') e e' ∧
      (∀ x P m, c.Realized x P m → chartTransport x P c.key.requests m q.source q.consumer q.rev q.branch = some (e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e)) ∧
      ∀ x P m, c'.Realized x P m → chartTransport x P c'.key.requests m q.source q.consumer q.rev q.branch = some (e'.eval (chartCoordinates c'.key x P m).Y (chartCoordinates c'.key x P m).e) := by
    intro q hq
    have hq' := K.row_in hq
    obtain ⟨e, e', h0, k1, k2⟩ := row_twin hq hq' hd hd' (positions2 K.form hl hq (consumer_lt hq hx0) h1 h2 h3 fun a n ha ho => (P1805.Gap9_of c K.normal K.steady hl led q hq a n ha ho).1)
    exact ⟨e, e', h0, fun x P m hx => (row_value hq hx).trans (congrArg some (k1 x P m hx)), fun x P m hx => (row_value hq' hx).trans (congrArg some (k2 x P m hx))⟩
  intro b q hq
  cases q with
  | transport s t rev k => exact key ⟨s, t, rev, k⟩ ⟨b, .inl hq⟩
  | threshold s t rev k => exact key ⟨s, t, rev, k⟩ ⟨b, .inr hq⟩
  | terminal i => exact hL.terminal b i hq
  | outer j => exact size_twin K.form hx0 hq (by simp) (by simp)
  | left j => exact size_twin K.form hx0 hq (by simp) (by simp)
  | right j => exact size_twin K.form hx0 hq (by simp) (by simp)

end CriticalFK.P2070
