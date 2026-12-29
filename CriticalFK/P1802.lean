import CriticalFK.P1802Source
import CriticalFK.P1684Final
import CriticalFK.P1629Compiler

/-! P1802: `P1629.Gap6`, the compiler takes the real direction. At one good sample of the code either the direction is the natural one, or every
common slot stands at the consumer position 0 (`P1684.spread_of`). In the second case the slot of the row is the first one of its consumer, and
`SameLift.head` carries this over to all realizations; the first slot stands at the position 0 (`head_zero`). Should it stand at another position too (a
terminal at `.start` whose target is its source), then the row has two branches there and one at the good sample (`source_unique`, `one_value`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1802
open I01 P866
open P1684 (Nice Wide common mem_common mem_values lots iface)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem natural_eq (q : Row) : q.natural = decide (¬ (q.source.2.2 = 0 ↔ q.consumer.2.2 = 0)) := by
  unfold Row.natural sgn
  by_cases h1 : q.source.2.2 = 0 <;> by_cases h2 : q.consumer.2.2 = 0 <;> simp [h1, h2]

/-- All branches between two ports of a row are rows. -/
theorem branch_in {q : Row} (hq : q.In c) (hx : c.Realized x P m) {r : ℕ}
    (hr : r < (transportValues (chartInterface x P c.key.requests m q.source) (chartInterface x P c.key.requests m q.consumer) q.rev).length) :
    (⟨q.source, q.consumer, q.rev, r⟩ : Row).In c := by
  obtain ⟨g, hg, h1, h2, h3, -⟩ := row_origin hq hx
  have hs : c.rows = c.groups.map fun g => (g.flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m g).dedup :=
    (congrArg FiniteChartCode.rows hx.2).symm
  have hm : (g.flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m g).dedup ∈ c.rows := by
    rw [hs]; exact List.mem_map_of_mem hg
  obtain ⟨b, hb, e⟩ := List.mem_iff_getElem.1 hm
  refine ⟨⟨b, hb⟩, .inl ?_⟩
  change _ ∈ c.rows[b]
  rw [e, List.mem_dedup, List.mem_append]
  right
  refine List.mem_flatMap.2 ⟨_, h1, List.mem_flatMap.2 ⟨_, h2, List.mem_flatMap.2 ⟨r, List.mem_range.2 (h3 ▸ hr), ?_⟩⟩⟩
  rw [← h3]; exact List.mem_cons_self

/-- With one common slot at most, which stands once in the source and at the position 0 in the consumer, there is one value. -/
theorem one_value {S T : List (ℕ × ℕ)} {rev : Bool} (hS : Once S) (hT : ∀ b ∈ common S T, b = 0)
    (h0 : ∀ v, (v, 0) ∈ T → (T.head?).map Prod.fst = some v) : (transportValues S T rev).length ≤ 1 := by
  by_contra h
  have h1 := List.getElem_mem (l := transportValues S T rev) (n := 0) (by omega)
  have h2 := List.getElem_mem (l := transportValues S T rev) (n := 1) (by omega)
  have hne : (transportValues S T rev)[0]'(by omega) ≠ (transportValues S T rev)[1]'(by omega) := fun e => by
    have := (P1684.values_nodup S T rev).getElem_inj_iff.1 e; omega
  obtain ⟨v, a, b, h3, h4, h5⟩ := mem_values.1 h1
  obtain ⟨v', a', b', h6, h7, h8⟩ := mem_values.1 h2
  obtain rfl := hT b (mem_common.2 ⟨v, a, h3, h4⟩)
  obtain rfl := hT b' (mem_common.2 ⟨v', a', h6, h7⟩)
  obtain rfl := Option.some.inj ((h0 v h4).symm.trans (h0 v' h7))
  obtain rfl := hS v a a' h3 h6
  exact hne (h5.trans h8.symm)

/-- **One good sample decides the direction for the whole code.** -/
theorem directed_of (hx : c.Realized x P m) (N : Nice c x P m) (W : ∀ i < (P1683.reqs c).length, ∀ k < 2, ∀ i' < (P1683.reqs c).length, ∀ k' < 2, Wide x P c.key.requests m (lots c) i k i' k') (hL : Lifts c) : Directed c := by
  intro q hq
  obtain ⟨g, -, h1, h2, h3, -⟩ := row_origin hq hx
  obtain ⟨⟨i, o, k⟩, ⟨i', o', k'⟩, rev, n⟩ := q
  obtain ⟨rfl, hk⟩ := port_kind h1
  obtain ⟨rfl, hk'⟩ := port_kind h2
  dsimp only at hk hk'
  set q : Row := ⟨(i, true, k), (i', false, k'), rev, n⟩ with hqd
  by_cases hd : rev = q.natural
  · exact .inl hd
  right
  have h3 : rev = transportReversed (chartInterface x P c.key.requests m (i, true, k)) (chartInterface x P c.key.requests m (i', false, k')) := h3
  have mem : ∀ {x P m}, c.Realized x P m → ((wit c q x P m).1 ∈ chartInterface x P c.key.requests m (i, true, k) ∧
      (slot c q x P m, (wit c q x P m).2.2) ∈ chartInterface x P c.key.requests m (i', false, k')) := by
    intro x P m hx
    obtain ⟨a, h4, h5⟩ := List.mem_flatMap.1 (wit_mem hq hx)
    obtain ⟨b, h6, h7⟩ := List.mem_map.1 h5
    obtain ⟨h8, h9⟩ := List.mem_filter.1 h6
    have h9 : b.1 = a.1 := by simpa using h9
    unfold slot
    rw [← h7]
    exact ⟨h4, by rw [show (a, b).1.1 = b.1 from h9.symm]; exact h8⟩
  have big : ∀ {i : ℕ} {o k y}, y ∈ chartInterface x P c.key.requests m (i, o, k) → i < (P1683.reqs c).length := by
    intro i o k y h
    by_contra hi
    have : (finiteMosaicPieces x P c.key.requests m)[i]? = none := by
      rw [P865.pieces_get, P865.pieceAt, List.getElem?_eq_none (not_lt.1 hi)]; rfl
    simp only [chartInterface, this] at h
    exact List.not_mem_nil h
  have zero : ∀ b ∈ common (chartInterface x P c.key.requests m (i, true, k)) (chartInterface x P c.key.requests m (i', false, k')), b = 0 := by
    rcases W i (big (mem hx).1) k (by omega) i' (big (mem hx).2) k' (by omega) with h | h
    · refine (hd ?_).elim
      rw [natural_eq, h3]
      refine P1684.many_natural (V := P1684.vals c x P m) (fun y hy => ?_) ?_
      · obtain ⟨v, a, b, h1, h2, rfl⟩ := mem_values.1 hy
        rw [← iface] at h1 h2
        obtain ⟨f, e, h3, h4, -⟩ := P1684.nat_fair N h1 h2
        exact Finset.mem_image.2 ⟨e, h3, h4⟩
      · have h6 : (P1684.vals c x P m).card ≤ (P1684.box1 c.key.schema.first.length c.key.schema.chunks (P1684.rowd c)).card := Finset.card_image_le
        have h7 := Nat.mul_le_mul h6 h6
        unfold lots at h; omega
    · exact h
  intro x' P' m' hx'
  obtain ⟨hs, ht⟩ := mem hx
  obtain ⟨hs', ht'⟩ := mem hx'
  have hw : (wit c q x P m).2.2 = 0 := zero _ (mem_common.2 ⟨_, (wit c q x P m).1.2, hs, ht⟩)
  rw [hw] at ht
  cases hi : (mosaicRequests c.key.requests)[i']? with
  | none =>
    exfalso
    simp only [chartInterface, P865.pieces_get, P865.pieceAt, hi, Option.map_none] at ht
    exact List.not_mem_nil ht
  | some r =>
  by_cases hb : ∃ a ε, r = .bridge a ε
  · obtain ⟨a, ε, rfl⟩ := hb
    exact bridge_zero hi ht'
  have hb : ∀ a ε, r ≠ .bridge a ε := fun a ε h => hb ⟨a, ε, h⟩
  have hh := (hL q hq x P m x' P' m' hx hx').head.1 (zero_head hi hb ht)
  have h0 : (slot c q x' P' m', 0) ∈ chartInterface x' P' c.key.requests m' (i', false, k') := head_zero hx'.1 hi hb hh
  by_contra hpos
  have v1 := mem_values (rev := rev).2 ⟨_, (wit c q x' P' m').1.2, 0, hs', h0, rfl⟩
  have v2 := mem_values (rev := rev).2 ⟨_, (wit c q x' P' m').1.2, _, hs', ht', rfl⟩
  have two : 1 < (transportValues (chartInterface x' P' c.key.requests m' (i, true, k)) (chartInterface x' P' c.key.requests m' (i', false, k')) rev).length := by
    by_contra h
    obtain ⟨n1, l1, e1⟩ := List.mem_iff_getElem.1 v1
    obtain ⟨n2, l2, e2⟩ := List.mem_iff_getElem.1 v2
    obtain rfl : n1 = n2 := by omega
    have := e1.symm.trans e2
    push_cast at this; omega
  have h4 := row_lt (branch_in hq hx' (r := 1) two) hx
  have h5 := one_value (rev := rev) (source_unique N i k) zero fun v hv => zero_head hi hb hv
  exact absurd h4 (not_lt.2 h5)

/-- **`P1629.Gap6`.** -/
theorem Gap6_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1629.Gap6 := by
  intro Ω _ p hp hm
  have pr := (P1629.extr_of hp hm).prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have mt : Measurable fun ω => (p.limit ω).tree := by
    rcases hp with hp | ⟨n, hp⟩
    · exact hp.2.2.1.2.1
    · exact hp.2.2.2.1.2.1
  have hty := P1514.typical_ae hT hF hp hm
  have hty' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1374.Base p z.1 ∧ ∀ A, P1160.Good (P1160.val (p.limit z.1) A) :=
    Measure.quasiMeasurePreserving_fst.ae hty
  refine Measure.ae_ae_of_ae_prod (p := fun z => ∀ c : FiniteChartCode, (∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2) →
    P1629.Normal c → Steady c → Lifts c → Directed c) ?_
  filter_upwards [hty', P1160.quiet_ae mt (hty.mono fun ω h => h.2), ae_all_iff.2 fun h => P1338.good_ae hT hF hp hm h] with z a1 a2 a3 c hR _ _ hL
  have H : P1514.Typ p z.1 z.2 c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  have S := P1684.spread_of (a3 c.key.requests (hR.mono fun j hj => hj.1))
  have W : ∀ᶠ j in atTop, ∀ i < (P1683.reqs c).length, ∀ k < 2, ∀ i' < (P1683.reqs c).length, ∀ k' < 2,
      Wide (p.finite j z.1) (p.scale j) c.key.requests z.2 (lots c) i k i' k' :=
    (finite_Iio _).eventually_all.2 fun i _ => (finite_Iio _).eventually_all.2 fun k _ => (finite_Iio _).eventually_all.2 fun i' _ =>
      (finite_Iio _).eventually_all.2 fun k' _ => S (lots c) i k i' k'
  obtain ⟨j, k1, k2, k3, k4⟩ := (hR.and ((P1514.sit_ev H).and ((P1683.clean_ev H).and W))).exists
  exact directed_of k1 (P1684.nice_of k1 k2 k3) k4 hL

end CriticalFK.P1802
#print axioms CriticalFK.P1802.Gap6_of
