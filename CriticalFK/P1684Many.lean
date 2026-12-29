import CriticalFK.P1684Row
import CriticalFK.P1630Install

/-! P1684: in the natural direction the values are those of finitely many formulas. So the compiler takes this direction as soon as there are many
common slots. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683 P965
open P865 hiding reqs

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem iface (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : P876.interface x P h m = chartInterface x P h m := by
  funext q
  have e : ∀ z : MosaicPiece x, P876.pieceInputs z = z.inputs := fun z => P1630.installed x z
  simp only [P876.interface, chartInterface, e]
  cases (finiteMosaicPieces x P h m)[q.1]? <;> rfl

/-- The direction which follows the slots. -/
def nat (k k' : ℕ) : Bool := decide (¬ (k = 0 ↔ k' = 0))

/-- **In the natural direction every common slot has a fair value.** -/
theorem nat_fair (N : Nice c x P m) {i k i' k' v a b : ℕ} (h1 : (v, a) ∈ P876.interface x P c.key.requests m (i, true, k))
    (h2 : (v, b) ∈ P876.interface x P c.key.requests m (i', false, k')) :
    ∃ f, Fair c x P m (rowd c) ((b : ℤ) - (if nat k k' then -1 else 1) * a, f) := by
  obtain ⟨d, T, X, hC, hR, hz⟩ := consume N h2
  obtain ⟨A, hA, hAa, G⟩ := produce N h1 hC
  have hdeep : deep c d + 4 ≤ rowd c := by
    obtain ⟨i0, r0, hj, ha, -⟩ := hC.1
    have h10 : d.length ≤ tall c := List.le_sum_of_mem (List.mem_map.2 ⟨r0, List.mem_of_getElem? hj, by rw [ha]⟩)
    have h9 : lev c * (2 * d.length + 1) ≤ lev c * (2 * tall c + 1) := Nat.mul_le_mul_left _ (by omega)
    unfold deep rowd far; omega
  rcases hR with ⟨B, hB, hBb, rfl⟩ | ⟨rfl, h7, h9, hX⟩
  · exact ⟨_, (row_of (rev := nat k k') rfl hAa hBb G).mono (by omega)⟩
  · exact ⟨_, (row_zero (rev := nat k k') hAa h7 h9 (hX.mono (by unfold deep; omega)) G).mono (by omega)⟩

/-- Consumer positions of the common slots. -/
def common (S T : List (ℕ × ℕ)) : Finset ℕ := ((T.filter fun b => ∃ a ∈ S, a.1 = b.1).map Prod.snd).toFinset

theorem mem_common {S T : List (ℕ × ℕ)} {b : ℕ} : b ∈ common S T ↔ ∃ v a, (v, a) ∈ S ∧ (v, b) ∈ T := by
  simp only [common, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v, b'⟩, ⟨h1, ⟨v', a⟩, h2, h3⟩, rfl⟩
    dsimp only at h3; subst h3; exact ⟨_, a, h2, h1⟩
  · rintro ⟨v, a, h1, h2⟩; exact ⟨(v, b), ⟨h2, (v, a), h1, rfl⟩, rfl⟩

theorem mem_values {S T : List (ℕ × ℕ)} {rev : Bool} {y : ℤ} : y ∈ transportValues S T rev ↔
    ∃ v a b, (v, a) ∈ S ∧ (v, b) ∈ T ∧ y = (b : ℤ) - (if rev then -1 else 1) * a := by
  simp only [transportValues, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v, a⟩, h1, ⟨v', b⟩, ⟨h2, h3⟩, rfl⟩
    dsimp only at h3; subst h3; exact ⟨_, a, b, h1, h2, rfl⟩
  · rintro ⟨v, a, b, h1, h2, rfl⟩; exact ⟨(v, a), h1, (v, b), ⟨h2, rfl⟩, rfl⟩

theorem values_nodup (S T : List (ℕ × ℕ)) (rev : Bool) : (transportValues S T rev).Nodup := List.nodup_dedup _

/-- **Many common slots decide the direction.** -/
theorem many_natural {S T : List (ℕ × ℕ)} {σ : Bool} {V : Finset ℤ} (hV : ∀ y ∈ transportValues S T σ, y ∈ V)
    (hm : V.card * V.card < (common S T).card) : transportReversed S T = σ := by
  have h1 : (transportValues S T σ).length ≤ V.card := by
    rw [← List.toFinset_card_of_nodup (values_nodup S T σ)]
    exact Finset.card_le_card fun y hy => hV y (List.mem_toFinset.1 hy)
  have h2 : (common S T).card ≤ V.card * (transportValues S T (!σ)).length := by
    rw [← List.toFinset_card_of_nodup (values_nodup S T (!σ)), ← Finset.card_product]
    choose! v a h3 h4 using fun b (hb : b ∈ common S T) => mem_common.1 hb
    refine Finset.card_le_card_of_injOn (fun b => ((b : ℤ) - (if σ then -1 else 1) * a b, (b : ℤ) - (if (!σ) then -1 else 1) * a b)) (fun b hb => ?_) fun b hb b' hb' h => ?_
    · exact Finset.mem_product.2 ⟨hV _ (mem_values.2 ⟨v b, a b, b, h3 b hb, h4 b hb, rfl⟩), List.mem_toFinset.2 (mem_values.2 ⟨v b, a b, b, h3 b hb, h4 b hb, rfl⟩)⟩
    · have k1 := congrArg Prod.fst h
      have k2 := congrArg Prod.snd h
      cases σ <;> simp at k1 k2 <;> omega
  have h3 : V.card < (transportValues S T (!σ)).length := by
    by_contra h
    exact absurd (h2.trans (Nat.mul_le_mul_left _ (not_lt.1 h))) (not_le.2 hm)
  unfold transportReversed
  cases σ
  · rw [decide_eq_false_iff_not, not_lt]; exact h1.trans h3.le
  · rw [decide_eq_true_eq]; exact h1.trans_lt h3

/-- The natural values of one sample. -/
def vals (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Finset ℤ :=
  (box1 c.key.schema.first.length c.key.schema.chunks (rowd c)).image fun e => e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e

/-- Enough common slots, for every sample. -/
def lots (c : FiniteChartCode) : ℕ :=
  (box1 c.key.schema.first.length c.key.schema.chunks (rowd c)).card * (box1 c.key.schema.first.length c.key.schema.chunks (rowd c)).card + 1

/-- Many common slots, or all of them at the consumer position 0. -/
def Wide (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (K i k i' k' : ℕ) : Prop :=
  K ≤ (common (chartInterface x P h m (i, true, k)) (chartInterface x P h m (i', false, k'))).card ∨
    ∀ b ∈ common (chartInterface x P h m (i, true, k)) (chartInterface x P h m (i', false, k')), b = 0

theorem wide_aligned (N : Nice c x P m) {i k i' k' : ℕ} (W : Wide x P c.key.requests m (lots c) i k i' k') (r : ℕ) :
    Aligned x P c m (i, true, k) (i', false, k')
      (transportReversed (P876.interface x P c.key.requests m (i, true, k)) (P876.interface x P c.key.requests m (i', false, k'))) r := by
  intro p hp hb
  unfold Wide at W
  rw [← iface] at W
  rcases W with W | W
  · refine many_natural (V := vals c x P m) (fun y hy => ?_) ?_
    · obtain ⟨v, a, b, h1, h2, rfl⟩ := mem_values.1 hy
      obtain ⟨f, e, h3, h4, -⟩ := nat_fair N h1 h2
      exact Finset.mem_image.2 ⟨e, h3, h4⟩
    · have h1 : (vals c x P m).card ≤ (box1 c.key.schema.first.length c.key.schema.chunks (rowd c)).card := Finset.card_image_le
      have h2 := Nat.mul_le_mul h1 h1
      unfold lots at W; omega
  · exfalso
    obtain ⟨⟨v, a⟩, h3, h4⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some hp)
    obtain ⟨⟨v', b⟩, h5, rfl⟩ := List.mem_map.1 h4
    obtain ⟨h6, h7⟩ := List.mem_filter.1 h5
    have h7 : v' = v := by simpa using h7
    subst h7
    exact hb.ne' (W b (mem_common.2 ⟨_, a, h3, h6⟩))

/-- What a transport or threshold row is. -/
theorem row_ports (hx : c.Realized x P m) {b : Fin c.blocks} {i : Fin (c.dim b)} {s t rev r}
    (h : c.rows[b][i] = .transport s t rev r ∨ c.rows[b][i] = .threshold s t rev r) :
    ∃ i1 k1 i2 k2, k1 < 2 ∧ k2 < 2 ∧ s = (i1, true, k1) ∧ t = (i2, false, k2) ∧
      rev = transportReversed (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) ∧
      r < (transportValues (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) rev).length := by
  have hs : c.rows = c.groups.map fun g => (g.flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m g).dedup := by
    conv_lhs => rw [← hx.2]
    rfl
  have hm : c.rows[b] ∈ c.rows := List.getElem_mem b.isLt
  obtain ⟨g, -, he⟩ := List.mem_map.mp ((congrArg (c.rows[b] ∈ ·) hs).mp hm)
  have hq : c.rows[b][i] ∈ c.rows[b] := List.getElem_mem i.isLt
  generalize c.rows[b][i] = q at h hq
  rw [← he, List.mem_dedup, List.mem_append] at hq
  rcases hq with hq | hq
  · exfalso
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hq
    unfold pieceRows at hk
    cases hr : (mosaicRequests c.key.requests)[k]? with
    | none => simp [hr] at hk
    | some r =>
      simp only [hr] at hk
      rcases h with rfl | rfl <;> cases r <;> simp_all [retainedTerminal, MosaicRequest.isChunk, MosaicRequest.isSweep]
  · simp only [transportRows, List.mem_flatMap] at hq
    obtain ⟨s', ⟨i1, -, h1⟩, t', ⟨i2, -, h2⟩, r', h3, hq⟩ := hq
    have h3 := List.mem_range.1 h3
    have key : s' = s ∧ t' = t ∧ transportReversed (chartInterface x P c.key.requests m s') (chartInterface x P c.key.requests m t') = rev ∧ r' = r := by
      rcases h with rfl | rfl <;> simp at hq <;> tauto
    obtain ⟨rfl, rfl, rfl, rfl⟩ := key
    simp only [piecePorts, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> exact ⟨_, _, _, _, by omega, by omega, rfl, rfl, rfl, h3⟩

/-- **All rows of one sample.** -/
theorem rows_of (hx : c.Realized x P m) (N : Nice c x P m)
    (W : ∀ i k i' k', i < (reqs c).length → k < 2 → i' < (reqs c).length → k' < 2 → Wide x P c.key.requests m (lots c) i k i' k') :
    P1630.RowsBy c x P m (box1 c.key.schema.first.length c.key.schema.chunks (rowd c)) fun q => ∃ s t rev r, q = .transport s t rev r ∨ q = .threshold s t rev r := by
  rintro b i ⟨s, t, rev, r, h⟩
  obtain ⟨i1, k1, i2, k2, hk1, hk2, rfl, rfl, hrev, hr⟩ := row_ports hx h
  have hy := List.getElem?_eq_getElem hr
  have big : ∀ {i : ℕ} {o k}, chartInterface x P c.key.requests m (i, o, k) ≠ [] → i < (reqs c).length := by
    intro i o k h
    by_contra hi
    refine h ?_
    have : (finiteMosaicPieces x P c.key.requests m)[i]? = none := by
      rw [pieces_get, pieceAt, List.getElem?_eq_none (not_lt.1 hi)]; rfl
    simp only [chartInterface, this]
  obtain ⟨v, a, b', h1, h2, -⟩ := mem_values.1 (List.getElem_mem hr)
  have A := wide_aligned N (W i1 k1 i2 k2 (big (List.ne_nil_of_mem h1)) hk1 (big (List.ne_nil_of_mem h2)) hk2) r
  rw [iface, ← hrev] at A
  obtain ⟨e, h3, h4, h5⟩ := row_fair (rev := rev) N (by rw [iface]; exact hy) A
  refine ⟨e, h3, ?_, fun w hw => (h5 w hw).trans ?_⟩
  · have : slotRowValue c.key x P m c.rows[b][i] = (transportValues (chartInterface x P c.key.requests m (i1, true, k1))
        (chartInterface x P c.key.requests m (i2, false, k2)) rev)[r]? := by rcases h with h | h <;> rw [h] <;> rfl
    rw [this, hy, h4]
  · change _ = countOf c.key.requests x P m c.rows[b][i] w
    rcases h with h | h <;> rw [h] <;> rfl

end CriticalFK.P1684
