import CriticalFK.P1685Ports

/-! P1685: a row counts a slot without a role at most twice, and only if a piece of its block contains the edge of this slot. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1685
open I01 S03 ST1 S08 P872 P1312 P875 P1630

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem pieces_request (h : ℕ) : (finiteMosaicPieces x P h m).map (·.request) = mosaicRequests h := by
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_map, P874.pieces_get, Option.map_map]
  cases (mosaicRequests h)[k]? with
  | none => rfl
  | some r => exact congrArg some (P564.readMosaicPiece_request ..)

/-- The piece with a given rank among the pieces of one kind. -/
theorem piece_rank {h i : ℕ} {p : MosaicPiece x} (f : MosaicRequest → Bool) (hp : (finiteMosaicPieces x P h m)[i]? = some p)
    (hf : f p.request = true) : ((finiteMosaicPieces x P h m).filter fun p => f p.request)[(((mosaicRequests h).take i).filter f).length]? = some p := by
  have h1 := P1159.filter_rank (fun p : MosaicPiece x => f p.request) _ i hp hf
  have h2 : (((finiteMosaicPieces x P h m).take i).filter fun p => f p.request).length = (((mosaicRequests h).take i).filter f).length := by
    rw [← pieces_request (x := x) (P := P) (m := m) h, ← List.map_take, List.filter_map, List.length_map]
    rfl
  rwa [h2] at h1

/-- The value on a slot is small, and the slot is used by a piece of the group. -/
def Good (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (g : List ℕ) (n : ℕ) (t : ℤ) : Prop :=
  (-2 ≤ t ∧ t ≤ 2) ∧ (t ≠ 0 → ∃ i ∈ g, ∃ p, (finiteMosaicPieces x P c.key.requests m)[i]? = some p ∧ On p n)

theorem good_zero (g : List ℕ) (n : ℕ) : Good c x P m g n 0 := ⟨by omega, fun h => absurd rfl h⟩

theorem good_count {g : List ℕ} {n k : ℕ} (hk : k ≤ 2) (h : 0 < k → ∃ i ∈ g, ∃ p, (finiteMosaicPieces x P c.key.requests m)[i]? = some p ∧ On p n) :
    Good c x P m g n k := ⟨by omega, fun h' => h (by omega)⟩

theorem total_one (l : List ℕ) (n : ℕ) : total l (Finsupp.single n 1) = l.count n := by
  rw [P876.total_single, mul_one]

variable (hx : c.Realized x P m)
include hx

theorem side_good {g : List ℕ} {i n : ℕ} {q : MosaicPiece x} (hi : i ∈ g) (hp : (finiteMosaicPieces x P c.key.requests m)[i]? = some q)
    (hq : q.request.isSweep = true) (hn : ¬ Taboo c x P m n) (s : F14.Side) :
    Good c x P m g n (sideCount c.key.requests x P m s (sweepRank (mosaicRequests c.key.requests) i) (Finsupp.single n 1)) := by
  obtain ⟨a, ca, l, r, z, w, hc, hlr, h0, hz, hw, hb, ha, -, H⟩ := sweep_data hp (hx.1.2.1 q (List.mem_of_getElem? hp)) hq
  have e : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) (sweepRank (mosaicRequests c.key.requests) i) = some q :=
    piece_rank MosaicRequest.isSweep hp hq
  simp only [sideCount, e, ha, hb, Option.map_some, Option.getD_some, LinearMap.sub_apply, total_one]
  have vz := P1649.valid_state hc h0 hz
  have vw := P1649.valid_state hc h0 hw
  have c1 := List.nodup_iff_count_le_one.1 ((state_nodup hc hz).2 s) n
  have c2 := List.nodup_iff_count_le_one.1 ((state_nodup hc hw).2 s) n
  refine ⟨by omega, fun hne => ⟨i, hi, q, hp, H n fun hiff => hne ?_⟩⟩
  have key : n ∈ z.frame.sideList s ↔ n ∈ w.frame.sideList s := by
    constructor
    · intro h
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h
      have h1 := hiff.1 ((P1649.mem_boundary vz).2 (.inr (.inr ⟨s, k, hk⟩)))
      have h2 := stay hc h0 hlr.le hz hw hk h1 (fun h => hn (taboo_frame hp (.inr ha) (.inl h)))
        fun h => hn (taboo_frame hp (.inr ha) (.inr h))
      exact List.mem_of_getElem? (P1649.side_new hc h0 hlr.le hz hw hk h2)
    · intro h
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h
      obtain ⟨h1, h2⟩ := P1649.side_old hc h0 hlr.le hz hw hk
      exact List.mem_of_getElem? (h2 (h1.1 (hiff.2 ((P1649.mem_boundary vw).2 (.inr (.inr ⟨s, k, hk⟩))))))
  by_cases h : n ∈ z.frame.sideList s
  · rw [List.count_eq_one_of_mem ((state_nodup hc hz).2 s) h, List.count_eq_one_of_mem ((state_nodup hc hw).2 s) (key.1 h)]
    rfl
  · rw [List.count_eq_zero_of_not_mem h, List.count_eq_zero_of_not_mem fun h' => h (key.2 h')]
    rfl

theorem full_part {g : List ℕ} {n : ℕ} {s : BoundaryPort} (hs : s.1 ∈ g) (hn : ¬ Taboo c x P m n) {v d : ℕ}
    (hv : (v, d) ∈ P876.interface x P c.key.requests m s) (f : ℕ × ℕ → Bool) (hf : ∀ q, f q = true → q.2 ≤ d) :
    (((fullInterface c.key.requests x P m s).filter f).map Prod.fst).count n ≤ 1 ∧
      (0 < (((fullInterface c.key.requests x P m s).filter f).map Prod.fst).count n →
        ∃ i ∈ g, ∃ p, (finiteMosaicPieces x P c.key.requests m)[i]? = some p ∧ On p n) := by
  unfold P876.interface at hv
  unfold fullInterface
  cases hp : (finiteMosaicPieces x P c.key.requests m)[s.1]? with
  | none => rw [hp] at hv; simp at hv
  | some p =>
    rw [hp] at hv
    dsimp only at hv ⊢
    have hmem := List.mem_of_getElem? hp
    have hV := hx.1.2.1 p hmem
    refine ⟨((List.filter_sublist.map _).count_le n).trans (port_count hp hV s.2.1 hn), fun h => ⟨s.1, hs, p, hp, ?_⟩⟩
    obtain ⟨⟨n', d'⟩, h1, rfl⟩ := List.mem_map.1 (List.count_pos_iff.1 h)
    obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
    have h4 := hf _ h3
    cases ho : s.2.1 with
    | true =>
      rw [ho] at hv h2
      exact port_out hp hV hv h2 h4 hn
    | false =>
      rw [ho] at hv h2
      exact port_in hp hV (hx.1.2.2.2.2.2.2.2.2.1.2.1 p hmem) hv h2 h4 hn

theorem branch_good {g : List ℕ} {n : ℕ} {s t : BoundaryPort} (hs : s.1 ∈ g) (ht : t.1 ∈ g) (hn : ¬ Taboo c x P m n) (rev : Bool)
    (r : ℕ) : Good c x P m g n (branchCount c.key.requests x P m s t rev r (Finsupp.single n 1)) := by
  unfold branchCount
  cases hm : matched c.key.requests x P m s t rev r with
  | none => exact good_zero g n
  | some ab =>
    obtain ⟨⟨v, d⟩, w, d'⟩ := ab
    obtain ⟨⟨v₁, d₁⟩, h1, h2⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some hm)
    obtain ⟨⟨w₁, d₁'⟩, h3, h4⟩ := List.mem_map.1 h2
    simp only [Prod.mk.injEq] at h4
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h4
    have h3 := (List.mem_filter.1 h3).1
    obtain ⟨a1, a2⟩ := full_part hx ht hn h3 (fun q => decide (q.2 ≤ d₁')) fun q h => of_decide_eq_true h
    cases rev with
    | true =>
      obtain ⟨b1, b2⟩ := full_part hx hs hn h1 (fun q => decide (q.2 < d₁)) fun q h => (of_decide_eq_true h).le
      simp only [ite_true, LinearMap.add_apply, total_one]
      refine ⟨by omega, fun h => ?_⟩
      rcases Nat.eq_zero_or_pos (((fullInterface c.key.requests x P m t).filter fun q => decide (q.2 ≤ d₁')).map Prod.fst |>.count n) with h0 | h0
      · exact b2 (by omega)
      · exact a2 h0
    | false =>
      obtain ⟨b1, b2⟩ := full_part hx hs hn h1 (fun q => decide (q.2 ≤ d₁)) fun q h => of_decide_eq_true h
      simp only [Bool.false_eq_true, ite_false, LinearMap.add_apply, LinearMap.neg_apply, total_one]
      refine ⟨by omega, fun h => ?_⟩
      rcases Nat.eq_zero_or_pos (((fullInterface c.key.requests x P m t).filter fun q => decide (q.2 ≤ d₁')).map Prod.fst |>.count n) with h0 | h0
      · exact b2 (by omega)
      · exact a2 h0

/-- **Every row.** -/
theorem row_good (b : Fin c.blocks) (k : Fin (c.dim b)) {n : ℕ} (hn : ¬ Taboo c x P m n) :
    Good c x P m (c.groups[b.val]?.getD []) n (rowsCount c x P m (Finsupp.single n 1) b k) := by
  change Good c x P m _ n (countOf c.key.requests x P m c.rows[b][k] (Finsupp.single n 1))
  have hq : c.rows[b][k] ∈ c.rows[b] := List.getElem_mem k.isLt
  generalize c.rows[b][k] = q at hq
  rw [P878.group_rows hx b, List.mem_dedup, List.mem_append] at hq
  rcases hq with hq | hq
  · obtain ⟨i, hi, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨a, ha, h⟩ := P878.pieceRows_cases hq
    obtain ⟨p, hp, rfl⟩ := P878.piece_exists (x := x) (P := P) (m := m) ha
    have hV := hx.1.2.1 p (List.mem_of_getElem? hp)
    rcases h with ⟨rfl, h⟩ | ⟨rfl | rfl, h⟩ | rfl
    · have e : pieceWithChunk (finiteMosaicPieces x P c.key.requests m) (chunkRank (mosaicRequests c.key.requests) i) = some p :=
        piece_rank MosaicRequest.isChunk hp h
      simp only [countOf, queryCount, ringCount, e, total_one]
      have h1 := List.nodup_iff_count_le_one.1 (slice_nodup (chunk_data hp hV h).1 true) n
      exact good_count (by omega) fun h2 => ⟨i, hi, p, hp, slice_on hp hV h (List.count_pos_iff.1 h2)⟩
    · exact side_good hx hi hp h hn .left
    · exact side_good hx hi hp h hn .right
    · have hp' : (finiteMosaicPieces x P c.key.requests m)[i]? = some p := hp
      simp only [countOf, queryCount, hp', Option.bind_some]
      cases hz : p.after with
      | none => exact good_zero _ n
      | some z =>
        simp only [Option.map_some, Option.getD_some, total_one]
        obtain ⟨a, t, hr⟩ : ∃ a t, p.request = .terminal a t := by
          unfold pieceRows retainedTerminal at hq
          rw [ha] at hq
          cases hr : p.request <;> rw [hr] at hq <;> simp [MosaicRequest.isChunk, MosaicRequest.isSweep] at hq ⊢
        obtain ⟨-, hr'⟩ := piece_read hp'
        rw [hr] at hr'
        have hz' : mosaicState x a p.first = some z := by rw [← hz, hr']; rfl
        obtain ⟨d, hc⟩ := caller_of_state (x := x) (n := a) (l := p.first) (by rw [hz']; rfl)
        have h1 := List.nodup_iff_count_le_one.1 (state_nodup hc hz').1 n
        refine good_count (by omega) fun h2 => ⟨i, hi, p, hp', ?_⟩
        have h3 := List.count_pos_iff.1 h2
        have hcell : p.cell = z.disk.cell := by unfold MosaicPiece.cell; rw [hr]; simp [hz]
        exact ⟨boundary_real h3, by rw [hcell]; exact boundary_lies h3⟩
  · obtain ⟨s, hs, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨t, ht, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨r, -, hq⟩ := List.mem_flatMap.1 hq
    have H := branch_good hx (P878.port_group hs) (P878.port_group ht) hn
      (transportReversed (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t)) r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact H

end CriticalFK.P1685
