import CriticalFK.P1793Dep
import CriticalFK.P1803
import CriticalFK.P1804Place

/-! P1793: from the rim of the consuming caller to the consumer, if this is not a terminal at `.start`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1793
open I01 S08 P872 P873 P1649 P1514 P866
open P865 (pieces_get pieceAt request_eq fine_of firstAt firstAt_eq isRing ring_jump adm_of)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {l u h i v b y : ℕ} {s : F14.Side} {r : MosaicRequest}
  {c : FiniteChartCode} {q : Row}

theorem side_cast (l : ℕ) (s : F14.Side) : P866.sideLen (mosaicState x n l) s = P965.sideLen x n l s := by
  unfold P866.sideLen P965.sideLen; cases mosaicState x n l <;> rfl

theorem right_iff : v ∈ rightAt x n ↔ ∃ g, On x n 0 .right g v := by
  unfold rightAt P1649.On
  cases mosaicState x n 0 with
  | none => simp
  | some z => simp [List.mem_iff_getElem?, SlotFrame.sideList]

/-- Change of a side from the birth to the operation `i`. -/
def grow (c : FiniteChartCode) (n : S12.Address) (i : ℕ) (s : F14.Side) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℤ :=
  (P965.sideLen x n (firstAt x P m (reqs c) i) s : ℤ) - P965.sideLen x n 0 s

theorem grow_affine (hL : Ledger c) (hi : (reqs c)[i]? = some r) (hr : moves r = true) (s : F14.Side) : AffineOn c (grow c r.address i s) :=
  (hL.before i r s hi hr).congr fun x P m hx => by
    rw [(P1803.ends (adm_of hx.1) hi hr).1, side_cast, side_cast]; rfl

/-- What a bridge lacks: the distance of its slot. -/
def lack (c : FiniteChartCode) (q : Row) (r : MosaicRequest) (hd : Prop) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℤ :=
  if (∃ a ε, r = .bridge a ε) ∧ ¬ hd then (P965.sideLen x r.address (firstAt x P m (reqs c) q.consumer.1) (sd q.consumer.2.2) : ℤ) -
    P965.sideLen x r.address (firstAt x P m (reqs c) q.consumer.1 + 1) (sd q.consumer.2.2) - 1 else 0

theorem lack_affine (hL : Ledger c) (hi : (reqs c)[q.consumer.1]? = some r) (hd : Prop) : AffineOn c (lack c q r hd) := by
  unfold lack
  by_cases h : (∃ a ε, r = .bridge a ε) ∧ ¬ hd
  swap
  · simp only [h, ite_false]; exact .const 0
  simp only [h, not_false_eq_true, and_self, ite_true]
  obtain ⟨⟨a, ε, rfl⟩, -⟩ := h
  refine (((hL.before _ _ (sd q.consumer.2.2) hi rfl).sub (hL.after _ _ (sd q.consumer.2.2) hi rfl)).sub (.const 1)).congr fun x P m hx => ?_
  have A := adm_of hx.1
  obtain ⟨-, -, -, -, -, -, -, -, hl⟩ := P1683.jump_data A hi rfl rfl
  rw [(P1803.ends A hi rfl).1, (P1803.ends A hi rfl).2, side_cast, side_cast, side_cast, hl]
  ring

/-- The two occurrences of the slot of a row in one sample. -/
theorem row_consumer (hq : q.In c) (hx : c.Realized x P m) :
    ∃ r, (reqs c)[q.consumer.1]? = some r ∧ r.address = q.address c ∧ q.consumer.2.1 = false ∧ (q.consumer.2.2 = 0 ∨ q.consumer.2.2 = 1) ∧
      (slot c q x P m, (wit c q x P m).2.2) ∈ chartInterface x P c.key.requests m (q.consumer.1, false, q.consumer.2.2) := by
  obtain ⟨g, -, -, ht, -⟩ := row_origin hq hx
  obtain ⟨h1, h2⟩ := port_kind ht
  obtain ⟨r, hr, -, ha⟩ := P1804.consumer_req hq hx
  refine ⟨r, hr, ha, h1, h2, ?_⟩
  have h := wit_mem hq hx
  unfold pairs at h
  obtain ⟨u, h3, h4⟩ := List.mem_flatMap.1 h
  obtain ⟨w, h5, h6⟩ := List.mem_map.1 h4
  obtain ⟨h7, h8⟩ := List.mem_filter.1 h5
  have h8 : w.1 = u.1 := of_decide_eq_true h8
  rw [← h1]
  simp only [slot, ← h6, ← h8]; exact h7

/-- **One sample**: the consumer reads the distance, `lack` included. -/
theorem consumer_read (hq : q.In c) (hx : c.Realized x P m) (hi : (reqs c)[q.consumer.1]? = some r) (h0 : ∀ a, r ≠ .terminal a .start) {hd : Prop}
    (hhd : hd ↔ ((chartInterface x P c.key.requests m q.consumer).head?).map Prod.fst = some (slot c q x P m)) :
    let l := firstAt x P m (reqs c) q.consumer.1
    let v := slot c q x P m
    Alive x r.address ∧ (∃ z, mosaicState x r.address l = some z) ∧ (q.consumer.2.2 = 1 → ¬ IsT x r.address l v) ∧ Bd x r.address l v ∧
      Dep x r.address l (sd q.consumer.2.2) ((wit c q x P m).2.2 + lack c q r hd x P m) v := by
  intro l v
  obtain ⟨r', hr', -, h1, h2, h3⟩ := row_consumer hq hx
  have hp : q.consumer = (q.consumer.1, false, q.consumer.2.2) := by rw [← h1]
  obtain ⟨g1, g2, g3, g4, g5⟩ := consumer_dep hx.1 hi h2 h3 h0
  refine ⟨g1, g2, g3, g4, ?_⟩
  rcases g5 with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩
  · have : ¬ ((∃ a ε, r = .bridge a ε) ∧ ¬ hd) := fun h => by obtain ⟨⟨a, ε, h⟩, -⟩ := h; exact h4 a ε h
    simp only [lack, this, ite_false, add_zero]; exact h5
  · rw [← hp] at h6
    simp only [h5, lack, h4, true_and, Nat.cast_zero, zero_add]
    by_cases h : hd
    · rw [ite_eq_left (hhd.1 h)] at h6
      simpa [h] using h6
    · rw [ite_eq_right (fun h' => h (hhd.2 h'))] at h6
      simpa [h] using h6

/-- The difference of the two positions. -/
def gap (y : ℕ) (rt lt : Prop) (S R Dl Dr δ : ℤ) : ℤ :=
  (if y = 0 then -δ else δ) - S + if rt then -Dr - (if lt then 0 else R) else Dl + (if lt then R else 0)

theorem gap_affine {rt lt : Prop} {S R Dl Dr δ : Obs} (hS : AffineOn c S) (hR : AffineOn c R) (h1 : AffineOn c Dl) (h2 : AffineOn c Dr) (h3 : AffineOn c δ) :
    AffineOn c fun x P m => gap y rt lt (S x P m) (R x P m) (Dl x P m) (Dr x P m) (δ x P m) := by
  unfold gap
  refine (AffineOn.sub ?_ hS).add ?_
  · split_ifs
    · exact h3.neg
    · exact h3
  · split_ifs
    · exact h2.neg.sub (.const 0)
    · exact h2.neg.sub hR
    · exact h1.add hR
    · exact h1.add (.const 0)

/-- **Rim to consumer, one sample.** -/
theorem rim_read (H : Alive x n) (hl : ∃ z, mosaicState x n l = some z) (hy : y = 0 ∨ y = 1) (hT : y = 1 → ¬ IsT x n l v) (hb : Bd x n l v) {δ b : ℤ}
    (hd : Dep x n l (sd y) (b + δ) v) (hv : v ∈ rim x n) :
    sgn y * b - rimPos x n v = gap y (v ∈ rightAt x n) (rimPos x n v < sourceAt x n) (sourceAt x n) (rim x n).length
      (P965.sideLen x n l .left - P965.sideLen x n 0 .left) (P965.sideLen x n l .right - P965.sideLen x n 0 .right) δ := by
  obtain ⟨R, T, S, F⟩ := start_of H caller_valid
  obtain ⟨p, hp⟩ := P1805.place_rim hv
  have hS : sourceAt x n = S := F.src_eq
  rw [(P1805.rim_place hp).2, hS, P1805.rim_length, F.rim_eq]
  have hcast : ((p : ℤ) < S) ↔ p < S := Nat.cast_lt
  unfold gap
  by_cases hr : v ∈ rightAt x n
  · obtain ⟨g, hg⟩ := right_iff.1 hr
    have h1 := dep_move H (Nat.zero_le _) hl (dep_right H F hp hg) hb
    have hT' : ¬ IsT x n l v := fun h => hg.not_t H ((isT_iff H (hg.imp fun _ h => h.1) hl).2 h)
    rcases hy with rfl | rfl
    · obtain ⟨h2, h3⟩ := dep_both H hd h1 hT'
      simp only [hr, sgn, hcast, ite_true] at h3 ⊢
      split_ifs at h3 ⊢ <;> omega
    · have h2 := hd.uniq H h1
      simp only [hr, sgn, hcast, ite_true, one_ne_zero, ite_false] at h2 ⊢
      split_ifs at h2 ⊢ <;> omega
  · have h1 := dep_move H (Nat.zero_le _) hl (dep_left F hp fun h => hr (right_iff.2 h)) hb
    rcases hy with rfl | rfl
    · have h2 := hd.uniq H h1
      simp only [hr, sgn, hcast, ite_true, ite_false] at h2 ⊢
      split_ifs at h2 ⊢ <;> omega
    · obtain ⟨h2, h3⟩ := dep_both H h1 hd (hT rfl)
      simp only [hr, sgn, hcast, one_ne_zero, ite_false] at h2 ⊢
      split_ifs at h2 ⊢ <;> omega

/-- **First half of `Gap10`**, if the consumer is no terminal at `.start`. -/
theorem rim_moving (hLi : Lifts c) (hL : Ledger c) (hq : q.In c) (hi : (reqs c)[q.consumer.1]? = some r) (h0 : ∀ a, r ≠ .terminal a .start)
    (hon : OnRim c q (q.address c)) : AffineOn c fun x P m => consumerPos c q x P m - rimPos x (q.address c) (slot c q x P m) := by
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact .empty (fun x P m h => hex ⟨x, P, m, h⟩) _
  obtain ⟨x0, P0, m0, hx0⟩ := hex
  obtain ⟨r', hr', ha, h1, h2, h3⟩ := row_consumer hq hx0
  obtain rfl := Option.some.inj (hi.symm.trans hr')
  have hmv : moves r = true := by
    cases r with
    | central a b => rw [P1647.interface_eq x0 P0 hi] at h3; simp [MosaicPiece.inputs, request_eq] at h3
    | fresh a => rw [P1647.interface_eq x0 P0 hi] at h3; simp [MosaicPiece.inputs, request_eq] at h3
    | _ => rfl
  have hex : explores r = true := by
    cases r with
    | terminal a t => cases t <;> first | rfl | exact absurd rfl (h0 a)
    | central _ _ => cases hmv
    | fresh _ => cases hmv
    | _ => rfl
  have hK : Known c r.address := ⟨r, List.mem_of_getElem? hi, List.prefix_rfl⟩
  rw [← ha]
  set hd : Prop := ((chartInterface x0 P0 c.key.requests m0 q.consumer).head?).map Prod.fst = some (slot c q x0 P0 m0) with hhd
  refine (gap_affine (y := q.consumer.2.2) (rt := slot c q x0 P0 m0 ∈ rightAt x0 r.address) (lt := rimPos x0 r.address (slot c q x0 P0 m0) < sourceAt x0 r.address)
    (hL.source _ hK (.inl ⟨r, List.mem_of_getElem? hi, rfl, hex⟩)) (hL.perimeter _ hK) (grow_affine hL hi hmv .left) (grow_affine hL hi hmv .right)
    (lack_affine (q := q) hL hi hd)).congr fun x P m hx => ?_
  have hlift := hLi q hq _ _ _ _ _ _ hx0 hx
  obtain ⟨g1, g2, g3, g4, g5⟩ := consumer_read hq hx hi h0 (hd := hd) hlift.head
  have := rim_read g1 g2 h2 g3 g4 g5 (ha ▸ hon x P m hx)
  have hlt := hlift.lift r.address (ha ▸ List.prefix_rfl) (ha ▸ hon _ _ _ hx0) fun h => h0 _ (Option.some.inj (hi.symm.trans h.1))
  rw [propext hlt.1, propext hlt.2]
  exact this

end CriticalFK.P1793
