import CriticalFK.P2070Kept
import CriticalFK.P1793

/-! P2070: `ConsumerStep`, after `P1793`: from the rim of the consuming caller, or from the source, to the consumer, for two codes. A slot stands once in every interface (`Kin.once`), so a terminal at `.start` reads
the slot 0 of a rim at position 0 (`P1793.twice` is not needed). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 P872 P873 P1649 P1514 P866 P1793
open P865 (pieces_get pieceAt request_eq firstAt firstAt_eq isRing ring_jump adm_of)

variable {c c' : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {i j v s : ℕ} {a a' n n' : S12.Address} {r r' : MosaicRequest} {q : Row}

theorem head_mate (hL : Lifts c) (hL2 : Lifts2 c c') (hq : q.In c) {hd : Prop} {x0 P0 m0} (h0 : c.Realized x0 P0 m0)
    (h : hd = (((chartInterface x0 P0 c.key.requests m0 q.consumer).head?).map Prod.fst = some (slot c q x0 P0 m0))) :
    (∀ x P m, c.Realized x P m → (hd ↔ ((chartInterface x P c.key.requests m q.consumer).head?).map Prod.fst = some (slot c q x P m))) ∧
      ∀ x P m, c'.Realized x P m → (hd ↔ ((chartInterface x P c'.key.requests m q.consumer).head?).map Prod.fst = some (slot c' q x P m)) := by
  rw [h]
  exact ⟨fun x P m hx => (hL q hq _ _ _ _ _ _ h0 hx).head, fun x P m hx => (hL2 q hq _ _ _ _ _ _ h0 hx).head⟩

theorem consumer_moves (hx : c.Realized x P m) (hq : q.In c) (hr : (reqs c)[q.consumer.1]? = some r) : moves r = true := by
  obtain ⟨r', hr', ha, h1, hy, hcv⟩ := row_consumer hq hx
  cases r with
  | central a b => rw [P1647.interface_eq x P hr] at hcv; simp [MosaicPiece.inputs, request_eq] at hcv
  | fresh a => rw [P1647.interface_eq x P hr] at hcv; simp [MosaicPiece.inputs, request_eq] at hcv
  | _ => rfl

theorem grow_twin (led : Ledger2 c c') (hi : (reqs c)[i]? = some r) (hi' : (reqs c')[i]? = some r') (hr : moves r = true) (hr' : moves r' = true) (s : F14.Side) :
    TwinOn c c' (grow c r.address i s) (grow c' r'.address i s) :=
  (led.before i r r' s hi hi' hr).congr (fun x P m hx => by rw [(P1803.ends (adm_of hx.1) hi hr).1, side_cast, side_cast]; rfl)
    fun x P m hx => by rw [(P1803.ends (adm_of hx.1) hi' hr').1, side_cast, side_cast]; rfl

theorem lack_twin (K : Kin c c') (led : Ledger2 c c') (hi : (reqs c)[q.consumer.1]? = some r) (hi' : (reqs c')[q.consumer.1]? = some r') (hd : Prop) : TwinOn c c' (lack c q r hd) (lack c' q r' hd) := by
  have hsr := (K.form.form _ _ _ hi hi').1
  have hb : (∃ a ε, r = .bridge a ε) ↔ ∃ a ε, r' = .bridge a ε := by
    constructor
    · rintro ⟨a, ε, rfl⟩; cases r' <;> first | exact hsr.elim | exact ⟨_, _, rfl⟩
    · rintro ⟨a, ε, rfl⟩; cases r <;> first | exact hsr.elim | exact ⟨_, _, rfl⟩
  unfold lack
  by_cases h : (∃ a ε, r = .bridge a ε) ∧ ¬ hd
  swap
  · simp only [h, (and_congr_left' hb).not.1 h, ite_false]; exact .const 0
  have h' := (and_congr_left' hb).1 h
  simp only [h, h', not_false_eq_true, and_self, ite_true]
  obtain ⟨⟨a, ε, rfl⟩, -⟩ := h
  obtain ⟨⟨a', ε', rfl⟩, -⟩ := h'
  have val : ∀ {c : FiniteChartCode} {a ε}, (reqs c)[q.consumer.1]? = some (.bridge a ε) → ∀ x P m, c.Realized x P m →
      (P965.sideLen x a (firstAt x P m (reqs c) q.consumer.1) (sd q.consumer.2.2) : ℤ) - P965.sideLen x a (firstAt x P m (reqs c) q.consumer.1 + 1) (sd q.consumer.2.2) - 1 =
      (P866.sideLen ((piece c x P m q.consumer.1).bind (·.before)) (sd q.consumer.2.2) - P866.sideLen (mosaicState x a 0) (sd q.consumer.2.2)) -
        (P866.sideLen ((piece c x P m q.consumer.1).bind (·.after)) (sd q.consumer.2.2) - P866.sideLen (mosaicState x a 0) (sd q.consumer.2.2)) - 1 := by
    intro c a ε hi x P m hx
    have A := adm_of hx.1
    obtain ⟨-, -, -, -, -, -, -, -, hl⟩ := P1683.jump_data A hi rfl rfl
    rw [(P1803.ends A hi rfl).1, (P1803.ends A hi rfl).2, side_cast, side_cast, side_cast, hl]
    change _ = _ - ((P965.sideLen x a _ _ : ℤ) - _) - 1
    simp only [MosaicRequest.address]
    ring
  exact (((led.before _ _ _ (sd q.consumer.2.2) hi hi' rfl).sub (led.after _ _ _ (sd q.consumer.2.2) hi hi' rfl)).sub (.const 1)).congr (val hi) (val hi')

theorem gap_twin {y : ℕ} {rt lt : Prop} {S R Dl Dr δ S' R' Dl' Dr' δ' : Obs} (hS : TwinOn c c' S S') (hR : TwinOn c c' R R') (h1 : TwinOn c c' Dl Dl') (h2 : TwinOn c c' Dr Dr') (h3 : TwinOn c c' δ δ') :
    TwinOn c c' (fun x P m => gap y rt lt (S x P m) (R x P m) (Dl x P m) (Dr x P m) (δ x P m)) fun x P m => gap y rt lt (S' x P m) (R' x P m) (Dl' x P m) (Dr' x P m) (δ' x P m) := by
  unfold gap
  refine (TwinOn.sub ?_ hS).add ?_
  · split_ifs
    · exact h3.neg
    · exact h3
  · split_ifs
    · exact h2.neg.sub (.const 0)
    · exact h2.neg.sub hR
    · exact h1.add hR
    · exact h1.add (.const 0)

/-- **From the rim, consumer no terminal at `.start`.** -/
theorem moving_twin (K : Kin c c') (hLi : Lifts c) (hL2 : Lifts2 c c') (led : Ledger2 c c') (hq : q.In c) (hi : (reqs c)[q.consumer.1]? = some r) (h0 : ∀ a, r ≠ .terminal a .start)
    (hon : OnRim c q (q.address c)) : TwinOn c c' (fun x P m => consumerPos c q x P m - rimPos x (q.address c) (slot c q x P m)) fun x P m => consumerPos c' q x P m - rimPos x (q.address c') (slot c' q x P m) := by
  obtain ⟨x0, P0, m0, hx0⟩ := K.real
  obtain ⟨r2, hr2, ha, h1, h2, h3⟩ := row_consumer hq hx0
  obtain rfl := Option.some.inj (hi.symm.trans hr2)
  obtain ⟨r', hi', hsr, -⟩ := form_get K.form hi
  have hq' := K.row_in hq
  have hmv := consumer_moves hx0 hq hi
  have hmv' : moves r' = true := by rw [SR.moves hsr]; exact hmv
  have hex : explores r = true := by
    cases r with
    | terminal a t => cases t <;> first | rfl | exact absurd rfl (h0 a)
    | central _ _ => cases hmv
    | fresh _ => cases hmv
    | _ => rfl
  have h0' : ∀ a, r' ≠ .terminal a .start := by
    rintro a rfl
    cases r <;> first | exact hsr.elim | skip
    rename_i b t
    cases t <;> first | exact (h0 _ rfl) | exact hsr.elim
  have M : Mate c c' (q.address c) (q.address c') := K.adr (consumer_lt hq hx0)
  have Mr := mate_address K.form hi hi'
  have ha' : r'.address = q.address c' := (mate_inj K.form Mr M).1 ha
  have hon' := on_mate K hL2 hq M List.prefix_rfl hon
  rw [← ha, ← ha']
  set hd : Prop := ((chartInterface x0 P0 c.key.requests m0 q.consumer).head?).map Prod.fst = some (slot c q x0 P0 m0) with hhd
  obtain ⟨d1, d2⟩ := head_mate hLi hL2 hq hx0 hhd
  refine (gap_twin (y := q.consumer.2.2) (rt := slot c q x0 P0 m0 ∈ rightAt x0 r.address) (lt := rimPos x0 r.address (slot c q x0 P0 m0) < P866.sourceAt x0 r.address)
    (led.source _ _ Mr (.inl ⟨r, List.mem_of_getElem? hi, rfl, hex⟩)) (led.perimeter _ _ Mr) (grow_twin led hi hi' hmv hmv' .left) (grow_twin led hi hi' hmv hmv' .right)
    (lack_twin (q := q) K led hi hi' hd)).congr (fun x P m hx => ?_) fun x P m hx => ?_
  · have hlift := hLi q hq _ _ _ _ _ _ hx0 hx
    obtain ⟨g1, g2, g3, g4, g5⟩ := consumer_read hq hx hi h0 (hd := hd) (d1 x P m hx)
    have := rim_read g1 g2 h2 g3 g4 g5 (ha ▸ hon x P m hx)
    have hlt := hlift.lift r.address (ha ▸ List.prefix_rfl) (ha ▸ hon _ _ _ hx0) fun h => h0 _ (Option.some.inj (hi.symm.trans h.1))
    rw [propext hlt.1, propext hlt.2]
    exact this
  · obtain ⟨g1, g2, g3, g4, g5⟩ := consumer_read hq' hx hi' h0' (hd := hd) (d2 x P m hx)
    have := rim_read g1 g2 h2 g3 g4 g5 (ha' ▸ hon' x P m hx)
    have hlt := ((hL2 q hq _ _ _ _ _ _ hx0 hx).type _ _ Mr (ha ▸ List.prefix_rfl)).2 (ha ▸ hon _ _ _ hx0) fun h => h0 _ (Option.some.inj (hi.symm.trans h.1))
    rw [propext hlt.1, propext hlt.2]
    exact this

/-! ### Terminals at `.start` -/

/-- One code, a caller which is not fresh: slot 0 of the rim is read at position 0. -/
theorem start_value (hO : P1801.OnceAll c x P m) (hq : q.In c) (hx : c.Realized x P m) (hi : (reqs c)[q.consumer.1]? = some (.terminal (q.address c) .start)) (hf : P866.freshAt x (q.address c) = some false) :
    (((chartInterface x P c.key.requests m q.consumer).head?).map Prod.fst = some (slot c q x P m) ↔ rimPos x (q.address c) (slot c q x P m) = 0) ∧
    (rimPos x (q.address c) (slot c q x P m) = 0 → consumerPos c q x P m - rimPos x (q.address c) (slot c q x P m) = 0) ∧
    (rimPos x (q.address c) (slot c q x P m) ≠ 0 → consumerPos c q x P m - rimPos x (q.address c) (slot c q x P m) = if q.consumer.2.2 = 0 then 0 else -((rim x (q.address c)).length : ℤ)) := by
  obtain ⟨r, hr, ha, h1, h2, h3⟩ := row_consumer hq hx
  obtain ⟨p1, p2, p3, p4, p5⟩ := start_read hx hi hf h2 h3
  have hport : (q.consumer.1, false, q.consumer.2.2) = q.consumer := by rw [← h1]
  rw [hport] at h3 p4 p5
  have hm : q.consumer ∈ P1801.prts c := by
    rw [← hport]; exact List.mem_append_right _ (P1629.port_range (List.getElem?_eq_some_iff.1 hi).1 false h2)
  refine ⟨p5, fun h => ?_, fun h => ?_⟩
  · have hb : (wit c q x P m).2.2 = 0 := congrArg Prod.snd (P1801.once (hO.nodup _ hm) h3 (p4 h) rfl)
    simp [consumerPos, hb, h]
  · rcases h2 with y1 | y1
    · rcases p2 y1 with g | g
      · simp [consumerPos, sgn, y1, g]
      · exact (h g.2).elim
    · rcases p3 y1 with g | g
      · exact (h g.2).elim
      · simp only [consumerPos, sgn, y1, one_ne_zero, ite_false, g.1]; ring

/-- One code, a fresh caller: it is read from its own root. -/
theorem fresh_value (hq : q.In c) (hx : c.Realized x P m) (hi : (reqs c)[q.consumer.1]? = some (.terminal (q.address c) .start)) (hf : P866.freshAt x (q.address c) = some true) :
    consumerPos c q x P m - rimPos x (q.address c) (slot c q x P m) = 0 := by
  obtain ⟨-, -, -, h1, h2, h3⟩ := row_consumer hq hx
  rw [show (q.consumer.1, false, q.consumer.2.2) = q.consumer by rw [← h1], startSafe_of P865.installed c q hq x P m hx _ hi hf] at h3
  rcases h2 with h2 | h2
  · rw [ite_eq_left h2] at h3
    have h4 := List.mk_mem_zipIdx_iff_getElem?.1 h3
    obtain ⟨d, hd, hm⟩ := P1804.caller_of_rim (List.mem_of_getElem? h4)
    rw [P1804.rim_eq hd] at h4
    rw [(P1805.rim_place ⟨d, hd, h4⟩).2]
    simp [consumerPos, sgn, h2]
  · rw [h2, ite_eq_right one_ne_zero] at h3; exact (List.not_mem_nil h3).elim

/-- **From the rim, consumer a terminal at `.start`.** -/
theorem start_twin (K : Kin c c') (hLi : Lifts c) (hL2 : Lifts2 c c') (led : Ledger2 c c') (hq : q.In c) (hi : (reqs c)[q.consumer.1]? = some (.terminal (q.address c) .start)) :
    TwinOn c c' (fun x P m => consumerPos c q x P m - rimPos x (q.address c) (slot c q x P m)) fun x P m => consumerPos c' q x P m - rimPos x (q.address c') (slot c' q x P m) := by
  obtain ⟨x0, P0, m0, hx0⟩ := K.real
  have hq' := K.row_in hq
  have M : Mate c c' (q.address c) (q.address c') := K.adr (consumer_lt hq hx0)
  obtain ⟨r', hi', hsr, -⟩ := form_get K.form hi
  obtain rfl : r' = .terminal (q.address c') .start := by
    have e : r'.address = q.address c' := (mate_inj K.form (mate_address K.form hi hi') M).1 rfl
    cases r' <;> first | exact hsr.elim | skip
    rename_i b t
    cases t <;> first | exact hsr.elim | skip
    exact congrArg (MosaicRequest.terminal · .start) e
  have hK : Known c (q.address c) := ⟨_, List.mem_of_getElem? hi, List.prefix_rfl⟩
  obtain ⟨d0, hd0⟩ := P865.caller_of ((adm_of hx0.1).valid _ _ hi) (by rintro ⟨_, _, h⟩; cases h)
  have fr0 : P866.freshAt x0 (q.address c) = some d0.fresh := by
    unfold P866.freshAt; rw [show mosaicCaller x0 (q.address c) = some d0 from hd0]; rfl
  have fr : ∀ x P m, c.Realized x P m → P866.freshAt x (q.address c) = some d0.fresh := fun x P m hx =>
    ((K.steady.1 _ _ _ _ _ _ hx0 hx).fresh _ hK).symm.trans fr0
  have fr' : ∀ x P m, c'.Realized x P m → P866.freshAt x (q.address c') = some d0.fresh := fun x P m hx => (K.fresh hx0 hx M).symm.trans fr0
  cases hfd : d0.fresh with
  | true =>
    rw [hfd] at fr fr'
    exact (TwinOn.const 0).congr (fun x P m hx => fresh_value hq hx hi (fr x P m hx)) fun x P m hx => fresh_value hq' hx hi' (fr' x P m hx)
  | false =>
    rw [hfd] at fr fr'
    have V := fun x P m (hx : c.Realized x P m) => start_value (K.once x P m hx) hq hx hi (fr x P m hx)
    have V' := fun x P m (hx : c'.Realized x P m) => start_value (K.once' x P m hx) hq' hx hi' (fr' x P m hx)
    have e1 := fun x P m (hx : c.Realized x P m) => ((V _ _ _ hx0).1.symm.trans (hLi q hq _ _ _ _ _ _ hx0 hx).head).trans (V x P m hx).1
    have e2 := fun x P m (hx : c'.Realized x P m) => ((V _ _ _ hx0).1.symm.trans (hL2 q hq _ _ _ _ _ _ hx0 hx).head).trans (V' x P m hx).1
    by_cases h0 : rimPos x0 (q.address c) (slot c q x0 P0 m0) = 0
    · exact (TwinOn.const 0).congr (fun x P m hx => (V x P m hx).2.1 ((e1 x P m hx).1 h0)) fun x P m hx => (V' x P m hx).2.1 ((e2 x P m hx).1 h0)
    · have R := (led.perimeter _ _ M).neg
      by_cases hy : q.consumer.2.2 = 0
      · exact (TwinOn.const 0).congr (fun x P m hx => by rw [(V x P m hx).2.2 fun h => h0 ((e1 x P m hx).2 h), ite_eq_left hy])
          fun x P m hx => by rw [(V' x P m hx).2.2 fun h => h0 ((e2 x P m hx).2 h), ite_eq_left hy]
      · exact R.congr (fun x P m hx => by rw [(V x P m hx).2.2 fun h => h0 ((e1 x P m hx).2 h), ite_eq_right hy])
          fun x P m hx => by rw [(V' x P m hx).2.2 fun h => h0 ((e2 x P m hx).2 h), ite_eq_right hy]

/-! ### Without a rim -/

/-- Beginning and end of a slice of a ring, both codes. -/
theorem slice_twin (K : Kin c c') (hi : (reqs c)[i]? = some r) (hi' : (reqs c')[i]? = some r') (hr : isRing r = true) :
    TwinOn c c' (fun x P m => (P1804.st x P m (reqs c) i : ℤ)) (fun x P m => (P1804.st x P m (reqs c') i : ℤ)) ∧ TwinOn c c' (fun x P m => (P1804.sp x P m (reqs c) i : ℤ)) fun x P m => (P1804.sp x P m (reqs c') i : ℤ) := by
  have hr' : isRing r' = true := ring_same (K.form.form i _ _ hi hi').1 hr
  obtain ⟨S, S', hSc, -, p1, p2⟩ := ring_place2 K (mate_address K.form hi hi') (P865.mem_rings.2 ⟨r, hi, hr, rfl⟩)
  have data : ∀ {c : FiniteChartCode} {r}, (reqs c)[i]? = some r → isRing r = true → ∀ x P m, c.Realized x P m → ∃ (e : PeelEvent (ST1.representative x.2.1.1.1)) (s : F14.Side) (runs : List ℕ),
      (mosaicTrace x r.address)[firstAt x P m (reqs c) i]? = some e ∧ e.step = .face s runs ∧ P1804.st x P m (reqs c) i < P1804.sp x P m (reqs c) i := by
    intro c r hi hr x P m hx
    obtain ⟨-, e, -, s, runs, -, he, -, -, -, hs, hlt, -⟩ := P865.ring_read hr ((adm_of hx.1).valid i r hi)
    rw [← firstAt_eq hi] at he
    exact ⟨e, s, runs, he, hs, by rw [P1804.st_eq hi, P1804.sp_eq hi]; exact hlt⟩
  have h1 : TwinOn c c' (fun x P m => (P1804.st x P m (reqs c) i : ℤ)) (fun x P m => (P1804.st x P m (reqs c') i : ℤ)) := by
    refine (TwinOn.sum S (fun j x P m => P865.outerAt x P m (reqs c) j) (fun j x P m => P865.outerAt x P m (reqs c') j) fun j hj => ?_).congr (fun x P m hx => ?_) fun x P m hx => ?_
    · obtain ⟨r, h1, h2⟩ := hSc j hj
      obtain ⟨r', h3, -⟩ := form_get K.form h1
      exact tw_outer K.form h1 h3 h2
    · obtain ⟨e, s, runs, h1, h2, -⟩ := data hi hr x P m hx; exact (p1 x P m hx e s runs h1 h2).1
    · obtain ⟨e, s, runs, h1, h2, -⟩ := data hi' hr' x P m hx; exact (p2 x P m hx e s runs h1 h2).1
  refine ⟨h1, (h1.add (tw_outer K.form hi hi' (P865.chunk_of_ring hr))).congr (fun x P m hx => ?_) fun x P m hx => ?_⟩
  · obtain ⟨_, _, _, -, -, h⟩ := data hi hr x P m hx; rw [P1804.outer_diff hi h]; ring
  · obtain ⟨_, _, _, -, -, h⟩ := data hi' hr' x P m hx; rw [P1804.outer_diff hi' h]; ring

/-- **One realization**: from the maker of the slot to its consumer, both at the same caller. -/
theorem second_value (hq : q.In c) (hx : c.Realized x P m) (hoff : ∀ a, a <+: q.address c → OffRim c q a) (hr : (reqs c)[q.consumer.1]? = some r) (h0 : ∀ a, r ≠ .terminal a .start) {rs}
    (hrs : (reqs c)[q.source.1]? = some rs) (hms : moves rs = true) (has : rs.address = q.address c) {hd : Prop} (hhd : hd ↔ ((chartInterface x P c.key.requests m q.consumer).head?).map Prod.fst = some (slot c q x P m))
    {σ : F14.Side} {α : ℤ} (hread : Dep x (q.address c) (lastAt x P m (reqs c) q.source.1) σ (α + sn σ * sourcePos c q x P m) (slot c q x P m)) :
    consumerPos c q x P m - sourcePos c q x P m = sn σ * ((grow c r.address q.consumer.1 σ x P m -
      (P866.sideLen ((piece c x P m q.source.1).bind (·.after)) σ - P866.sideLen (mosaicState x rs.address 0) σ)) + α) - sgn q.consumer.2.2 * lack c q r hd x P m := by
  obtain ⟨r2, hr2, ha, -, hy, -⟩ := row_consumer hq hx
  obtain rfl := Option.some.inj (hr.symm.trans hr2)
  obtain ⟨-, -, -, -, -, k1, k2, k3, -⟩ := source_read hq hx hoff
  obtain ⟨H, g2, -, g4, g5⟩ := consumer_read hq hx hr h0 (hd := hd) hhd
  rw [(P1803.ends (adm_of hx.1) hrs hms).2, side_cast, side_cast, has]
  unfold grow
  rw [ha] at H g2 g4 g5 ⊢
  have h2 := dep_move H k1 g2 hread g4
  have hT : ¬ IsT x (q.address c) (firstAt x P m (reqs c) q.consumer.1) (slot c q x P m) := fun h => k3 ((isT_iff H k2 g2).2 h)
  have hcp : consumerPos c q x P m = sgn q.consumer.2.2 * (wit c q x P m).2.2 := rfl
  rw [hcp]
  generalize sourcePos c q x P m = a at *
  generalize lack c q r hd x P m = δ at *
  rcases hy with hy | hy <;> rw [hy] at g5 ⊢ <;> cases σ
  · have := g5.uniq H h2
    simp only [sn, sgn, ite_true] at this ⊢; linarith
  · obtain ⟨h3, h4⟩ := dep_both H g5 h2 hT
    simp only [sn, sgn, ite_true, reduceCtorEq, ite_false] at h4 ⊢; linarith
  · obtain ⟨h3, h4⟩ := dep_both H h2 g5 hT
    simp only [sn, sgn, ite_true, one_ne_zero, ite_false] at h3 ⊢; linarith
  · have := g5.uniq H h2
    simp only [sn, sgn, one_ne_zero, reduceCtorEq, ite_false] at this ⊢; linarith

/-- **From the source.** -/
theorem second_twin (K : Kin c c') (hLi : Lifts c) (hL2 : Lifts2 c c') (led : Ledger2 c c') (hq : q.In c) (hoff : ∀ a, a <+: q.address c → OffRim c q a) :
    TwinOn c c' (fun x P m => consumerPos c q x P m - sourcePos c q x P m) fun x P m => consumerPos c' q x P m - sourcePos c' q x P m := by
  obtain ⟨x0, P0, m0, hx0⟩ := K.real
  have hq' := K.row_in hq
  have M : Mate c c' (q.address c) (q.address c') := K.adr (consumer_lt hq hx0)
  have hoff' : ∀ a, a <+: q.address c' → OffRim c' q a := fun b hb x P m hx h => by
    have M' := mate_symm K.symm.form (mate_prefix K.symm.form (mate_symm K.form M) hb)
    have hb0 := (prefix_iff K.form M M').2 hb
    exact hoff _ hb0 _ _ _ hx0 ((((hL2 q hq _ _ _ _ _ _ hx0 hx).type _ b M' hb0).1).2 h)
  obtain ⟨r, hr, ha, h1, hy, -⟩ := row_consumer hq hx0
  obtain ⟨rs, hrs, has, hms, hstart, -, -, -, hkind⟩ := source_read hq hx0 hoff
  obtain ⟨r', hr', hsr, -⟩ := form_get K.form hr
  obtain ⟨rs', hrs', hss, -⟩ := form_get K.form hrs
  have has' : rs'.address = q.address c' := (mate_inj K.form (mate_address K.form hrs hrs') M).1 has
  have hms' : moves rs' = true := by rw [SR.moves hss]; exact hms
  have h0 : ∀ a, r ≠ .terminal a .start := by
    rintro a rfl
    exact hstart (by rw [hr, ← ha]; rfl)
  have h0' : ∀ a, r' ≠ .terminal a .start := by
    rintro a rfl
    cases r <;> first | exact hsr.elim | skip
    rename_i b t
    cases t <;> first | exact (h0 _ rfl) | exact hsr.elim
  have hmv := consumer_moves hx0 hq hr
  have hmv' : moves r' = true := by rw [SR.moves hsr]; exact hmv
  set hd : Prop := ((chartInterface x0 P0 c.key.requests m0 q.consumer).head?).map Prod.fst = some (slot c q x0 P0 m0) with hhd
  obtain ⟨d1, d2⟩ := head_mate hLi hL2 hq hx0 hhd
  -- side and offset of the maker
  obtain ⟨σ, α, α', hα, hread, hread'⟩ : ∃ (σ : F14.Side) (α α' : Obs), TwinOn c c' α α' ∧ (∀ x P m, c.Realized x P m →
      Dep x (q.address c) (lastAt x P m (reqs c) q.source.1) σ (α x P m + sn σ * sourcePos c q x P m) (slot c q x P m)) ∧ ∀ x P m, c'.Realized x P m →
      Dep x (q.address c') (lastAt x P m (reqs c') q.source.1) σ (α' x P m + sn σ * sourcePos c' q x P m) (slot c' q x P m) := by
    rcases hkind with ⟨k1, -⟩ | ⟨k1, e0, k2, -⟩
    · have k1' : isRing rs' = false := by
        cases h : isRing rs' with
        | false => rfl
        | true => rw [ring_same (P2070.sameRequest_symm hss) h] at k1; cases k1
      refine ⟨sd q.source.2.2, fun _ _ _ => 0, fun _ _ _ => 0, .const 0, fun x P m hx => ?_, fun x P m hx => ?_⟩
      · obtain ⟨rs1, h1, -, -, -, -, -, -, h2 | h2⟩ := source_read hq hx hoff
        · rw [zero_add]; exact h2.2
        · obtain rfl := Option.some.inj (hrs.symm.trans h1)
          rw [k1] at h2; cases h2.1
      · obtain ⟨rs1, h1, -, -, -, -, -, -, h2 | h2⟩ := source_read hq' hx hoff'
        · rw [zero_add]; exact h2.2
        · obtain rfl := Option.some.inj (hrs'.symm.trans h1)
          rw [k1'] at h2; cases h2.1
    · have k1' : isRing rs' = true := ring_same hss k1
      obtain ⟨g1, g2⟩ := slice_twin K hrs hrs' k1
      refine ⟨e0.step.side, fun x P m => ((if e0.step.side = .left then P1804.st x P m (reqs c) q.source.1 else P1804.sp x P m (reqs c) q.source.1 : ℕ) : ℤ) - 1,
        fun x P m => ((if e0.step.side = .left then P1804.st x P m (reqs c') q.source.1 else P1804.sp x P m (reqs c') q.source.1 : ℕ) : ℤ) - 1,
        TwinOn.sub ?_ (.const 1), fun x P m hx => ?_, fun x P m hx => ?_⟩
      · split_ifs
        · exact g1
        · exact g2
      · obtain ⟨rs1, h1, -, -, -, -, -, -, h2 | ⟨-, e, h2, h3⟩⟩ := source_read hq hx hoff
        · obtain rfl := Option.some.inj (hrs.symm.trans h1)
          rw [k1] at h2; cases h2.1
        · have := (K.steady.1 _ _ _ _ _ _ hx0 hx).side _ _ hrs (ring_jump k1).1
          rw [k2, h2] at this
          have hs : e0.step.side = e.step.side := by simpa using this
          rw [hs]; exact h3
      · obtain ⟨rs1, h1, -, -, -, -, -, -, h2 | ⟨-, e, h2, h3⟩⟩ := source_read hq' hx hoff'
        · obtain rfl := Option.some.inj (hrs'.symm.trans h1)
          rw [k1'] at h2; cases h2.1
        · have := (K.walk _ _ _ _ _ _ hx0 hx).side _ _ hrs (ring_jump k1).1
          rw [k2, h2] at this
          have hs : e0.step.side = e.step.side := by simpa using this
          rw [hs]; exact h3
  have hD := (grow_twin led hr hr' hmv hmv' σ).sub (led.after _ _ _ σ hrs hrs' hms)
  refine (((hD.add hα).sgn (if σ = .left then 0 else 1)).sub ((lack_twin (q := q) K led hr hr' hd).sgn q.consumer.2.2)).congr (fun x P m hx => ?_) fun x P m hx => ?_
  · refine (second_value hq hx hoff hr h0 hrs hms has (d1 x P m hx) (hread x P m hx)).trans ?_
    cases σ <;> rfl
  · refine (second_value hq' hx hoff' hr' h0' hrs' hms' has' (d2 x P m hx) (hread' x P m hx)).trans ?_
    cases σ <;> rfl

/-- **The consumer**, both codes. -/
theorem consumerStep : ConsumerStep := by
  intro c c' K hL _ hL2 led q hq
  refine ⟨fun hon => ?_, fun hoff => second_twin K hL hL2 led hq hoff⟩
  obtain ⟨x0, P0, m0, hx0⟩ := K.real
  obtain ⟨r, hr, ha, -⟩ := row_consumer hq hx0
  by_cases h0 : ∃ a, r = .terminal a .start
  · obtain ⟨a, rfl⟩ := h0
    obtain rfl : a = q.address c := ha
    exact start_twin K hL hL2 led hq hr
  · exact moving_twin K hL hL2 led hq hr (fun a h => h0 ⟨a, h⟩) hon

end CriticalFK.P2070
#print axioms CriticalFK.P2070.consumerStep
