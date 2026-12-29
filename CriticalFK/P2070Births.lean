import CriticalFK.P2070Zero
import CriticalFK.P1803
import CriticalFK.P1805

/-! P2070: the ledger of two codes, first part: perimeters at birth (`perimeter2`), sources (`source2`), terminal sizes (`terminal2`). Models: `P865.aff_birth`, `P1803Birth`, `P865.terminal_row`.
A child is born at the same jump in both codes (`TwinWalk.born`), so its size is the same cut or the sum of the inner sides of the same slices. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 P866 P1649 P872 P873 P1514
open P865 (firstAt firstAt_eq request_eq adm_of isRing isBridge Adm Occurs rings mem_rings centrals mem_centrals outerAt innerAt cutAt Served Chained bridgesOf sweepAt chunk_of_ring cutAt_eq ring_lengths)

variable {c c' : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {i j k v v' w : ℕ} {a a' b b' n n' : S12.Address} {r r' : MosaicRequest}

theorem rings_eq (K : Kin c c') (hM : Mate c c' n n') : rings (P865.reqs c') n' = rings (P865.reqs c) n :=
  Finset.ext fun _ => ⟨ring_mate K.symm (mate_symm K.form hM), ring_mate K hM⟩

theorem centrals_eq (K : Kin c c') : centrals (P865.reqs c') = centrals (P865.reqs c) := by
  have key : ∀ {c c'}, Kin c c' → ∀ i, i ∈ centrals (P865.reqs c) → i ∈ centrals (P865.reqs c') := fun {c c'} K i h => by
    obtain ⟨t, u, h⟩ := mem_centrals.1 h
    obtain ⟨r', k1, k2, -⟩ := form_get K.form h
    cases r' <;> first | exact k2.elim | exact mem_centrals.2 ⟨_, _, k1⟩
  exact Finset.ext fun i => ⟨key K.symm i, key K i⟩

/-- **The size of a child, from the jump which cuts it off.** -/
theorem born_length (hx : c.Realized x P m) (hi : (P865.reqs c)[i]? = some r) (hj : r.isJump = true) (hB : Born c x P m i b) :
    (isRing r = false → ((rim x b).length : ℤ) = cutAt x P m c.key.requests i) ∧
    (isRing r = true → ((rim x b).length : ℤ) = ∑ k ∈ (rings (P865.reqs c) r.address).filter (fun k => firstAt x P m (P865.reqs c) k = firstAt x P m (P865.reqs c) i), innerAt x P m (P865.reqs c) k) := by
  have A : Adm x P (P865.reqs c) m := adm_of hx.1
  obtain ⟨e, d, h1, h2, h3⟩ := hB
  obtain ⟨d1, z, e1, k1, -, k2, -, k3, -⟩ := P1683.jump_data A hi rfl hj
  obtain rfl : e = e1 := by
    rw [jumpEvent, P1803.piece_eq hi, Option.bind_some, k3] at h1; exact (Option.some.inj h1).symm
  have hl : ((rim x b).length : ℤ) = e.child.filling.1 := by
    unfold rim
    rw [h2]
    simp only [Option.map_some, Option.getD_some]
    have := congrArg List.length h3
    simp only [EmbeddedDisk.key, List.length_cons, List.length_mergeSort, P656.boundary_length] at this
    rw [P656.boundary_length]; omega
  rw [hl]
  obtain ⟨s1, s2⟩ := P865.child_size k2
  rcases P865.jump_kind A hi hj rfl k2 with ⟨⟨s, l, hs⟩, -, hr⟩ | ⟨⟨s, runs, hs⟩, -, hr⟩
  · exact ⟨fun _ => by rw [cutAt_eq hi k3 hs, s1 _ _ hs], fun h => absurd (hr.symm.trans h) (by simp)⟩
  · exact ⟨fun h => absurd (hr.symm.trans h) (by simp), fun _ => by rw [(ring_lengths A (mem_rings.2 ⟨r, hi, hr, rfl⟩) k2 hs).2, s2 _ _ hs]⟩

theorem root_length (hx : c.Realized x P m) {r} (hr : r ∈ P865.reqs c) : ((rim x []).length : ℤ) = ∑ i ∈ centrals (P865.reqs c), outerAt x P m (P865.reqs c) i ∧
    ((rim x [0]).length : ℤ) = ∑ i ∈ centrals (P865.reqs c), innerAt x P m (P865.reqs c) i := by
  obtain ⟨pair, hp⟩ := P1803.roots hx hr
  obtain ⟨h1, h2⟩ := P865.central_lengths (adm_of hx.1) hp
  rw [h1, h2, ← (P874.central_split x hp).2.1, ← (P874.central_split x hp).2.2.1]
  constructor
  · simp only [rim, mosaicCaller, hp, freshCaller, Option.map_some, Option.getD_some, P866.rim]
    exact_mod_cast P656.boundary_length pair.1
  · simp only [rim, mosaicCaller, hp, freshCaller, descendMosaicCaller, Option.map_some, Option.getD_some]
    exact_mod_cast P656.boundary_length pair.2

/-- **Perimeters**, clause `perimeter` of `Ledger2`. -/
theorem perimeter2 (K : Kin c c') (hM : Mate c c' a a') : TwinOn c c' (fun x _ _ => ((rim x a).length : ℤ)) fun x _ _ => ((rim x a').length : ℤ) := by
  have hcen : ∀ i ∈ centrals (P865.reqs c), ∃ r r', (P865.reqs c)[i]? = some r ∧ (P865.reqs c')[i]? = some r' ∧ r.isChunk = true := by
    intro i hi
    obtain ⟨t, u, h⟩ := mem_centrals.mp hi
    obtain ⟨r', k1, -⟩ := form_get K.form h
    exact ⟨_, _, h, k1, rfl⟩
  obtain ⟨r1, hr1, -⟩ := id hM.known
  obtain ⟨r2, hr2, -⟩ := id (mate_symm K.form hM).known
  rcases P865.child_cases a with rfl | rfl | ⟨n, s, rfl⟩
  · obtain rfl := mate_nil K hM
    refine (TwinOn.sum (centrals (P865.reqs c)) (fun i x P m => outerAt x P m (P865.reqs c) i) (fun i x P m => outerAt x P m (P865.reqs c') i) fun i hi => ?_).congr
      (fun x P m hR => (root_length hR hr1).1) fun x P m hR => by rw [← centrals_eq K]; exact (root_length hR hr2).1
    obtain ⟨r, r', h1, h2, h3⟩ := hcen i hi
    exact tw_outer K.form h1 h2 h3
  · obtain rfl := mate_red K hM
    refine (TwinOn.sum (centrals (P865.reqs c)) (fun i x P m => innerAt x P m (P865.reqs c) i) (fun i x P m => innerAt x P m (P865.reqs c') i) fun i hi => ?_).congr
      (fun x P m hR => (root_length hR hr1).2) fun x P m hR => by rw [← centrals_eq K]; exact (root_length hR hr2).2
    obtain ⟨r, r', h1, h2, h3⟩ := hcen i hi
    exact tw_inner K.form h1 h2 h3
  obtain ⟨x0, P0, m0, h0⟩ := K.real
  have hne : child n s ≠ [] := fun h => by simpa [child_length] using congrArg List.length h
  have hocc : Occurs (P865.reqs c) (child n s) := (P1803.known_cases hM.known).resolve_left hne
  obtain ⟨i, r, hi, hj, hra, hB⟩ := P1805.first_born h0 K.normal.chains hocc (hocc.up (.single ⟨s, rfl⟩))
  obtain ⟨r', hi', hsr, -⟩ := form_get K.form hi
  have hj' : r'.isJump = true := by rw [SR.jump hsr]; exact hj
  have hB1 : ∀ x P m, c.Realized x P m → Born c x P m i (child n s) := fun x P m hx => ((K.steady.1 _ _ _ _ _ _ h0 hx).born i r _ hi hj hM.known).1 hB
  have hB2 : ∀ x P m, c'.Realized x P m → Born c' x P m i a' := fun x P m hx => by
    obtain ⟨j, t, t', l, g1, g2, g3, g4, g5⟩ := hM
    have := (K.walk _ _ _ _ _ _ h0 hx).born i r j t t' l hi hj g1 g2 g3
    rw [← g4, ← g5] at this
    exact this.1 hB
  have hMr := mate_address K.form hi hi'
  by_cases hg : isRing r = true
  · have hg' : isRing r' = true := ring_same hsr hg
    have hm : i ∈ rings (P865.reqs c) r.address := mem_rings.2 ⟨r, hi, hg, rfl⟩
    refine (TwinOn.sum ((rings (P865.reqs c) r.address).filter fun k => firstAt x0 P0 m0 (P865.reqs c) k = firstAt x0 P0 m0 (P865.reqs c) i)
      (fun i x P m => innerAt x P m (P865.reqs c) i) (fun i x P m => innerAt x P m (P865.reqs c') i) fun k hk => ?_).congr (fun x P m hR => ?_) fun x P m hR => ?_
    · obtain ⟨t, h1, h2, -⟩ := mem_rings.1 (Finset.mem_filter.1 hk).1
      obtain ⟨t', h3, -⟩ := form_get K.form h1
      exact tw_inner K.form h1 h3 (chunk_of_ring h2)
    · rw [(born_length hR hi hj (hB1 x P m hR)).2 hg]
      exact Finset.sum_congr (Finset.filter_congr fun k hk => (P1804.same_first (K.steady.1 _ _ _ _ _ _ hR h0) hm hk)) fun _ _ => rfl
    · rw [(born_length hR hi' hj' (hB2 x P m hR)).2 hg', rings_eq K hMr]
      exact Finset.sum_congr (Finset.filter_congr fun k hk => (first_two (K.walk _ _ _ _ _ _ h0 hR) hm hk).symm) fun _ _ => rfl
  · have hg0 : isRing r = false := by simpa using hg
    have hg' : isRing r' = false := by cases r <;> cases r' <;> first | rfl | exact hsr.elim | exact absurd rfl hg
    have hbr : ∃ n ε, r = .bridge n ε := P1803.bridge_of hj hg
    obtain ⟨n1, ε, rfl⟩ := hbr
    cases r' <;> first | exact hsr.elim | skip
    exact (tw_bridge K.form hi hi').congr (fun x P m hR => (born_length hR hi hj (hB1 x P m hR)).1 hg0) fun x P m hR => (born_length hR hi' hj' (hB2 x P m hR)).1 hg'

theorem zero_source (hf : P866.freshAt x a = some false) : sourceAt x a = 0 := by
  unfold P866.sourceAt
  unfold P866.freshAt at hf
  cases hd : mosaicCaller x a with
  | none => rfl
  | some d => rw [hd] at hf; simp [P1803.source_zero hd (Option.some.inj hf)]

/-- **Sources**, clause `source` of `Ledger2`. -/
theorem source2 (K : Kin c c') (hM : Mate c c' a a') (h : (∃ r ∈ reqs c, r.address = a ∧ explores r = true) ∨ ∀ x P m, c.Realized x P m → freshAt x a = some false) :
    TwinOn c c' (fun x _ _ => sourceAt x a) fun x _ _ => sourceAt x a' := by
  obtain ⟨x0, P0, m0, h0⟩ := K.real
  obtain ⟨x1, P1, m1, h1⟩ := K.real'
  by_cases hf0 : freshAt x0 a = some true
  · obtain ⟨r, hr, hra, he⟩ := h.resolve_right fun h => by have := h x0 P0 m0 h0; rw [hf0] at this; cases this
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    obtain ⟨r', hi', hsr, -⟩ := form_get K.form hi
    have hra' : r'.address = a' := (mate_inj K.form (mate_address K.form hi hi') hM).1 hra
    have mem : ∀ {c : FiniteChartCode} {a : S12.Address}, (a, 0) ∈ c.key.marks → S12.CoordinateKey.freshMark (Encodable.encode a) 0 ∈ c.key.schema.first := fun {c a} h =>
      List.mem_append_right _ (List.mem_map.2 ⟨(a, 0), h, rfl⟩)
    exact tw_source hM (mem (P1803.fresh_source h0 hr hra he hf0))
      (mem (P1803.fresh_source h1 (List.mem_of_getElem? hi') hra' (by rw [SR.explores hsr]; exact he) (by rw [← K.fresh h0 h1 hM]; exact hf0)))
  · have nf : freshAt x0 a = none ∨ freshAt x0 a = some false := by
      rcases h2 : freshAt x0 a with _ | _ | _
      · exact .inl rfl
      · exact .inr rfl
      · exact absurd h2 hf0
    have z : ∀ {x : PalmSample} {a : S12.Address}, freshAt x a = none ∨ freshAt x a = some false → sourceAt x a = 0 := fun {x a} h => h.elim
      (fun h => by unfold P866.freshAt at h; unfold P866.sourceAt; cases hd : mosaicCaller x a with | none => rfl | some d => rw [hd] at h; cases h) zero_source
    refine (TwinOn.const 0).congr (fun x P m hR => z ?_) fun x P m hR => z ?_
    · rw [(K.steady.1 _ _ _ _ _ _ hR h0).fresh a hM.known]; exact nf
    · rw [← K.fresh h0 hR hM]; exact nf

/-! ### Terminals -/

theorem chain_sweeps (h : Served (P865.reqs c) a I J) : ∀ j ∈ I, ∃ r, (P865.reqs c)[j]? = some r ∧ r.isSweep = true := by
  have key : ∀ {t I J}, Chained (P865.reqs c) a t I J → ∀ j ∈ I, ∃ r, (P865.reqs c)[j]? = some r ∧ r.isSweep = true := by
    intro t S J h
    induction h with
    | nil => simp
    | sweep _ h ih =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨_, h, rfl⟩
      · exact ih j hj
    | jump _ _ _ _ ih => exact ih
  obtain ⟨_, _, _, h⟩ := h
  exact fun j hj => key h j hj

/-- **One code**: the size of a terminal disk. -/
theorem terminal_value (hx : c.Realized x P m) {t} (hi : (P865.reqs c)[i]? = some (.terminal a t)) (hS : Served (P865.reqs c) a I J) :
    slotRowValue c.key x P m (.terminal i) = some (((rim x a).length : ℤ) + (I.map (sweepAt x P m (P865.reqs c))).sum +
      (-(∑ j ∈ bridgesOf (P865.reqs c) J, cutAt x P m c.key.requests j) + ∑ j ∈ rings (P865.reqs c) a, outerAt x P m (P865.reqs c) j + -(2 * (J.length : ℤ)))) := by
  have A : Adm x P (P865.reqs c) m := adm_of hx.1
  obtain ⟨i', t', hi', hch⟩ := id hS
  have htt : i' = i := P865.terminal_unique A hi' hi
  subst htt
  obtain rfl : t' = t := by
    have := Option.some.inj (hi'.symm.trans hi); injection this
  obtain ⟨d, D, hd, hD, hsize⟩ := P865.terminal_size A.toFine hi hch
  have h3 : slotRowValue c.key x P m (.terminal i') = some (D.1 : ℤ) := by
    simp only [slotRowValue, P865.pieces_get, P865.pieceAt, show (mosaicRequests c.key.requests)[i']? = _ from hi, Option.map_some, Option.bind_some]
    rw [show (readMosaicPiece x P (mosaicRequests c.key.requests) m i' (MosaicRequest.terminal a t')).terminalDisk = some D from hD]
    rfl
  rw [h3, hsize, P865.jump_total A hS]
  have h4 : ((rim x a).length : ℤ) = d.disk.filling.1 := by simp [rim, hd, P656.boundary_length]
  rw [h4]
  congr 1

theorem bridges_eq (K : Kin c c') (J : List ℕ) : bridgesOf (P865.reqs c') J = bridgesOf (P865.reqs c) J := by
  unfold bridgesOf
  congr 1
  refine List.filter_congr fun j _ => ?_
  cases h : (P865.reqs c)[j]? with
  | none =>
    have : (P865.reqs c')[j]? = none := by rw [List.getElem?_eq_none_iff, show (P865.reqs c').length = _ from K.form.length]; exact List.getElem?_eq_none_iff.1 h
    rw [this]
  | some r =>
    obtain ⟨r', h1, h2, -⟩ := form_get K.form h
    rw [show (P865.reqs c')[j]? = some r' from h1]
    cases r <;> cases r' <;> first | rfl | exact h2.elim

/-- **Terminals**, clause `terminal` of `Ledger2`. -/
theorem terminal2 (K : Kin c c') {b : Fin c.blocks} (hb : .terminal i ∈ c.rows[b]) : ∃ e e', SameExpr (Col c c') e e' ∧ RowCompiles c (.terminal i) e ∧ RowCompiles c' (.terminal i) e' := by
  obtain ⟨x0, P0, m0, h0⟩ := K.real
  obtain ⟨x1, P1, m1, h1⟩ := K.real'
  obtain ⟨a, t, hi⟩ : ∃ a t, (P865.reqs c)[i]? = some (.terminal a t) := by
    obtain ⟨j, h⟩ := piece_row h0 hb (by simp)
    unfold pieceRows at h
    cases hr : (mosaicRequests c.key.requests)[j]? with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      cases r <;> simp [MosaicRequest.isChunk, MosaicRequest.isSweep, retainedTerminal, hr] at h
      subst h
      exact ⟨_, _, hr⟩
  obtain ⟨r', hi', hsr, -⟩ := form_get K.form hi
  cases r' <;> first | exact hsr.elim | skip
  rename_i a' t'
  have M : Mate c c' a a' := mate_address K.form hi hi'
  obtain ⟨I, J, hS⟩ := K.normal.chains a (P865.occurs_terminal hi .refl)
  have hS' := served_mate K.form (marks_separate h1) M hS
  have hsw : TwinOn c c' (fun x P m => (I.map (sweepAt x P m (P865.reqs c))).sum) fun x P m => (I.map (sweepAt x P m (P865.reqs c'))).sum := by
    have : ∀ T : List ℕ, (∀ j ∈ T, j ∈ I) → TwinOn c c' (fun x P m => (T.map (sweepAt x P m (P865.reqs c))).sum) fun x P m => (T.map (sweepAt x P m (P865.reqs c'))).sum := by
      intro T
      induction T with
      | nil => exact fun _ => by simpa using TwinOn.const 0
      | cons j T ih =>
        intro h
        obtain ⟨r, hr, hr'⟩ := chain_sweeps hS j (h j List.mem_cons_self)
        obtain ⟨s, hs, -⟩ := form_get K.form hr
        simp only [List.map_cons, List.sum_cons]
        obtain ⟨k1, k2⟩ := tw_sides K.form hr hs hr'
        refine ((k1.add k2).congr (fun x P m _ => ?_) fun x P m _ => ?_).add (ih fun k hk => h k (List.mem_cons_of_mem _ hk))
        · simp [sweepAt, P865.pieceAt, hr]
        · simp [sweepAt, P865.pieceAt, show (P865.reqs c')[j]? = _ from hs]
    exact this I fun j hj => hj
  have hbr : TwinOn c c' (fun x P m => ∑ j ∈ bridgesOf (P865.reqs c) J, cutAt x P m c.key.requests j) fun x P m => ∑ j ∈ bridgesOf (P865.reqs c) J, cutAt x P m c'.key.requests j :=
    TwinOn.sum _ (fun j x P m => cutAt x P m c.key.requests j) (fun j x P m => cutAt x P m c'.key.requests j) fun j hj => by
      have hb := (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
      cases hr : (P865.reqs c)[j]? with
      | none => simp [hr] at hb
      | some r =>
        obtain ⟨r', k1, k2, -⟩ := form_get K.form hr
        cases r <;> simp_all [isBridge]
        cases r' <;> first | exact k2.elim | skip
        exact tw_bridge K.form hr k1
  have hrg : TwinOn c c' (fun x P m => ∑ j ∈ rings (P865.reqs c) a, outerAt x P m (P865.reqs c) j) fun x P m => ∑ j ∈ rings (P865.reqs c) a, outerAt x P m (P865.reqs c') j :=
    TwinOn.sum _ (fun j x P m => outerAt x P m (P865.reqs c) j) (fun j x P m => outerAt x P m (P865.reqs c') j) fun j hj => by
      obtain ⟨r, h1, h2, -⟩ := mem_rings.mp hj
      obtain ⟨r', h3, -⟩ := form_get K.form h1
      exact tw_outer K.form h1 h3 (chunk_of_ring h2)
  obtain ⟨e, e', h2, h3, h4⟩ := ((perimeter2 K M).add hsw).add ((hbr.neg.add hrg).add (TwinOn.const (-(2 * (J.length : ℤ)))))
  refine ⟨e, e', h2, fun x P m hR => ?_, fun x P m hR => ?_⟩
  · rw [← h3 x P m hR]; exact terminal_value hR hi hS
  · rw [← h4 x P m hR, ← bridges_eq K, ← rings_eq K M]; exact terminal_value hR hi' hS'

end CriticalFK.P2070
#print axioms CriticalFK.P2070.terminal2
