import CriticalFK.P2070Ends

/-! P2070: two codes walk in step (`Walk2`); then the class of a slot fixes its consumer (`eaten2_of`) and its type (`shadow2_of`). After P1801Walk and P1801Shadow. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 P866 P1649 P872 P873 P1514
open P1801 (prts Work Ports endAt adr OnceAll Comm Cover mem_comm once port_lt ports_mem ends_mem above gone_at stop_read inner_pos last_pos Thin act_rim mem_right next_prefix known_of)
open P965 (allEnds endOf sideLen)
open P1800 (labels labels_mem port_mem)
open P1793 (sd)
open P865 (firstAt isRing)

variable {c c' : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {i k v v' : ℕ} {n n' a a' : S12.Address} {r r' : MosaicRequest}

/-- **Two codes walk in step**: `P1801.Walk`. -/
structure Walk2 (c c' : FiniteChartCode) : Prop where
  ops : ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' → ∀ n n', Mate c c' n n' → Ops2 c x P m c' x' P' m' n n'
  start : ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' → ∀ n n', Mate c c' n n' → ((∃ i r, Work c x i r n) ∨ ∃ s, Known c (child n s)) → SameAt2 c x P m c' x' P' m' n n' 0 0
  rims : ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' → ∀ a a', Mate c c' a a' → Rims2 c x P m c' x' P' m' a a'

/-- **The class fixes the consumer.** -/
def Eaten2 (c c' : FiniteChartCode) : Prop :=
  ∀ s t, Ports s t → ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' → ∀ y ∈ Comm c s t x P m, ∀ u ∈ chartInterface x' P' c'.key.requests m' s,
    Near2 c x P m c' x' P' m' s y.1.2 u.2 → ∃ b, (u.1, b) ∈ chartInterface x' P' c'.key.requests m' t

theorem ring_same (h : P1995.SameRequest r r') (hr : isRing r = true) : isRing r' = true := by cases r <;> cases r' <;> first | rfl | exact h.elim | cases hr
theorem not_bridge (h : P1995.SameRequest r r') (hb : ∀ a ε, r ≠ .bridge a ε) : ∀ a ε, r' ≠ .bridge a ε := by
  rintro a ε rfl; cases r <;> first | exact h.elim | exact hb _ _ rfl

/-- Work passes over. -/
theorem work_mate (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (h : Work c x i r n) (hn : Mate c c' n n') : ∃ r', Work c' x' i r' n' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨r', k1, k2, -⟩ := form_get K.form h1
  have hm := mate_address K.form h1 k1
  have hn' : r'.address = n' := (mate_inj K.form hm hn).1 h2
  refine ⟨r', k1, hn', by rw [SR.moves k2]; exact h3, fun h => h4 ?_⟩
  obtain ⟨rfl, hf⟩ := h
  refine ⟨?_, by rw [K.fresh hx hx' hn]; exact hf⟩
  cases r with
  | terminal b t =>
    cases t with
    | start => simpa [MosaicRequest.address] using h2
    | _ => exact k2.elim
  | _ => exact k2.elim

theorem eaten2_of (K : Kin c c') (hW : Walk2 c c') (hC : Cover c) : Eaten2 c c' := by
  intro s t hp x P m x' P' m' hx hx' y hy u hu hN
  have H := K.once _ _ _ hx
  have H' := K.once' _ _ _ hx'
  obtain ⟨⟨v, a⟩, ⟨w, b⟩⟩ := y
  obtain ⟨v', a'⟩ := u
  obtain ⟨h1, h2, h3⟩ := mem_comm.1 hy
  obtain rfl : w = v := h3
  dsimp only at h1 h2 hN ⊢
  obtain ⟨hs, ht⟩ := ports_mem hp (port_lt h1) (port_lt h2)
  have hT : Twin2 c x P m c' x' P' m' w v' := ⟨s, hs, hp.source, a, a', h1, hu, hN⟩
  obtain ⟨i, o, k⟩ := t
  obtain rfl : o = false := hp.consumer
  have hk : k = 0 ∨ k = 1 := hp.consumer_kind
  have ht' := K_mem K ht
  have back : v' ∈ labels x' P' c'.key.requests m' (i, false, k) → ∃ b, (v', b) ∈ chartInterface x' P' c'.key.requests m' (i, false, k) := fun h => by
    obtain ⟨⟨_, b⟩, h4, rfl⟩ := List.mem_map.1 h; exact ⟨b, h4⟩
  by_cases hend : ∃ l, endOf (labels x P c.key.requests m (i, false, k)) l = some w
  · obtain ⟨l, hl⟩ := hend
    exact back (ends_mem ht' (twin_end2 K hx hx' hT hl)).2
  push Not at hend
  have hb := inner_pos hx H ht h2 hend
  obtain ⟨r, hi⟩ : ∃ r, (P865.reqs c)[i]? = some r := ⟨_, List.getElem?_eq_getElem (port_lt h2)⟩
  obtain ⟨r', hi', hsr, -, -⟩ := form_get K.form hi
  have hi' : (P865.reqs c')[i]? = some r' := hi'
  have hma : Mate c c' r.address r'.address := mate_address K.form hi hi'
  have nil : (readMosaicPiece x P (P865.reqs c) m i r).inputs = [] → False := fun h => by
    rw [P1647.interface_eq x P hi] at h2
    simp only [Bool.false_eq_true, ite_false] at h2
    rw [show (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).inputs = [] from h] at h2
    simp at h2
  by_cases hg : r.isSweep = true ∨ isRing r = true
  · have hg' : r'.isSweep = true ∨ isRing r' = true := hg.imp (fun h => by rw [SR.sweep hsr]; exact h) (ring_same hsr)
    obtain ⟨U, G⟩ := gone_at hx hi hg hk
    obtain ⟨U', G'⟩ := gone_at hx' hi' hg' hk
    have hmv : moves r = true := by rcases hg with hg | hg <;> cases r <;> first | rfl | cases hg
    have hnb : ∀ a ε, r ≠ .bridge a ε := by rintro a ε rfl; rcases hg with hg | hg <;> cases hg
    have hnb' := not_bridge hsr hnb
    have hw : Work c x i r r.address := ⟨hi, rfl, hmv, fun h => by rw [h.1] at hg; rcases hg with hg | hg <;> cases hg⟩
    have W := hW.ops _ _ _ _ _ _ hx hx' _ _ hma i r hw
    obtain ⟨g, g1, g2, g3⟩ := G.mem _ _ h2 hb
    -- the last label
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (labels x P c.key.requests m (i, false, k)).getLast? = some ℓ := by
      cases h : (labels x P c.key.requests m (i, false, k)).getLast? with
      | none => rw [List.getLast?_eq_none_iff] at h; exact (List.not_mem_nil (h ▸ List.mem_map.2 ⟨_, h2, rfl⟩ : w ∈ [])).elim
      | some ℓ => exact ⟨ℓ, rfl⟩
    have hsort : (chartInterface x P c.key.requests m (i, false, k)).Pairwise fun u v => u.2 < v.2 := Thin.sorted (P1802.shape hi hnb k)
    have hne : w ≠ ℓ := fun h => hend true (h ▸ hℓ)
    obtain ⟨d, d1, d2⟩ := last_pos hsort hℓ h2 hne
    obtain ⟨h, f1, f2, f3⟩ := G.mem _ _ d1 (by omega)
    obtain ⟨s2, q1, q2, q3⟩ := hC.ops x P m hx i r _ hi rfl hmv ℓ (f1.bd G.alive)
    obtain ⟨ℓ', q4, q5⟩ := end_twin2 K hx hx' q1 q2 q3 ht (l := true) hℓ
    obtain ⟨⟨ℓ1, d'⟩, q6, rfl⟩ := List.mem_map.1 (ends_mem ht' q5).2
    have hd' : d' ≠ 0 := by
      rintro rfl
      have := P1802.zero_head hi' hnb' q6
      have h7 : endOf (labels x' P' c'.key.requests m' (i, false, k)) false = some ℓ1 := by
        change (List.map _ _).head? = _; rw [List.head?_map]; exact this
      have h8 : (labels x P c.key.requests m (i, false, k)).head? = some ℓ := twin_end2 K.symm hx' hx (K.twin_symm q4) h7
      have h9 := P1802.head_zero hx.1 hi hnb (k := k) (v := ℓ) (by rw [← List.head?_map]; exact h8)
      have := congrArg Prod.snd (once (H.nodup _ ht) h9 d1 rfl)
      dsimp only at this; omega
    obtain ⟨h', f1', -, f3'⟩ := G'.mem _ _ q6 hd'
    obtain ⟨g', g1'⟩ := W.side _ _ hT _ _ g1
    have := W.order _ _ _ _ ⟨_, ht, true, hℓ⟩ q4 hT _ _ _ _ _ f1 f1' g1 g1' (by omega)
    exact G'.back (List.ne_nil_of_mem q6) _ _ g1' (above G'.alive G'.lt G'.next f1' g1' this f3')
  · cases r with
    | sweep => exact (hg (.inl rfl)).elim
    | face => exact (hg (.inr rfl)).elim
    | chunk => exact (hg (.inr rfl)).elim
    | central a b => exact (nil rfl).elim
    | fresh a => exact (nil rfl).elim
    | bridge a ε => exact (hb (P1802.bridge_zero hi h2)).elim
    | terminal n t =>
      cases r' with
      | terminal n' t' =>
        have hma : Mate c c' n n' := hma
        have hfr := K.fresh hx hx' hma
        by_cases hf : t = .start ∧ P866.freshAt x n = some true
        · obtain ⟨rfl, hf⟩ := hf
          obtain rfl : t' = .start := by cases t' <;> first | rfl | exact hsr.elim
          have hf' : P866.freshAt x' n' = some true := by rw [← hfr]; exact hf
          obtain ⟨d, hd, hd2⟩ := Option.map_eq_some_iff.1 hf'
          have h4 := P1793.start_rim hx hi hk h2
          have h5 := (hW.rims _ _ _ _ _ _ hx hx' _ _ hma _ _ hT h4).1
          have e := stop_ports (x := x') (P := P') (m := m') hi' k (P874.requestState_zero hd)
          rw [ite_eq_left ⟨rfl, by rw [hd]; exact hd2⟩] at e
          rcases hk with rfl | rfl
          · change v' ∈ rim x' n' at h5
            rw [P1804.rim_eq hd] at h5
            obtain ⟨b', hb'⟩ := List.mem_iff_getElem?.1 h5
            exact ⟨b', by rw [e]; exact List.mk_mem_zipIdx_iff_getElem?.2 hb'⟩
          · have h6 := (P1800.fresh_port hx hi).1 hf
            rw [h6] at h2; cases h2
        · have hw : Work c x i (.terminal n t) n := ⟨hi, rfl, rfl, fun h => hf ⟨by simpa using h.1, h.2⟩⟩
          have hf' : ¬ (t' = .start ∧ P866.freshAt x' n' = some true) := by
            obtain ⟨r1, w1, -, -, w4⟩ := work_mate K hx hx' hw hma
            obtain rfl : r1 = .terminal n' t' := Option.some.inj (w1.symm.trans hi')
            exact fun h => w4 ⟨by rw [h.1], h.2⟩
          obtain ⟨z, z1, z2, -⟩ := stop_read hx hi hf hk
          obtain ⟨z', z1', -, z3'⟩ := stop_read hx' hi' hf' hk
          have W := hW.ops _ _ _ _ _ _ hx hx' _ _ hma i _ hw
          rcases z2 _ _ h2 with h | ⟨-, -, h⟩
          · rcases mem_sideLabels.1 h with ⟨h4, -⟩ | ⟨g, -, h4⟩
            · exact (hb h4).elim
            · obtain ⟨g', z'', h5, h6⟩ := W.side _ _ hT _ _ ⟨z, z1, h4⟩
              cases z1'.symm.trans h5
              have := (List.getElem?_eq_some_iff.1 h6).1
              exact ⟨_, z3' _ _ (mem_sideLabels.2 (.inr ⟨g', Nat.add_sub_cancel' this.le, h6⟩))⟩
          · exact (hend true h).elim
      | _ => exact hsr.elim

/-- A consumed slot at the position 0 has twins at the position 0. -/
theorem zero_twin2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (ht : (i, false, k) ∈ prts c) (hT : Twin2 c x P m c' x' P' m' v v') {b : ℕ}
    (h1 : (v, 0) ∈ chartInterface x P c.key.requests m (i, false, k)) (h2 : (v', b) ∈ chartInterface x' P' c'.key.requests m' (i, false, k)) : b = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, (P865.reqs c)[i]? = some r := ⟨_, List.getElem?_eq_getElem (port_lt h1)⟩
  obtain ⟨r', hr', hsr, -, -⟩ := form_get K.form hr
  have hr' : (P865.reqs c')[i]? = some r' := hr'
  by_cases hb : ∃ a ε, r = .bridge a ε
  · obtain ⟨a, ε, rfl⟩ := hb
    cases r' with
    | bridge a' ε' => exact P1802.bridge_zero hr' h2
    | _ => exact hsr.elim
  · have hb : ∀ a ε, r ≠ .bridge a ε := fun a ε h => hb ⟨a, ε, h⟩
    have h3 : endOf (labels x P c.key.requests m (i, false, k)) false = some v := by
      change (List.map _ _).head? = _; rw [List.head?_map]; exact P1802.zero_head hr hb h1
    have h4 : (List.map Prod.fst (chartInterface x' P' c'.key.requests m' (i, false, k))).head? = some v' := twin_end2 K hx hx' hT h3
    have h5 := P1802.head_zero hx'.1 hr' (not_bridge hsr hb) (k := k) (v := v') (by rw [← List.head?_map]; exact h4)
    exact congrArg Prod.snd (once ((K.once' _ _ _ hx').nodup _ (K_mem K ht)) h2 h5 rfl)

/-- Half of the type. -/
theorem half_type2 (hW : Walk2 c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hT : Twin2 c x P m c' x' P' m' v v')
    (hK : Mate c c' a a') (hw : (∃ i r, Work c x i r a) ∨ ∃ s, Known c (child a s)) (hv : v ∈ rim x a) :
    (rimPos x a v < P866.sourceAt x a → rimPos x' a' v' < P866.sourceAt x' a') ∧ (v ∈ rightAt x a → v' ∈ rightAt x' a') := by
  have Z := hW.start _ _ _ _ _ _ hx hx' a a' hK hw
  obtain ⟨h1, h2⟩ := hW.rims _ _ _ _ _ _ hx hx' a a' hK _ _ hT hv
  obtain ⟨σ, σ', t0, t1, t2, t3⟩ := Z.act
  obtain ⟨k1, k2⟩ := act_rim t2 (List.ne_nil_of_mem hv)
  obtain ⟨k1', k2'⟩ := act_rim t3 (List.ne_nil_of_mem h1)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← k2] at h; rw [← k2']; exact h2 _ _ t0 t1 k1 h
  · obtain ⟨g, hg⟩ := mem_right.1 h
    exact mem_right.2 (Z.side _ _ hT _ _ hg)

/-- The red root is cut off by no jump of the blue one. -/
theorem root_not_born (hx : c.Realized x P m) (hC : P865.Chains c) (hK : Known c [0]) (hi : (P866.reqs c)[i]? = some r) (hj : r.isJump = true) (ha : r.address = []) (hB : P866.Born c x P m i [0]) : False := by
  have A := P865.adm_of hx.1
  obtain ⟨e, d, hev, hd, hk⟩ := hB
  obtain ⟨z, e', h1, h2, h3, h4⟩ := P865.jump_before hi hj (A.valid _ _ hi)
  have hpc : P866.piece c x P m i = some (readMosaicPiece x P (P866.reqs c) m i r) := by
    rw [P866.piece, P865.pieces_get, P865.pieceAt, hi]; rfl
  obtain rfl : e' = e := by simpa [P866.jumpEvent, hpc, h4] using hev
  rw [ha] at h1 h2
  have h0 : ∃ c0, mosaicCaller x [] = some c0 := by
    obtain ⟨c0, h⟩ := P865.caller_of (A.valid _ _ hi) (by rintro ⟨_, _, rfl⟩; cases hj)
    exact ⟨c0, by rw [← ha]; exact h⟩
  obtain ⟨c0, hc0⟩ := h0
  obtain ⟨r0, q1, q2⟩ := hK
  obtain ⟨_, _, i1, t, hi1, -⟩ := hC [0] ⟨r0, q1, by rintro ⟨_, _, rfl⟩; simp [MosaicRequest.address] at q2, P1805.under_prefix (by simp) q2⟩
  obtain ⟨d1, hd1, hpos⟩ := P1800.live_of A hi1
  cases hd.symm.trans hd1
  obtain ⟨w, hw, hw'⟩ := P1800.key_dart hd hpos hk
  obtain ⟨z', hz', g⟩ := at_sub _ (child_at hc0 h2 hw')
  have g' := (state_anti hc0 (Nat.zero_le _) (P874.requestState_zero hc0) hz').2 g
  exact Set.disjoint_left.1 (P1805.roots_apart hd) (by rw [P865.nameDarts_eq hc0]; exact g') hw

/-- A child has a mate which is a child of the mate. -/
theorem child_mate (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hK : Mate c c' a a') {s : ℕ} (h : Known c (child a s)) :
    ∃ s', Mate c c' (child a s) (child a' s') := by
  obtain ⟨b, hb⟩ := mate_of K.form h
  have hl := mate_length K.form hb
  have ha := mate_length K.form hK
  obtain ⟨n, hn⟩ : ∃ n, child a s = a ++ [n] := by
    unfold child; split_ifs with h0
    · exact ⟨s + 1, by simp [h0]⟩
    · exact ⟨s, rfl⟩
  rw [hn] at hl
  obtain ⟨b0, n', rfl⟩ : ∃ b0 n, b = b0 ++ [n] := by
    rcases List.eq_nil_or_concat b with rfl | ⟨b0, n, rfl⟩
    · simp at hl
    · exact ⟨b0, n, by simp⟩
  have hl0 : b0.length = a.length := by simpa using hl
  obtain rfl : b0 = a' := by
    have := mate_take K.form hb a.length
    rw [hn, List.take_left, ← hl0, List.take_left] at this
    exact (mate_inj K.form this hK).1 rfl
  rcases P1805.next_cases b0 n' with ⟨rfl, rfl⟩ | ⟨s', hs⟩
  swap
  · exact ⟨s', hs ▸ hb⟩
  exfalso
  obtain rfl : a = [] := List.eq_nil_of_length_eq_zero (by simpa using hl0.symm)
  obtain ⟨r, h1, h2⟩ := h
  have hne : child ([] : S12.Address) s ≠ [] := by simp [child]
  have hocc : P865.Occurs (P866.reqs c) (child [] s) :=
    ⟨r, h1, by rintro ⟨_, _, rfl⟩; exact hne (List.prefix_nil.1 h2), P1805.under_prefix hne h2⟩
  have hocc0 : P865.Occurs (P866.reqs c) [] := hocc.up (.single ⟨s, rfl⟩)
  obtain ⟨i, r0, k1, k2, k3, k4⟩ := P1805.first_born hx K.normal.chains hocc hocc0
  obtain ⟨r0', l1, l2, -⟩ := form_get K.form k1
  obtain ⟨j, t, t', l, q1, q2, q3, q4, q5⟩ := id hb
  have B := ((K.walk _ _ _ _ _ _ hx hx').born i r0 j t t' l k1 k2 q1 q2 q3).1 (q4 ▸ k4)
  rw [← q5] at B
  refine root_not_born hx' K.normal'.chains (mate_symm K.form hb).known l1 (by rw [SR.jump l2]; exact k2) ?_ B
  exact (mate_inj K.form (mate_address K.form k1 l1) hK).1 k3

theorem shadow2_of (K : Kin c c') (hW : Walk2 c c') (hW' : Walk2 c' c) (hZ : Zero2 c c') (hZ' : Zero2 c' c) : Shadow2 c c' := by
  intro s t hp x P m x' P' m' hx hx' y hy y' hy' hN
  obtain ⟨⟨v, a0⟩, ⟨w, b⟩⟩ := y
  obtain ⟨⟨v', a0'⟩, ⟨w', b'⟩⟩ := y'
  obtain ⟨h1, h2, h3⟩ := mem_comm.1 hy
  obtain ⟨h1', h2', h3'⟩ := mem_comm.1 hy'
  obtain rfl : w = v := h3
  obtain rfl : w' = v' := h3'
  dsimp only at h1 h2 h1' h2' hN ⊢
  obtain ⟨hs, ht⟩ := ports_mem hp (port_lt h1) (port_lt h2)
  have hT : Twin2 c x P m c' x' P' m' w w' := ⟨s, hs, hp.source, _, _, h1, h1', hN⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro rfl; exact hZ _ _ _ _ _ _ hx hx' s hs hp.source _ _ _ h1 h1' hN
  · rintro rfl; exact hZ' _ _ _ _ _ _ hx' hx s (K_mem K hs) hp.source _ _ _ h1' h1 hN.symm
  · obtain ⟨i, o, k⟩ := t
    obtain rfl : o = false := hp.consumer
    constructor
    · rintro rfl; exact zero_twin2 K hx hx' ht hT h2 h2'
    · rintro rfl; exact zero_twin2 K.symm hx' hx (K_mem K ht) (K.twin_symm hT) h2' h2
  · intro a a' hK ha
    obtain ⟨i, o, k⟩ := t
    obtain rfl : o = false := hp.consumer
    obtain ⟨r, hr⟩ : ∃ r, (P865.reqs c)[i]? = some r := ⟨_, List.getElem?_eq_getElem (port_lt h2)⟩
    have hadr : adr c (i, false, k) = r.address := by
      unfold adr; rw [show (P866.reqs c)[(i, false, k).1]? = some r from hr]; rfl
    have hK' := mate_symm K.form hK
    have hT' := K.twin_symm hT
    refine ⟨⟨fun h => (hW.rims _ _ _ _ _ _ hx hx' a a' hK _ _ hT h).1, fun h => (hW'.rims _ _ _ _ _ _ hx' hx a' a hK' _ _ hT' h).1⟩, fun hv hb => ?_⟩
    have hnc : ¬ IsCentral r := by
      rintro ⟨_, _, rfl⟩
      rw [P1647.interface_eq x P hr] at h2; simp [MosaicPiece.inputs, P865.request_eq] at h2
    have hnf : ∀ a, r ≠ .fresh a := by
      rintro a rfl
      rw [P1647.interface_eq x P hr] at h2; simp [MosaicPiece.inputs, P865.request_eq] at h2
    have hw : (∃ i r, Work c x i r a) ∨ ∃ s, Known c (child a s) := by
      rw [hadr] at ha
      by_cases he : a = r.address
      · refine .inl ⟨i, r, hr, he.symm, ?_, fun h => hb ⟨?_, h.2⟩⟩
        · cases r with
          | central t u => exact (hnc ⟨t, u, rfl⟩).elim
          | fresh a => exact (hnf a rfl).elim
          | _ => rfl
        · change (P866.reqs c)[i]? = _; rw [← h.1]; exact hr
      · obtain ⟨j, hj⟩ := next_prefix ha he
        rcases P1805.next_cases a j with ⟨rfl, rfl⟩ | ⟨s, hs⟩
        · exfalso
          obtain ⟨d1, g1, g2⟩ := P865.outer_label (P865.adm_of hx.1) hr hnc h2
          obtain ⟨d, hd⟩ := P865.caller_of ((P865.adm_of hx.1).valid _ _ hr) hnc
          obtain ⟨d0, hd0, hsub⟩ := P865.under_some (P1805.under_prefix (by simp) hj) hd
          exact Set.disjoint_left.1 (P1805.roots_apart hd0) (P1804.dart_of_rim hv g2) (hsub g1)
        · exact .inr ⟨s, r, List.mem_of_getElem? hr, hs ▸ hj⟩
    have hw' : (∃ i r, Work c' x' i r a') ∨ ∃ s, Known c' (child a' s) := by
      rcases hw with ⟨i, r, q⟩ | hw
      · obtain ⟨r', h⟩ := work_mate K hx hx' q hK; exact .inl ⟨i, r', h⟩
      · obtain ⟨s, h⟩ := hw
        obtain ⟨s', h'⟩ := child_mate K hx hx' hK h
        exact .inr ⟨s', (mate_symm K.form h').known⟩
    have hv' := (hW.rims _ _ _ _ _ _ hx hx' a a' hK _ _ hT hv).1
    obtain ⟨e1, e2⟩ := half_type2 hW hx hx' hT hK hw hv
    obtain ⟨e3, e4⟩ := half_type2 hW' hx' hx hT' hK' hw' hv'
    exact ⟨⟨e1, e3⟩, ⟨e2, e4⟩⟩

end CriticalFK.P2070
