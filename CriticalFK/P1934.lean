import CriticalFK.P1934Slots

/-! P1934: **`P1885.Gap3`**, the neighbour of a forced end is an end at every realization. The type of the end passes to the second realization (`ty_pass`); there each of the five
types is read at one sample: `Keep` gives the place of the neighbour (`Cd`, or the place on the rim), and this place carries an end. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1934
open I01 S08 P1649 P872 P873 P1514 P1801 P1884 P1885
open P866 hiding sideLen sourceAt
open P965 (allEnds endOf sideLen low sourceAt)
open P1800 (labels labels_mem port_mem)
open P1793 (sd)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump)

variable {c : FiniteChartCode} {A B : Smp c} {v w e k : ℕ} {n : S12.Address} {i j b : ℕ} {r r' : MosaicRequest} {s : BoundaryPort} {x : PalmSample} {δ : Bool}

/-! ### The five types at one sample -/

/-- The end `e` has the neighbour `w`, on the side `δ`. -/
abbrev Nb (A : Smp c) (δ : Bool) (s : BoundaryPort) (e w : ℕ) : Prop := if δ = true then Suc c A.x A.P A.m s e w else Suc c A.x A.P A.m s w e

/-- `Keep.ops`, read from the end. -/
theorem nb_ops (hK : Keep c) (hs : s ∈ prts c) (ho : s.2.1 = true) (hw : Nb A δ s e w) (h : Work c A.x i r n) (he : Bd A.x n (A.T i) e) :
    End A w ∨ if δ = true then Adj A.x n (A.T i) e w else Adj A.x n (A.T i) w e := by
  cases δ with
  | true =>
    obtain ⟨h1, -, h3⟩ := hK.ops _ _ _ A.hx s hs ho e w hw i r n h
    exact (h1 he).symm.imp id fun h => h3 he h
  | false =>
    obtain ⟨-, h1, h3⟩ := hK.ops _ _ _ A.hx s hs ho w e hw i r n h
    exact (h1 he).symm.imp id fun h => h3 h he

/-- The paired slot of a bridge stands above the next active slot. -/
theorem paired_place (A : Smp c) {ε : ℚ} (h : Op c n i (.bridge n ε)) (hk : k = 0 ∨ k = 1) (h1 : endOf (A.L (i, false, k)) true = some e)
    (h2 : endOf (A.L (i, false, k)) false ≠ some e) :
    On A.x n (A.T i) (sd k) (sideLen A.x n (A.U i) (sd k) + 1) e ∧ ∃ u, On A.x n (A.T i) (sd k) (sideLen A.x n (A.U i) (sd k)) u ∧ IsA A.x n (A.U i) u := by
  obtain ⟨H, hlt, hT, hU⟩ := h.states A
  have hne : A.I (i, false, k) ≠ [] := by
    intro h; unfold Smp.L labels at h1; rw [show chartInterface A.x A.P c.key.requests A.m (i, false, k) = [] from h] at h1; cases h1
  obtain ⟨ℓ, k1, k2⟩ := cut_at A h hk hne
  obtain rfl : ℓ = e := Option.some.inj (k1.symm.trans h1)
  obtain ⟨z, e', σ, m, g1, g2, hs, g3, g4⟩ := bridge_read A h.1 hk
  have ha : IsA A.x n (A.T i) z.frame.active := ⟨z, g1, rfl⟩
  have hne' : ¬ IsA A.x n (A.T i) ℓ := fun h3 => h2 (by rw [h3.val ha, g4]; rfl)
  rcases k2 with ⟨k2, -⟩ | ⟨g, k2, k3⟩
  · exact (hne' k2).elim
  have hUi : A.U i = A.T i + 1 := jump_U A h rfl
  obtain ⟨d, hd⟩ := H.1
  obtain ⟨z', hz', hpe, -, -, hn⟩ := step_data hd g2
  cases g1.symm.trans hz'
  obtain ⟨g5, g6, g7, g8⟩ := bridge_frame hpe hs
  have eU : ∀ τ, sideLen A.x n (A.U i) τ = (e'.after.frame.sideList τ).length := fun τ => by rw [hUi]; exact sideLen_eq hn τ
  have eT : ∀ τ, sideLen A.x n (A.T i) τ = (z.frame.sideList τ).length := fun τ => sideLen_eq g1 τ
  have lw : ∀ τ, low A.x n (A.T i) (A.U i) τ = min (sideLen A.x n (A.T i) τ) (sideLen A.x n (A.U i) τ) := fun τ => by
    rw [hUi, P965.low_succ le_rfl, P965.low_self]
  rcases low_of H hlt hU k2 k3 with h4 | ⟨h4, h5⟩
  swap
  · rw [h4]; exact ⟨k2, h5⟩
  rw [lw] at h4
  have a0 := eU (sd k); have a1 := eT (sd k); have a2 := k2.len
  by_cases hσ : sd k = σ
  · subst hσ
    have h5 : On A.x n (A.T i) (sd k) ((z.frame.sideList (sd k)).length - m - 2) e'.after.frame.active := ⟨z, g1, g8⟩
    have h7 : IsA A.x n (A.U i) e'.after.frame.active := by rw [hUi]; exact ⟨_, hn, rfl⟩
    have h6 := (k3 _ _ h5).not.1 (not_not_intro (h7.bd H))
    rw [show sideLen A.x n (A.U i) (sd k) + 1 = g by omega]
    exact ⟨k2, _, by rwa [show sideLen A.x n (A.U i) (sd k) = (z.frame.sideList (sd k)).length - m - 2 by omega], h7⟩
  · rw [g7 _ hσ] at a0; omega

theorem paired_end (hS : Steady c) (hN : P865.Chains c) (hC : Cover c) (hK : Keep c) {ε : ℚ} (hi : (P865.reqs c)[i]? = some (.bridge n ε)) (hk : k = 0 ∨ k = 1)
    (h1 : endOf (A.L (i, false, k)) true = some e) (h2 : endOf (A.L (i, false, k)) false ≠ some e) (hs : s ∈ prts c) (ho : s.2.1 = true)
    (hw : Nb A (decide (k = 0)) s e w) : End A w := by
  have h : Op c n i (.bridge n ε) := ⟨hi, rfl, .inr rfl⟩
  obtain ⟨p1, u, p2, p3⟩ := paired_place A h hk h1 h2
  rcases nb_ops hK hs ho hw h.work (p1.bd (h.states A).1) with h3 | h3
  · exact h3
  have h4 := lower (apart hS hN h.work) hk p1 (by simpa using h3)
  obtain ⟨j, rj, h5, h6⟩ := next_work (A := A) hS hN h
  rw [h4.val p2]
  exact act_end hS hC h5 (h6 ▸ p3)

theorem target_end (hS : Steady c) (hN : P865.Chains c) (hC : Cover c) (hK : Keep c) {t : MosaicTime} (hw : Work c A.x i (.terminal n t) n)
    (h1 : endOf (A.L (i, false, 0)) true = some e) (hs : s ∈ prts c) (ho : s.2.1 = true) (hsw : Nb A true s e w) : End A w := by
  obtain ⟨z, hz, hL⟩ := stop_last A hw
  have he : IsT A.x n (A.T i) e := by
    refine ⟨z, hz, ?_⟩
    rw [hL] at h1
    have h1 : List.getLast? (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]) = some e := h1
    rw [List.getLast?_concat] at h1
    exact Option.some.inj h1
  have hb : Bd A.x n (A.T i) e := by
    rcases Nat.eq_zero_or_pos (A.T i) with h0 | h0
    · rw [h0] at he ⊢
      obtain ⟨R, T, S, F⟩ := start_ex hS hN hw
      obtain ⟨d, hd, h2⟩ := (F.tgt e).1 he
      exact ⟨_, P874.requestState_zero hd, List.mem_of_getElem? h2⟩
    · exact he.bd (alive_pos hS hw h0)
  rcases nb_ops hK hs ho hsw hw hb with h3 | ⟨y, h3, h4⟩
  · exact h3
  obtain rfl := cd_target (apart hS hN hw) he h3
  rcases h4 with ⟨h5, -⟩ | ⟨g, -, h5⟩ | ⟨g, h4, h5⟩ | ⟨h4, -⟩
  · omega
  · omega
  · -- the lowest slot of the right side is the last label of the right port
    obtain rfl : g = 0 := by omega
    obtain ⟨z', k1, k2, k3⟩ := stop_read A.hx hw.1 (fun h => hw.2.2.2 ⟨by rw [h.1], h.2⟩) (k := 1) (.inr rfl)
    have hq : (i, false, 1) ∈ prts c := port_mem (List.getElem?_eq_some_iff.1 hw.1).1 false (.inr rfl)
    obtain ⟨z'', q1, q2⟩ := h4
    cases k1.symm.trans q1
    have hl := (List.getElem?_eq_some_iff.1 q2).1
    have hm := k3 w (z'.frame.sideList .right).length (mem_sideLabels.2 (.inr ⟨0, Nat.zero_add _, q2⟩))
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ((A.I (i, false, 1)).map Prod.fst).getLast? = some ℓ := by
      cases h : ((A.I (i, false, 1)).map Prod.fst).getLast? with
      | none => rw [List.getLast?_eq_none_iff] at h; exact (List.not_mem_nil (h ▸ List.mem_map.2 ⟨_, hm, rfl⟩ : w ∈ [])).elim
      | some ℓ => exact ⟨ℓ, rfl⟩
    by_cases hne : w = ℓ
    · exact ⟨_, hq, true, hne ▸ hℓ⟩
    obtain ⟨d, d1, d2⟩ := last_pos (Thin.sorted (P1802.shape hw.1 (by simp) 1)) hℓ hm hne
    rcases k2 _ _ d1 with h | ⟨h, -⟩
    · rcases mem_sideLabels.1 h with ⟨h, -⟩ | ⟨g, h, -⟩
      · omega
      · have h9 : g + d = (z'.frame.sideList .right).length := h; clear h; omega
    · cases h
  · exact act_end hS hC hw h4

/-- The disk behind a ring is fresh. -/
theorem ring_fresh {d} (h : mosaicCaller x (child n b) = some d) {e : PeelEvent (ST1.representative x.2.1.1.1)} (he : (mosaicTrace x n)[birthStep x n b]? = some e)
    {σ runs} (hs : e.step = .face σ runs) : d.fresh = true := by
  rw [mosaicCaller_child] at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  have ht : callerTrace x.2.1 c = mosaicTrace x n := by rw [mosaicTrace, hc]; rfl
  unfold descendMosaicCaller at h
  obtain ⟨⟨f, κ, r⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h
  rw [ht] at h
  obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he', h⟩ := Option.bind_eq_some_iff.mp h
  have hj' : (mosaicJumpIndices x n (palmBlue x) κ f)[r]? = some j := hj
  have hb : birthStep x n b = j := by simp [birthStep, h0, hj']
  rw [hb] at he
  cases he.symm.trans he'
  cases h
  unfold detachedCaller
  rw [hs]; rfl

theorem source_end (hS : Steady c) (hN : P1629.Normal c) (hC : Cover c) (hK : Keep c) (hw : Work c A.x i r n) (h0 : A.T i = 0) (hf : P866.freshAt A.x n = some false)
    (hk : k = 0 ∨ k = 1) (h1 : endOf (A.L (i, false, k)) false = some e) (hs : s ∈ prts c) (ho : s.2.1 = true) (hsw : Nb A false s e w) : End A w := by
  have hch := P1629.Normal.chains hN
  have hA := head_act A hw hk h1
  rw [h0] at hA
  obtain ⟨d, hd, hdf⟩ := Option.map_eq_some_iff.1 hf
  -- the place on the rim is 0
  obtain ⟨R, T, S, F⟩ := start_ex hS hch hw
  have hS0 : S = 0 := by
    have h2 := F.src_eq
    rw [sourceAt, hd] at h2
    have h3 := P1345.source_old n hd hdf
    simp only [Option.map_some, Option.getD_some, h3] at h2
    exact_mod_cast h2.symm
  subst hS0
  have hR := (F.act _).1 hA
  -- the birth
  rcases P1311.address_cases n with rfl | rfl | ⟨a, b, rfl⟩
  · obtain ⟨D, q, -, rfl⟩ := P964.root_call (.inl rfl) hd; cases hdf
  · obtain ⟨D, q, -, rfl⟩ := P964.root_call (.inr rfl) hd; cases hdf
  have hoc := Work.occ hw
  have hoa : P865.Occurs (P865.reqs c) a := hoc.up (Relation.ReflTransGen.single ⟨b, rfl⟩)
  obtain ⟨i0, r0, h, hr, hB⟩ := born_op hS hch hoc hoa A
  obtain ⟨hdd, hT⟩ := hB A
  have H := (h.states A).1
  have hb : ¬ isRing r0 = true := by
    intro hb
    obtain ⟨z, e1, σ, runs, -, k2, k3, -⟩ := inner_slot A h.1 hb
    rw [h.2.1, hT] at k2
    rw [ring_fresh hd k2 k3] at hdf; cases hdf
  obtain ⟨e1, σ, q, -, -, g1, g2, ⟨u, u1, u2⟩, ⟨w1, w2, w3⟩⟩ := bridge_low A h hT hdd hr hb
  obtain ⟨g3, g4⟩ := (g2 _ _).1 hR
  rcases nb_ops hK hs ho hsw h.work (g4.bd H) with h3 | ⟨y, h3, h4⟩
  · exact h3
  have hap := apart hS hch (h.work (x := A.x))
  cases σ with
  | left =>
    -- outside stands the active slot
    rw [ite_eq_left rfl] at g4
    have h5 := cd_left hap g4 h4
    rcases h3 with ⟨h6, -⟩ | ⟨g, h6, h7⟩ | ⟨g, -, h7⟩ | ⟨h6, -⟩
    · omega
    · have := h6.len; omega
    · omega
    · exact act_end hS hC h.work h6
  | right =>
    -- outside stands the paired slot
    rw [ite_eq_right (by simp)] at g4
    have h5 := cd_right hap g4 h4
    have h6 : On A.x a (A.T i0) .right (sideLen A.x a (A.T i0) .right - q - 1) w :=
      at_right (by omega) (by rwa [show (((sideLen A.x a (A.T i0) .right - q - 1 : ℕ) : ℤ) + 1) = y by omega])
    rw [h6.val w2]
    obtain ⟨j, rj, -, -, hj, hh⟩ := root A h
    obtain rfl : j = i0 := hj.resolve_right fun h => hb h.1
    obtain ⟨v0, hv0⟩ := hh 1 (.inr rfl)
    have hne : A.I (j, false, 1) ≠ [] := by
      intro h; unfold Smp.L labels at hv0; rw [show chartInterface A.x A.P c.key.requests A.m (j, false, 1) = [] from h] at hv0; cases hv0
    obtain ⟨ℓ, k1, ⟨-, k2⟩ | ⟨g, k2, k3⟩⟩ := cut_at A h (.inr rfl) hne
    · exact (w3 (k2 _ _ w2)).elim
    · have a1 := (k3 _ _ w2).1 w3
      have a2 := (k3 _ _ u1).not.1 (not_not_intro u2)
      have a3 : g = sideLen A.x a (A.T j) .right - q - 1 := by omega
      rw [a3] at k2
      rw [w2.val k2]
      exact ⟨_, mem_prts A hne, true, k1⟩

/-- A fresh disk retained at its birth: its port is the rim. -/
theorem birth_port (A : Smp c) (hi : (P865.reqs c)[i]? = some (.terminal n .start)) (hf : P866.freshAt A.x n = some true) : A.L (i, false, 0) = rim A.x n := by
  obtain ⟨d, hd, hd2⟩ := Option.map_eq_some_iff.1 hf
  have e := stop_ports (x := A.x) (P := A.P) (m := A.m) hi 0 (P874.requestState_zero hd)
  rw [ite_eq_left ⟨rfl, by rw [hd]; exact hd2⟩] at e
  unfold Smp.L labels P866.rim
  rw [e, hd]; exact List.zipIdx_map_fst ..

theorem rim_get {p : ℕ} (h : Rim x n p v) : (rim x n)[p]? = some v := by
  obtain ⟨d, hd, h⟩ := h
  unfold P866.rim; rw [hd]; exact h

theorem birth_end (hK : Keep c) (hi : (P865.reqs c)[i]? = some (.terminal n .start)) (hf : P866.freshAt A.x n = some true)
    (h1 : endOf (A.L (i, false, 0)) δ = some e) (hs : s ∈ prts c) (ho : s.2.1 = true) (hsw : Nb A δ s e w) : End A w := by
  have hq : (i, false, 0) ∈ prts c := port_mem (List.getElem?_eq_some_iff.1 hi).1 false (.inl rfl)
  have hKn : Known c n := ⟨_, List.mem_of_getElem? hi, List.prefix_rfl⟩
  have hL := birth_port A hi hf
  have hnd : (rim A.x n).Nodup := hL ▸ A.once.nodup _ hq
  rw [hL] at h1
  have at_ : ∀ {p v q}, Rim A.x n p v → (rim A.x n)[q]? = some v → p = q := fun h h' => by
    obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 (rim_get h)
    obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 h'
    exact (List.Nodup.getElem_inj_iff hnd).1 (a2.trans b2.symm)
  cases δ with
  | true =>
    have h1 : (rim A.x n).getLast? = some e := h1
    obtain ⟨g1, -, g3⟩ := hK.rims _ _ _ A.hx s hs ho e w hsw n hKn
    rcases g1 (List.mem_of_getLast? h1) with h2 | h2
    swap
    · exact h2
    obtain ⟨p, hp⟩ := P1805.place_rim (List.mem_of_getLast? h1)
    obtain ⟨p', hp'⟩ := P1805.place_rim h2
    have h3 := g3 p p' hp hp'
    have hl := (List.getElem?_eq_some_iff.1 (rim_get hp)).1
    rw [List.getLast?_eq_getElem?] at h1
    have h4 := at_ hp h1
    rw [show p + 1 = (rim A.x n).length by omega, Nat.mod_self] at h3
    refine ⟨_, hq, false, ?_⟩
    rw [show labels _ _ _ _ _ = _ from hL]
    change List.head? _ = _
    rw [List.head?_eq_getElem?, ← h3]; exact rim_get hp'
  | false =>
    have h1 : (rim A.x n).head? = some e := h1
    obtain ⟨-, g1, g3⟩ := hK.rims _ _ _ A.hx s hs ho w e hsw n hKn
    rcases g1 (List.mem_of_mem_head? h1) with h2 | h2
    swap
    · exact h2
    obtain ⟨p, hp⟩ := P1805.place_rim (List.mem_of_mem_head? h1)
    obtain ⟨p', hp'⟩ := P1805.place_rim h2
    have h3 := g3 p' p hp' hp
    have hl := (List.getElem?_eq_some_iff.1 (rim_get hp')).1
    rw [List.head?_eq_getElem?] at h1
    have h4 := at_ hp h1
    have h5 : p' + 1 = (rim A.x n).length := by
      by_contra hne
      rw [Nat.mod_eq_of_lt (by omega)] at h3; omega
    refine ⟨_, hq, true, ?_⟩
    rw [show labels _ _ _ _ _ = _ from hL]
    change List.getLast? _ = _
    rw [List.getLast?_eq_getElem?, show (rim A.x n).length - 1 = p' by omega]; exact rim_get hp'

/-- **The neighbour of a forced end is an end.** -/
theorem forced_of (hN : P1629.Normal c) (hS : Steady c) (hO : ∀ x P m, c.Realized x P m → OnceAll c x P m) (hC : Cover c) (hK : Keep c) : Forced c := by
  intro x P m x' P' m' hx hx' e e' δ hT M s hs ho w hw
  let A : Smp c := ⟨x, P, m, hx, hO _ _ _ hx⟩
  let B : Smp c := ⟨x', P', m', hx', hO _ _ _ hx'⟩
  have hch := P1629.Normal.chains hN
  have hw : Nb B δ s e' w := hw
  change End B w
  have hT : Ty c B.x B.P B.m e' δ := ty_pass hS A B hT M
  cases hT with
  | paired hi hk h1 h2 => exact paired_end hS hch hC hK hi hk h1 h2 hs ho hw
  | target hi hf h => exact target_end hS hch hC hK ⟨hi, rfl, rfl, fun h => hf ⟨by simpa using h.1, h.2⟩⟩ h hs ho hw
  | source hi hm h0 hf hk h => exact source_end hS hN hC hK ⟨hi, rfl, hm, fun h' => by rw [hf] at h'; cases h'.2⟩ h0 hf hk h hs ho hw
  | first hi hf h => exact birth_end hK hi hf h hs ho hw
  | last hi hf h => exact birth_end hK hi hf h hs ho hw

theorem Gap3_of : CriticalFK.P1885.Gap3 := fun _ _ _ _ _ => .of_forall fun _ => .of_forall fun _ _ _ hN hS hO hC hK => forced_of hN hS hO hC hK

end CriticalFK.P1934
#print axioms CriticalFK.P1934.Gap3_of
