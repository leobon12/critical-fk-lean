import CriticalFK.P2112End
import CriticalFK.P2110Order
import CriticalFK.P2111
import CriticalFK.P2110Names
import CriticalFK.P1983Main
import CriticalFK.P2069Plan
import CriticalFK.P2067Plan

/-! P2112, part 7 (one pair of good samples with an exact cut): what the list h' of y inherits from the limits. The named callers of y are partners (`names_of`, as in `P2111`), h' has the same red names (`root_of`), its cutoffs are positive (`pos_of`),
and the marks of its terminals come before the end of the life (`mark_before`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Stage
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2112
open I01 P701 P1621 P1622 P598 P1998 P1995 P2067 P2069
open P2111 (Ok Kid pick)
open P1153 (life path G)
open P2036 (nd)

theorem often_nonempty {A : ℕ → Set ST1.Sphere} (h : (spatialUpperLimit A).Nonempty) : ∃ᶠ j in atTop, (A j).Nonempty := by
  by_contra hn
  have hn' : ∀ᶠ j in atTop, A j = ∅ := (not_frequently.1 hn).mono fun j h => not_nonempty_iff_eq_empty.1 h
  rw [P1587.upper_congr (B := fun _ => ∅) hn', P1587.upper_empty] at h
  exact h.ne_empty rfl

/-- **A jump request which selects the birth of a child has a positive cutoff.** -/
theorem cutoff_pos {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} (O : Ok x ω) {n a : S12.Address} (hf : P873.Follows x.primary ω n a) {f : Bool} {ε : ℚ} {ρ k : ℕ}
    (hs : (nd (surfaceInput x ω) (P873.child a k)).2.1 = f) (hK : Kid x ω (pick x ω n f ε ρ) a k) : 0 < ε := by
  by_contra hε
  obtain ⟨I,τ,h0,hp,hI,h⟩ := hK
  have hs' := (P2066.facts_of O.fit).sign a k τ h0 hp
  rw [hs] at hs'
  subst hs'
  obtain ⟨j,h1,⟨e,c,h2,-⟩,h3⟩ := ((P2111.early O hI h0 (not_lt.1 hε) ρ).and (h.and hf)).exists
  exact absurd (h1 _ (P2111.pick_eq h3 h2).1) (lt_irrefl _)

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {z a : ℂ} {e : LocalChartType} {ω : Ω} {u : MosaicMarks} {ω' : Ω'} {h' : ℕ} {l' : List ℕ} {w₀ : Seeds}

/-- Limit of a terminal. -/
theorem piece_terminal {h i : ℕ} {A : S12.Address} {t : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.terminal A t)) :
    pieceAt x h (ω,u) i = spatialUpperLimit fun j => gaugePlacement .marks x ω j '' ((mosaicState (x.primary.finite j ω) A (requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u A t)).map (·.disk.cell)).getD ∅ := by
  unfold pieceAt
  simp only [P1159.piece_at hr]
  rfl

theorem getD_mem {X α : Type} {o : Option X} {g : X → Set α} {p : α} (h : p ∈ (o.map g).getD ∅) : ∃ w, o = some w ∧ p ∈ g w := by
  cases o with
  | none => cases h
  | some w => exact ⟨w,rfl,h⟩

/-- **The mark of a terminal of the exact cut comes before the end of the life.** -/
theorem mark_before (Ox : Ok x ω) (Oy : Ok y ω') (ha : a ≠ 0) (hE : Exact x y z a e (ω,u) ω' h' l' w₀) (hQ : P1160.Quiet (x.primary.limit ω) u)
    (hR : ∀ᶠ j in atTop, finiteMosaicAdmissible (x.primary.finite j ω) (x.primary.scale j) e.1.key.requests u)
    {i : ℕ} {A A' : S12.Address} {lo hi lo' hi' : ℚ} {k k' : ℕ} (h : (mosaicRequests e.1.key.requests)[i]? = some (.terminal A (.mark lo hi k))) (h1 : (mosaicRequests h')[i]? = some (.terminal A' (.mark lo' hi' k'))) :
    ∃ b', P873.Follows y.primary ω' A' b' ∧ mosaicTime (w₀,l') (.mark lo' hi' k') < (life (nd (surfaceInput y ω') b')).toReal := by
  have gx := Ox.fit.sam.fine.base
  have gy := Oy.fit.sam.fine.base
  have hv : ∀ᶠ j in atTop, MosaicTime.Interior u (.mark lo hi k) ∧ (mosaicState (x.primary.finite j ω) A ⌊F05.peelingTime (x.primary.scale j) * mosaicTime u (.mark lo hi k)⌋₊).isSome = true := by
    filter_upwards [hR] with j hj
    have h2 := (P865.adm_of hj).valid i _ h
    exact ⟨h2.2.2.2.1.1,h2.2.1⟩
  have hint := hv.exists.choose_spec.1
  set s := mosaicTime u (.mark lo hi k) with hs
  have hs0 : 0 ≤ s := P1983.nonneg hint
  have hT := P1153.T_atTop (p := x.primary) gx.scale
  obtain ⟨b,h3,-⟩ := P2110.names_often Ox.fit A (hv.frequently.mono fun j hj => P1311.state_caller hj.2)
  have hb := P2111.tree_at Ox b
  have hlen := (P1153.node_parts gx.scale hb (gx.node b) (gx.life b _ hb)).2.1
  have hlim := P2110.floor_limit hT hs0
  have hlt : s < (life (nd (surfaceInput x ω) b)).toReal := by
    refine lt_of_le_of_ne (le_of_tendsto_of_tendsto hlim hlen ?_) (hQ lo hi k hint.2.1 b _ hb).2
    filter_upwards [hv,h3,hT.eventually_gt_atTop 0] with j hj h4 h5
    refine div_le_div_of_nonneg_right ?_ h5.le
    have h6 := hj.2
    rw [P873.state_same h4] at h6
    obtain ⟨c,hc⟩ : ∃ c, finiteCaller (x.primary.finite j ω) b = some c := by
      obtain ⟨c,hc⟩ := P1311.state_caller hj.2; exact ⟨c,h4 ▸ hc⟩
    have : ⌊F05.peelingTime (x.primary.scale j) * s⌋₊ ≤ (requestTrace (x.primary.finite j ω) b).length := by
      unfold requestState at h6
      unfold requestTrace
      rw [hc] at h6 ⊢
      simp only [Bind.bind, Option.bind_some, Option.map_some, Option.getD_some] at h6 ⊢
      split_ifs at h6 with h7
      · rw [h7]; exact Nat.zero_le _
      · rw [Option.isSome_map] at h6
        obtain ⟨q,hq⟩ := Option.isSome_iff_exists.1 h6; have h8 := (List.getElem?_eq_some_iff.1 hq).1
        omega
    exact_mod_cast this
  have two : ¬ (pieceAt x e.1.key.requests (ω,u) i).Subsingleton := by
    rw [piece_terminal h]
    refine rest_two Ox h3 hlim hs0 hlt ?_
    filter_upwards [hv] with j hj
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.1 hj.2
    refine ⟨w,hw,?_⟩
    have : requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests e.1.key.requests) u A (.mark lo hi k) = ⌊F05.peelingTime (x.primary.scale j) * s⌋₊ := rfl
    rw [this, hw]; exact subset_rfl
  have hp := hE.pieces i
  have hsur : Function.Surjective (affineSphere z a) := by rw [← P1991.move_coe ha]; exact (P1991.move z a ha).surjective
  have two' : ¬ (pieceAt y h' (ω',(w₀,l')) i).Subsingleton := fun hh => by
    rw [hp] at hh
    have := hh.image (affineSphere z a)
    rw [image_preimage_eq _ hsur] at this
    exact two this
  rw [piece_terminal h1] at two'
  have hne := (not_subsingleton_iff.1 two').nonempty
  have hoft : ∃ᶠ j in atTop, ∃ c, mosaicCaller (y.primary.finite j ω') A' = some c := (often_nonempty hne).mono fun j hj => by
    obtain ⟨_,q,hq,_⟩ := hj
    obtain ⟨w,hw,-⟩ := getD_mem hq
    exact P1311.state_caller (Option.isSome_iff_exists.2 ⟨w,hw⟩)
  obtain ⟨b',h5,-⟩ := P2110.names_often Oy.fit A' hoft
  refine ⟨b',h5,not_le.1 fun hle => two' ?_⟩
  have hint' := hE.bands _ (List.mem_of_getElem? h1) (.mark lo' hi' k') (by simp [MosaicRequest.times])
  exact late_point Oy h5 (P2110.floor_limit (P1153.T_atTop (p := y.primary) gy.scale) (P1983.nonneg hint')) hle (.of_forall fun j q hq => getD_mem hq)

variable {m : ℕ} {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0} {p' : MosaicMarks}

/-- **The named callers of y are the partners of those of x** (the argument of `P2111.Gap2_of`). -/
theorem names_of (Ox : Ok x ω) (Oy : Ok y ω') (Fv : TreeFine (surfaceInput x ω)) (ha : a ≠ 0) (hinj : Function.Injective (surfaceInput x ω).2.1.1.1.2)
    (P : Partners m (reframe z a (surfaceInput x ω)) (surfaceInput y ω') φ θ) (hB : Below m (surfaceInput x ω) (mosaicRequests e.1.key.requests) u) (hE : Exact x y z a e (ω,u) ω' h' l' w₀)
    (hcl : ∀ᶠ j in atTop, SameClock (stages x e.1.key.requests (ω,u) j) (stages y h' (ω',p') j)) {i : ℕ} {r r' : MosaicRequest} (h : (mosaicRequests e.1.key.requests)[i]? = some r)
    (h1 : (mosaicRequests h')[i]? = some r') {n : ℕ} (hn : n ≤ r.address.length) : ∃ b, Encodable.encode b < m ∧ TreeName (surfaceInput x ω) (r.address.take n) b ∧ P873.Follows x.primary ω (r.address.take n) b ∧
      TreeName (surfaceInput y ω') (r'.address.take n) (φ b) ∧ P873.Follows y.primary ω' (r'.address.take n) (φ b) := by
  obtain ⟨b,b1,b2⟩ := (hB i r h).1 n hn
  have hc : ∀ᶠ j in atTop, (mosaicCaller (x.primary.finite j ω) (r.address.take n)).isSome = true ∧ (mosaicCaller (y.primary.finite j ω') (r'.address.take n)).isSome = true := by
    filter_upwards [hcl] with j hj
    have := hj.callers i r n h hn
    simp only [Stage.addr, Stage.req, stages, h, h1, Option.map_some, Option.getD_some] at this
    exact this
  obtain ⟨b₂,c1,c2⟩ := P2066.names Ox.fit _ (hc.mono fun j hj => Option.isSome_iff_exists.1 hj.1)
  obtain rfl := name_unique Fv _ c2 b1
  obtain ⟨b',d1,d2⟩ := P2066.names Oy.fit _ (hc.mono fun j hj => Option.isSome_iff_exists.1 hj.2)
  have := hE.callers i r r' h h1 n hn
  rw [P2111.caller_core Ox c1, P2111.caller_core Oy d1, ← P1991.core_reframe ha hinj, ← (P.route b₂ b2).cell] at this
  obtain rfl := P2111.core_inj Oy.sound Oy.fit.sam.kid ((gaugeMap .marks (surfaceInput y ω').2.1.1.1).injective.image_injective this)
  exact ⟨b₂,b2,b1,c1,d2,d1⟩

/-- A name of one letter which is not [0] is a child of the blue root. -/
theorem name_blue {v : SurfaceInput} {k : ℕ} {b : S12.Address} (h : TreeName v [k+1] b) : ∃ n, b = kid [] n := by
  obtain ⟨face,κ,rank,n,-,-,-,h4⟩ := h
  exact ⟨n,h4⟩

theorem name_red {v : SurfaceInput} {b : S12.Address} (h : TreeName v [0] b) : b = [0] := h

theorem take_one {l : S12.Address} (h : 1 ≤ l.length) : (l.head? = some 0 ∧ l.take 1 = [0]) ∨ ∃ k, l.head? = some (k+1) ∧ l.take 1 = [k+1] := by
  cases l with
  | nil => simp at h
  | cons d l => cases d with
    | zero => exact .inl ⟨rfl,by simp⟩
    | succ k => exact .inr ⟨k,rfl,by simp⟩

/-- **The same red names.** -/
theorem root_of (P : Partners m (reframe z a (surfaceInput x ω)) (surfaceInput y ω') φ θ) {l l' : S12.Address} (hl : l'.length = l.length)
    (H : ∀ n ≤ l.length, ∃ b, Encodable.encode b < m ∧ TreeName (surfaceInput x ω) (l.take n) b ∧ TreeName (surfaceInput y ω') (l'.take n) (φ b)) : l.head? = some 0 ↔ l'.head? = some 0 := by
  by_cases h1 : 1 ≤ l.length
  swap
  · have e1 : l = [] := List.length_eq_zero_iff.1 (by omega)
    have e2 : l' = [] := List.length_eq_zero_iff.1 (by omega)
    rw [e1,e2]
  obtain ⟨b,hb,h2,h3⟩ := H 1 h1
  rcases take_one h1 with ⟨a1,a2⟩ | ⟨k,a1,a2⟩ <;> rcases take_one (hl ▸ h1) with ⟨a3,a4⟩ | ⟨k',a3,a4⟩
  · simp [a1,a3]
  · rw [a2] at h2; rw [a4] at h3
    obtain rfl := name_red h2
    rw [P.red] at h3
    obtain ⟨n,hn⟩ := name_blue h3
    rw [P2066.kid_child] at hn
    exact absurd hn.symm (P2111.child_ne [] n).2
  · rw [a2] at h2; rw [a4] at h3
    obtain ⟨n,rfl⟩ := name_blue h2
    obtain ⟨n',hn,-⟩ := P.kids [] n (lt_of_le_of_lt (Nat.zero_le _) hb) hb
    have h4 := name_red h3
    rw [hn, P.blue, P2066.kid_child] at h4
    exact absurd h4 (P2111.child_ne [] n').2
  · simp [a1,a3]

theorem jump_back {r r' : MosaicRequest} (h : SameRequest r r') {f ε'} (hj : jumpOf r' = some (f,ε')) : ∃ ε, jumpOf r = some (f,ε) := by
  cases r <;> cases r' <;> first | exact h.elim | (cases hj; exact ⟨_,rfl⟩) | cases hj

/-- **The cutoffs of h' are positive.** -/
theorem pos_of (Ox : Ok x ω) (Oy : Ok y ω') (Fv : TreeFine (surfaceInput x ω)) (ha : a ≠ 0) (hinj : Function.Injective (surfaceInput x ω).2.1.1.1.2)
    (P : Partners m (reframe z a (surfaceInput x ω)) (surfaceInput y ω') φ θ) (hB : Below m (surfaceInput x ω) (mosaicRequests e.1.key.requests) u) (hE : Exact x y z a e (ω,u) ω' h' l' w₀) {w : Seeds}
    (hcl : ∀ᶠ j in atTop, SameClock (stages x e.1.key.requests (ω,u) j) (stages y h' (ω',(w,l')) j)) (legal : P1374.Positive (mosaicRequests e.1.key.requests)) {i : ℕ} {r r' : MosaicRequest} (h : (mosaicRequests e.1.key.requests)[i]? = some r)
    (h1 : (mosaicRequests h')[i]? = some r') {f : Bool} {ε' : ℚ} (hj' : jumpOf r' = some (f,ε')) : 0 < ε' := by
  have Fy := P2066.facts_of Oy.fit
  have hsame := hE.form.form i r r' h h1
  obtain ⟨ε,hj⟩ := jump_back hsame.1 hj'
  have hjm : r.isJump = true := by cases r <;> first | rfl | cases hj
  obtain ⟨b,b2,b1,b3,-,b4⟩ := names_of Ox Oy Fv ha hinj P hB hE hcl h h1 le_rfl
  rw [← hsame.2.2, List.take_length] at b4
  rw [List.take_length] at b1 b3
  have hc : ∀ᶠ j in atTop, (pick x ω r.address f ε (u.2[i]?.getD 0) j).isSome = true ∧ (pick y ω' r'.address f ε' (l'[i]?.getD 0) j).isSome = true := by
    filter_upwards [hcl] with j hj₀
    obtain ⟨k1,k2⟩ := hj₀.jumps i r h hjm
    have k1 : (((finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) e.1.key.requests u)[i]?).bind (·.events.head?)).isSome = true := k1
    have k2 : (((finiteMosaicPieces (y.primary.finite j ω') (y.primary.scale j) h' (w,l'))[i]?).bind (·.events.head?)).isSome = true := k2
    rw [P2111.event_at h hj, Option.isSome_map] at k1
    rw [P2111.event_at h1 hj', Option.isSome_map] at k2
    exact ⟨k1,k2⟩
  have hε : 0 < ε := legal r (List.mem_of_getElem? h) r.address ε (by
    cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hj <;> obtain ⟨-, rfl⟩ := hj
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨_,_,rfl⟩))
  obtain ⟨k,hK,hP⟩ := P2111.kid_select Ox b3 (hc.mono fun j hj => hj.1) hε
  obtain ⟨b₂,k₂,g1,g2,g3⟩ := (hB i r h).2 f ε hj
  obtain rfl := name_unique Fv _ g1 b1
  obtain rfl := picks_unique Fv (by exact_mod_cast hε) g2 hP
  obtain ⟨τ,⟨s,c,t1,t2,t3,-⟩,-⟩ := hP
  obtain ⟨k',e1,-⟩ := P.kids b₂ k₂ b2 g3
  have hsign : (nd (surfaceInput y ω') (P873.child (φ b₂) k')).2.1 = f := by
    obtain ⟨p,p',p1,p2,p3,-⟩ := (P.route _ g3).nodes
    have p1 : nodeAt (surfaceInput x ω) (kid b₂ k₂) = some p := p1
    cases p1.symm.trans t2
    rw [e1, P2066.kid_child, Fy.node_at] at p2
    cases p2
    exact (congrArg Prod.fst p3).trans t3
  refine cutoff_pos Oy b4 hsign (P2111.jump_is Oy b4 (hc.mono fun j hj => hj.2) hsign ?_)
  have hc := hE.jumps i r h hjm
  have hx1 : jumpAt x e.1.key.requests (ω,u) i = _ := P2111.jump_core h hj
  have hy1 : jumpAt y h' (ω',(w₀,l')) i = _ := P2111.jump_core h1 hj'
  rw [hx1, hy1, hK.cell Ox, ← P2111.core_marks, ← P2066.kid_child, ← P1991.core_reframe ha hinj, ← (P.route _ g3).cell, e1, P2111.core_marks, P2066.kid_child] at hc
  exact (gaugeMap .marks (y.sphere ω').1).injective.image_injective hc

end
end CriticalFK.P2112
#print axioms CriticalFK.P2112.mark_before
#print axioms CriticalFK.P2112.pos_of
