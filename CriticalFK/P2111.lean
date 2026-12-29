import CriticalFK.P2111Read
import CriticalFK.P2069Plan
import CriticalFK.P2067Plan

/-! P2111: **`P2069.Gap2`**, mothers, sides and freshness of the callers of y near an exact cut. Nothing here depends on the seeds, so the null set is empty and V is everything. The named callers and jumps of y are the partners (`Skeleton`) of
those of x: `Exact` gives equal limit cells, and different addresses of one tree have different limit cells (`core_inj`). Then all is read from the two trees (`P2111Read`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Stage
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2111
open I01 P701 P1621 P1622 P598 P1998 P1995 P2067 P2069

theorem ev_list {q : MosaicRequests} {A : ℕ → MosaicRequest → ℕ → Prop} (h : ∀ i r, q[i]? = some r → ∀ᶠ j in atTop, A i r j) : ∀ᶠ j in atTop, ∀ i r, q[i]? = some r → A i r j := by
  have h1 : ∀ᶠ j in atTop, ∀ i ∈ Finset.range q.length, ∀ r, q[i]? = some r → A i r j := (eventually_all_finset _).2 fun i hi => by
    have hr := List.getElem?_eq_getElem (Finset.mem_range.1 hi)
    filter_upwards [h i _ hr] with j hj r h
    cases hr.symm.trans h; exact hj
  exact h1.mono fun j hj i r h => hj i (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h).1) r h

theorem ev_le {N : ℕ} {A : ℕ → ℕ → Prop} (h : ∀ n ≤ N, ∀ᶠ j in atTop, A n j) : ∀ᶠ j in atTop, ∀ n ≤ N, A n j :=
  ((eventually_all_finset (Finset.range (N + 1))).2 fun n hn => h n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))).mono fun _ hj n hn => hj n (Finset.mem_range.2 (Nat.lt_succ_iff.2 hn))

/-- Requests of the same form ask for a jump of the same kind. -/
theorem same_jump {r r' : MosaicRequest} (h : SameRequest r r') {f ε} (hj : jumpOf r = some (f,ε)) : ∃ ε', jumpOf r' = some (f,ε') := by
  cases r <;> cases r' <;> simp only [SameRequest] at h <;> simp_all [jumpOf]

theorem same_jump' {r r' : MosaicRequest} (h : SameRequest r r') : r'.isJump = r.isJump := by cases r <;> cases r' <;> first | rfl | exact h.elim

theorem central_of {r : MosaicRequest} (h : r.isChunk = true) (hm : P866.moves r = false) : ∃ t u, r = .central t u := by
  cases r <;> simp_all [MosaicRequest.isChunk, P866.moves]

theorem central_first {S : Stage} {i : ℕ} {t u} (h : S.req i = some (.central t u)) : S.first i = 0 := by
  unfold Stage.first Stage.piece
  rw [P1159.piece_at h]; rfl

/-- **The two orders of `TwinWalk`** are clauses of `SameClock`. -/
theorem order_of {S S' : Stage} (h : SameClock S S') (hF : SameForm (mosaicRequests S.h) (mosaicRequests S'.h)) (hs : ∀ (i : ℕ) (r : MosaicRequest), S.req i = some r → r.isJump = true →
      (P866.jumpEvent S.code S.x S.P S.m i).map (·.step.side) = (P866.jumpEvent S'.code S'.x S'.P S'.m i).map (·.step.side))
    (hb : ∀ (i : ℕ) (r : MosaicRequest) (j : ℕ) (s s' : MosaicRequest) (n : ℕ), S.req i = some r → r.isJump = true → S.req j = some s → S'.req j = some s' → n ≤ s.address.length →
      (P866.Born S.code S.x S.P S.m i (s.address.take n) ↔ P866.Born S'.code S'.x S'.P S'.m i (s'.address.take n)))
    (hf : ∀ (j : ℕ) (s s' : MosaicRequest) (n : ℕ), S.req j = some s → S'.req j = some s' → n ≤ s.address.length → P866.freshAt S.x (s.address.take n) = P866.freshAt S'.x (s'.address.take n)) :
    TwinWalk S.code S.x S.P S.m S'.code S'.x S'.P S'.m := by
  refine ⟨fun i i' r r' h1 h2 h3 h4 h5 => (h.order i i' r r' h1 h2 h3 h4 h5).1, fun i i' r r' h1 h2 h3 h4 h5 h6 h7 => ⟨?_, h.slices i i' r r' h1 h2 h3 h4 h5 h6 h7 false false⟩, hs, hb, hf⟩
  cases hm : P866.moves r with
  | true =>
    have o1 := (h.order i i' r r' h1 h2 hm (h5 ▸ hm) h6).1
    have o2 := (h.order i' i r' r h2 h1 (h5 ▸ hm) hm h6.symm).1
    exact le_antisymm (o1.1 (le_of_eq h7)) (o2.1 (le_of_eq h7.symm))
  | false =>
    have cen : ∀ {i r}, S.req i = some r → r.isChunk = true → P866.moves r = false → S'.first i = 0 := fun {i r} k1 k2 k3 => by
      obtain ⟨t, u, rfl⟩ := central_of k2 k3
      have hlt : i < (mosaicRequests S'.h).length := by rw [hF.length]; exact (List.getElem?_eq_some_iff.1 k1).1
      have k4 := (hF.form i _ _ k1 (List.getElem?_eq_getElem hlt)).1
      have k5 : S'.req i = some (mosaicRequests S'.h)[i] := List.getElem?_eq_getElem hlt
      cases hc : (mosaicRequests S'.h)[i] with
      | central t' u' => rw [hc] at k5; exact central_first k5
      | _ => rw [hc] at k4; exact k4.elim
    exact (cen h1 h3 hm).trans (cen h2 h4 (h5 ▸ hm)).symm

/-- **`P2069.Gap2`.** -/
theorem Gap2_of (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P2069.Gap2 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  refine ⟨∅, .empty, measure_empty, ?_⟩
  have fx := hΓ.fst_ae (sample_ae hi hx.1 ((ok_ae hT hF hC h9 hx.1).and ((live_ae hT hF hx.1).and (P703.surface_marks hx.1))))
  have fy := hΓ.snd_ae (sample_ae hi hy.1 (ok_ae hT hF hC h9 hy.1))
  filter_upwards [fx,fy,hl] with r ⟨Ox,x2,x3⟩ Oy hr
  refine .of_forall fun u hGu hB h' l' w₀ hE => ⟨univ, univ_mem, fun w _ _ hcl => ?_⟩
  have legal : P1311.Legal x.primary r.1.1 u e.1.key.requests := by
    obtain ⟨bound,hb⟩ := (hg _ hGu).1.2.1
    exact Eventually.mono hb fun j hj => hj.2.1.2.1
  have Fx := P2066.facts_of Ox.fit
  have Fy := P2066.facts_of Oy.fit
  set v := surfaceInput x r.1.1 with hv
  set v' := surfaceInput y r.2.1 with hv'
  set q := mosaicRequests e.1.key.requests with hq
  set q' := mosaicRequests h' with hq'
  obtain ⟨D,D',R,-,N1,-,-⟩ := hr.start
  obtain ⟨V,TV⟩ := toured R N1
  have Fv : TreeFine v := tree_fine Fx.tree TV x2
  obtain ⟨φ,θ,-,-,s3,s4⟩ := hr.link.skeleton
  change ∀ b, Encodable.encode b < m → SameRoute m (reframe z a v) b v' (φ b) (θ b) at s3
  have hinj : Function.Injective v.2.1.1.1.2 := x3
  -- partners have equal cells
  have cells : ∀ b, Encodable.encode b < m → core .marks v' (φ b) = affineSphere z a ⁻¹' core .marks v b := fun b hb =>
    (s3 b hb).cell.trans (P1991.core_reframe ha hinj b)
  have injx : ∀ {b c}, core .marks v b = core .marks v c → b = c := fun h => core_inj Ox.sound Ox.fit.sam.kid ((gaugeMap .marks v.2.1.1.1).injective.image_injective h)
  have injy : ∀ {b c}, core .marks v' b = core .marks v' c → b = c := fun h => core_inj Oy.sound Oy.fit.sam.kid ((gaugeMap .marks v'.2.1.1.1).injective.image_injective h)
  have hsur : Function.Surjective (affineSphere z a) := by rw [← P1991.move_coe ha]; exact (P1991.move z a ha).surjective
  have injφ : ∀ {b c}, Encodable.encode b < m → Encodable.encode c < m → φ b = φ c → b = c := fun hb hc h =>
    injx (hsur.preimage_injective (by rw [← cells _ hb, ← cells _ hc, h]))
  have partner : ∀ {i : ℕ} {r₀ : MosaicRequest}, q[i]? = some r₀ → ∃ r', q'[i]? = some r' := fun {i r₀} h => by
    have hlt : i < q'.length := by rw [hE.form.length]; exact (List.getElem?_eq_some_iff.1 h).1
    exact ⟨_,List.getElem?_eq_getElem hlt⟩
  -- the named callers
  have names : ∀ {i : ℕ} {r₀ r' : MosaicRequest}, q[i]? = some r₀ → q'[i]? = some r' → ∀ n ≤ r₀.address.length, ∃ b, TreeName v (r₀.address.take n) b ∧ Encodable.encode b < m ∧
      P873.Follows x.primary r.1.1 (r₀.address.take n) b ∧ P873.Follows y.primary r.2.1 (r'.address.take n) (φ b) := by
    intro i r₀ r' h h1 n hn
    obtain ⟨b,b1,b2⟩ := (hB i r₀ h).1 n hn
    have hc : ∀ᶠ j in atTop, (mosaicCaller (x.primary.finite j r.1.1) (r₀.address.take n)).isSome = true ∧ (mosaicCaller (y.primary.finite j r.2.1) (r'.address.take n)).isSome = true := by
      filter_upwards [hcl] with j hj
      have := hj.callers i r₀ n h hn
      simp only [Stage.addr, Stage.req, stages, ← hq, ← hq', h, h1, Option.map_some, Option.getD_some] at this
      exact this
    obtain ⟨b₂,c1,c2⟩ := P2066.names Ox.fit _ (hc.mono fun j hj => Option.isSome_iff_exists.1 hj.1)
    obtain rfl := name_unique Fv _ c2 b1
    obtain ⟨b',d1,-⟩ := P2066.names Oy.fit _ (hc.mono fun j hj => Option.isSome_iff_exists.1 hj.2)
    refine ⟨b₂,b1,b2,c1,?_⟩
    have := hE.callers i r₀ r' h h1 n hn
    rw [caller_core Ox c1, caller_core Oy d1, ← cells _ b2] at this
    rwa [← injy this]
  -- the designated jumps
  have jumps : ∀ {i : ℕ} {r₀ r' : MosaicRequest}, q[i]? = some r₀ → q'[i]? = some r' → r₀.isJump = true → ∃ f ε ε' b k k' s τ, jumpOf r₀ = some (f,ε) ∧ jumpOf r' = some (f,ε') ∧
      Encodable.encode (kid b k) < m ∧ φ (kid b k) = kid (φ b) k' ∧ Kid x r.1.1 (pick x r.1.1 r₀.address f ε (u.2[i]?.getD 0)) b k ∧ Kid y r.2.1 (pick y r.2.1 r'.address f ε' (l'[i]?.getD 0)) (φ b) k' ∧
      BornAt v b k s τ ∧ BornAt v' (φ b) k' s (θ b τ) := by
    intro i r₀ r' h h1 hjm
    obtain ⟨f,ε,hj⟩ := jump_of hjm
    have hsame := hE.form.form i r₀ r' h h1
    obtain ⟨ε',hj'⟩ := same_jump hsame.1 hj
    obtain ⟨b,b1,b2,b3,b4⟩ := names h h1 _ le_rfl
    rw [← hsame.2.2, List.take_length] at b4
    rw [List.take_length] at b1 b3
    have hc : ∀ᶠ j in atTop, (pick x r.1.1 r₀.address f ε (u.2[i]?.getD 0) j).isSome = true ∧ (pick y r.2.1 r'.address f ε' (l'[i]?.getD 0) j).isSome = true := by
      filter_upwards [hcl] with j hj₀
      obtain ⟨k1,k2⟩ := hj₀.jumps i r₀ h hjm
      have k1 : (((finiteMosaicPieces (x.primary.finite j r.1.1) (x.primary.scale j) e.1.key.requests u)[i]?).bind (·.events.head?)).isSome = true := k1
      have k2 : (((finiteMosaicPieces (y.primary.finite j r.2.1) (y.primary.scale j) h' (mix (blockMarks e) w₀ w,l'))[i]?).bind (·.events.head?)).isSome = true := k2
      rw [event_at h hj, Option.isSome_map] at k1
      rw [event_at h1 hj', Option.isSome_map] at k2
      exact ⟨k1,k2⟩
    have hε : 0 < ε := legal.positive r₀ (List.mem_of_getElem? h) r₀.address ε (by
      cases r₀ <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hj <;> obtain ⟨-, rfl⟩ := hj
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨_,_,rfl⟩))
    obtain ⟨k,hK,hP⟩ := kid_select Ox b3 (hc.mono fun j hj => hj.1) hε
    obtain ⟨b₂,k₂,g1,g2,g3⟩ := (hB i r₀ h).2 f ε hj
    obtain rfl := name_unique Fv _ g1 b1
    obtain rfl := picks_unique Fv (by exact_mod_cast hε) g2 hP
    obtain ⟨τ,⟨s,c,t1,t2,t3,-⟩,-⟩ := hP
    obtain ⟨k',e1,e2⟩ := s4 b₂ k₂ b2 g3
    refine ⟨f,ε,ε',b₂,k₂,k',s,τ,hj,hj',g3,e1,hK,?_,t1,e2 s τ t1⟩
    refine jump_is Oy b4 (hc.mono fun j hj => hj.2) ?_ ?_
    · obtain ⟨p,p',p1,p2,p3,-⟩ := (s3 _ g3).nodes
      have p1 : nodeAt v (kid b₂ k₂) = some p := p1
      cases p1.symm.trans t2
      rw [e1, P2066.kid_child, Fy.node_at] at p2
      cases p2
      exact (congrArg Prod.fst p3).trans t3
    · have hc := hE.jumps i r₀ h hjm
      have hx1 : jumpAt x e.1.key.requests (r.1.1,u) i = _ := jump_core h hj
      have hy1 : jumpAt y h' (r.2.1,(w₀,l')) i = _ := jump_core h1 hj'
      rw [hx1, hy1, hK.cell Ox, ← core_marks, ← P2066.kid_child, ← cells _ g3, e1, core_marks, P2066.kid_child] at hc
      exact (gaugeMap .marks (y.sphere r.2.1).1).injective.image_injective hc
  -- the four clauses, from some size on
  have side : ∀ (i : ℕ) (r₀ : MosaicRequest), q[i]? = some r₀ → ∀ᶠ j in atTop, r₀.isJump = true → (P866.jumpEvent (stages x e.1.key.requests (r.1.1,u) j).code (x.primary.finite j r.1.1) (x.primary.scale j) u i).map (·.step.side) =
      (P866.jumpEvent (stages y h' (mixed e r.2.1 l' w₀ w) j).code (y.primary.finite j r.2.1) (y.primary.scale j) (mix (blockMarks e) w₀ w,l') i).map (·.step.side) := by
    intro i r₀ h
    by_cases hjm : r₀.isJump = true
    swap
    · exact .of_forall fun _ h => absurd h hjm
    obtain ⟨r',h1⟩ := partner h
    obtain ⟨f,ε,ε',b,k,k',s,τ,j1,j2,-,-,j3,j4,j5,j6⟩ := jumps h h1 hjm
    filter_upwards [side_ev Ox j3 j5, side_ev Oy j4 j6] with j g1 g2 _
    have k1 := event_at (X := x.primary.finite j r.1.1) (P := x.primary.scale j) (m := u) h j1
    have k2 := event_at (X := y.primary.finite j r.2.1) (P := y.primary.scale j) (m := (mix (blockMarks e) w₀ w,l')) h1 j2
    refine (congrArg (Option.map (·.step.side)) k1).trans (Eq.trans ?_ (congrArg (Option.map (·.step.side)) k2).symm)
    rw [Option.map_map, Option.map_map]
    exact g1.trans g2.symm
  have fresh : ∀ (i : ℕ) (s : MosaicRequest), q[i]? = some s → ∀ᶠ j in atTop, ∀ n ≤ s.address.length, ∀ s' : MosaicRequest, q'[i]? = some s' →
      P866.freshAt (x.primary.finite j r.1.1) (s.address.take n) = P866.freshAt (y.primary.finite j r.2.1) (s'.address.take n) := by
    intro i s h
    obtain ⟨s',h1⟩ := partner h
    refine ev_le fun n hn => ?_
    obtain ⟨b,-,b2,b3,b4⟩ := names h h1 n hn
    filter_upwards [fresh_ev Ox b3, fresh_ev Oy b4] with j g1 g2 s'' h2
    cases h1.symm.trans h2
    rw [g1, g2]
    obtain ⟨p,p',p1,p2,-,p3,-⟩ := (s3 b b2).nodes
    cases (Fx.node_at b).symm.trans p1
    cases (Fy.node_at _).symm.trans p2
    exact congrArg some (decide_eq_decide.2 (not_congr p3.symm))
  have born : ∀ (i : ℕ) (r₀ : MosaicRequest), q[i]? = some r₀ → ∀ᶠ j in atTop, ∀ (i₂ : ℕ) (s : MosaicRequest), q[i₂]? = some s → ∀ n ≤ s.address.length, r₀.isJump = true → ∀ s' : MosaicRequest, q'[i₂]? = some s' →
      (P866.Born (stages x e.1.key.requests (r.1.1,u) j).code (x.primary.finite j r.1.1) (x.primary.scale j) u i (s.address.take n) ↔
        P866.Born (stages y h' (mixed e r.2.1 l' w₀ w) j).code (y.primary.finite j r.2.1) (y.primary.scale j) (mix (blockMarks e) w₀ w,l') i (s'.address.take n)) := by
    intro i r₀ h
    by_cases hjm : r₀.isJump = true
    swap
    · exact .of_forall fun _ _ _ _ _ _ h => absurd h hjm
    obtain ⟨r',h1⟩ := partner h
    obtain ⟨f,ε,ε',b,k,k',s₀,τ,j1,j2,j0,j0',j3,j4,-⟩ := jumps h h1 hjm
    refine ev_list fun i₂ s h2 => ev_le fun n hn => ?_
    obtain ⟨s',h3⟩ := partner h2
    obtain ⟨c,-,c2,c3,c4⟩ := names h2 h3 n hn
    filter_upwards [born_ev Ox j3 c3, born_ev Oy j4 c4] with j g1 g2 _ s'' h4
    cases h3.symm.trans h4
    have k1 := event_at (X := x.primary.finite j r.1.1) (P := x.primary.scale j) (m := u) h j1
    have k2 := event_at (X := y.primary.finite j r.2.1) (P := y.primary.scale j) (m := (mix (blockMarks e) w₀ w,l')) h1 j2
    have e1 : P866.jumpEvent (stages x e.1.key.requests (r.1.1,u) j).code (x.primary.finite j r.1.1) (x.primary.scale j) u i = (pick x r.1.1 r₀.address f ε (u.2[i]?.getD 0) j).map (·.2) := k1
    have e2 : P866.jumpEvent (stages y h' (mixed e r.2.1 l' w₀ w) j).code (y.primary.finite j r.2.1) (y.primary.scale j) (mix (blockMarks e) w₀ w,l') i =
      (pick y r.2.1 r'.address f ε' (l'[i]?.getD 0) j).map (·.2) := k2
    unfold P866.Born
    rw [e1, e2, g1, g2, ← P2066.kid_child, ← P2066.kid_child, ← j0']
    exact ⟨fun h => by rw [h], fun h => injφ c2 j0 h⟩
  change ∀ᶠ j in atTop, TwinWalk _ _ _ _ _ _ _ _
  filter_upwards [hcl, ev_list side, ev_list fresh, ev_list born] with j g1 g2 g3 g4
  exact order_of g1 hE.form g2 (fun i r₀ i₂ s s' n k1 k2 k3 k4 k5 => g4 i r₀ k1 i₂ s k3 n k5 k2 s' k4) fun i s s' n k1 k2 k3 => g3 i s k1 n k3 s' k2

end CriticalFK.P2111
#print axioms CriticalFK.P2111.Gap2_of
#check (CriticalFK.P2111.Gap2_of : CriticalFK.I01.FieldInputMeasurable → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.S02.T1_1 → CriticalFK.S08.P5_9 → CriticalFK.P2069.Gap2)
