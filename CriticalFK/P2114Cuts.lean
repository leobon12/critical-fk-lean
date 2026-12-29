import CriticalFK.P2114Defs

/-! P2114, part 2: **near the exact cut the cuts of y come from cuts of x** (`cuts_near`), which are near those which the marks of x give. The times go back through θ, the fractions of the rings through g. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2114
open I01 P2069 P701 P1995 P598 P2067 P1645 P2110

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {z a : ℂ} {h : ℕ} {ω : Ω} {u : MosaicMarks} {ω' : Ω'} {h' : ℕ} {l' : List ℕ} {w₀ : Seeds} {m : ℕ} {φ : S12.Address → S12.Address}
  {θ : S12.Address → ℝ≥0 ≃o ℝ≥0} {ρ ρ' : S12.Address → ℝ → ST1.Sphere} {g : S12.Address → ℝ → ℝ}

theorem edge_same {r r' : MosaicRequest} (hs : SameRequest r r') (i : ℕ) (e : Bool) : SameTime (edgeOf i r e) (edgeOf i r' e) := by
  cases r <;> cases r' <;> try exact hs.elim
  all_goals (cases e <;> first | exact hs.1 | exact hs.2 | exact hs | exact True.intro | exact rfl)

theorem ix_inj {s s' : F14.Side} (h : ix s = ix s') : s = s' := by cases s <;> cases s' <;> first | rfl | (simp [ix] at h)

theorem jumpIs_ranks {v : SurfaceInput} {q : MosaicRequests} {u u' : MosaicMarks} (e : u.2 = u'.2) {i A b n k τ} (h : JumpIs v q u i A b n k τ) : JumpIs v q u' i A b n k τ := by
  unfold JumpIs at h ⊢; rwa [← e]

/-- **A birth has one side.** -/
theorem born_side (S : P1860.Fit x ω) {b : S12.Address} {n : ℕ} {k k' : Fin 2} {τ : ℝ≥0} (h : BornAt (surfaceInput x ω) b n k τ) (h' : BornAt (surfaceInput x ω) b n k' τ) : k = k' := by
  have F := P2066.facts_of S
  have key : ∀ {k : Fin 2}, BornAt (surfaceInput x ω) b n k τ → P2036.jmp (P1153.path (P2036.nd (surfaceInput x ω) b)) k τ ≠ 0 := fun {k} h => by
    obtain ⟨p,c,h1,h2,h3,h4,h5,h6⟩ := h
    cases Option.some.inj ((F.node_at b).symm.trans h1)
    have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,h4⟩
    have h7 := tendsto_nhds_unique h6 (P1311.cd_left (P1153.path (P2036.nd (surfaceInput x ω) b)) k τ)
    have e : P1311.cd (P1153.path (P2036.nd (surfaceInput x ω) b)) k τ = sideOf (P2036.nd (surfaceInput x ω) b) k τ := rfl
    unfold P2036.jmp
    rw [← h7, e]
    split_ifs <;> intro h0 <;> linarith
  have k1 := key h
  have k2 := key h'
  obtain ⟨p,-,h1,-,-,-,h5,-⟩ := id h
  cases Option.some.inj ((F.node_at b).symm.trans h1)
  rcases F.one b τ h5 with h0 | h0 <;> fin_cases k <;> fin_cases k' <;> first | rfl | exact absurd h0 k1 | exact absurd h0 k2

variable (E : Env x y z a h ω u ω' h' l' w₀ m φ θ)
include E

/-- The owner of a request of y. -/
theorem owner_back (inj : ∀ b d, Encodable.encode b < m → Encodable.encode d < m → φ b = φ d → b = d) {i : ℕ} {r' : MosaicRequest} (hr' : (mosaicRequests h')[i]? = some r') {b : S12.Address}
    (hbm : Encodable.encode b < m) (hb : TreeName (surfaceInput y ω') r'.address (φ b)) : ∃ r, (mosaicRequests h)[i]? = some r ∧ TreeName (surfaceInput x ω) r.address b := by
  obtain ⟨r,hr⟩ : ∃ r, (mosaicRequests h)[i]? = some r := ⟨_,List.getElem?_eq_getElem (by rw [← E.form.length]; exact (List.getElem?_eq_some_iff.1 hr').1)⟩
  obtain ⟨b₁,h1,h2,-,h3,-⟩ := E.owner hr hr'
  obtain rfl := inj _ _ hbm h1 (name_unique E.fine' _ hb h3)
  exact ⟨r,hr,h2⟩

theorem same_jump {i : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') (hj : r'.isJump = true) : r.isJump = true := by
  have := (E.form.form i r r' hr hr').1
  cases r <;> cases r' <;> first | rfl | exact this.elim | cases hj

theorem same_chunk {i : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') : r.isChunk = r'.isChunk := by
  have := (E.form.form i r r' hr hr').1
  cases r <;> cases r' <;> first | rfl | exact this.elim

/-- **A designated jump of y is the partner of the one of x.** -/
theorem jump_back {i : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') {b : S12.Address} (hb : TreeName (surfaceInput x ω) r.address b)
    {w : Seeds} {n' k τ'} (hJ : JumpIs (surfaceInput y ω') (mosaicRequests h') (w,l') i r'.address (φ b) n' k τ') :
    ∃ n τ, JumpIs (surfaceInput x ω) (mosaicRequests h) u i r.address b n k τ ∧ τ' = θ b τ ∧ φ (kid b n) = kid (φ b) n' ∧ Encodable.encode (kid b n) < m := by
  have hj' : r'.isJump = true := by
    obtain ⟨r₀,f,ε,q1,-,q3,-⟩ := hJ
    cases hr'.symm.trans q1
    cases r' <;> first | rfl | cases q3
  have hj := same_jump E hr hr' hj'
  obtain ⟨S,hS⟩ := E.cuts i r hr b hb (fun _ _ => default)
  obtain ⟨n,l,τ,hx⟩ := shape_jump hS hj
  obtain ⟨n₁,I,I',J⟩ := E.jump hr hr' hb hx
  obtain ⟨r₁,f₁,ε₁,q1,-,q3,q4,q5,q6⟩ := J.is' w
  obtain ⟨r₂,f₂,ε₂,p1,-,p3,p4,p5,p6⟩ := hJ
  cases hr'.symm.trans q1
  cases hr'.symm.trans p1
  cases q3.symm.trans p3
  obtain rfl := picks_unique E.fine' (by exact_mod_cast p4) p5 q5
  have e1 := E.fine'.once _ _ _ _ _ _ p6 q6
  subst e1
  obtain rfl := born_side E.fit' p6 q6
  exact ⟨n,τ,hx,rfl,J.kid_,J.low⟩

/-- Different addresses have different partners. -/
def Inj (m : ℕ) (φ : S12.Address → S12.Address) : Prop := ∀ b d, Encodable.encode b < m → Encodable.encode d < m → φ b = φ d → b = d

/-- The same for a jump which another request of the caller names. -/
theorem jump_named (inj : Inj m φ) {i i₀ : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') {b : S12.Address} (hb : TreeName (surfaceInput x ω) r.address b)
    {w : Seeds} {n' k τ'} (hJ : JumpIs (surfaceInput y ω') (mosaicRequests h') (w,l') i₀ r'.address (φ b) n' k τ') :
    ∃ n τ, JumpIs (surfaceInput x ω) (mosaicRequests h) u i₀ r.address b n k τ ∧ τ' = θ b τ := by
  obtain ⟨r₀',f,ε,q1,q2,-⟩ := id hJ
  obtain ⟨b₁,h1,h2,-,h3,-⟩ := E.owner hr hr'
  obtain rfl := name_unique E.fine _ hb h2
  obtain ⟨r₀,hr₀,-⟩ := owner_back E inj q1 h1 (by rw [q2]; exact h3)
  have e := (E.form.names i₀ i r₀ r r₀' r' hr₀ hr q1 hr' _ le_rfl _ le_rfl).1 (by
    rw [← (E.form.form i₀ r₀ r₀' hr₀ q1).2.2, ← (E.form.form i r r' hr hr').2.2, List.take_length, List.take_length]; exact q2)
  rw [List.take_length, List.take_length] at e
  rw [← q2] at hJ
  obtain ⟨n,τ,g1,g2,-⟩ := jump_back E hr₀ q1 (by rw [e]; exact hb) hJ
  exact ⟨n,τ,e ▸ g1,g2⟩

/-- The exact marks of the clocks. -/
theorem mark_time {i : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') {b : S12.Address} (hb : TreeName (surfaceInput x ω) r.address b) (hc : r.isChunk = false)
    (e : Bool) {lo hi k lo' hi' k'} (h1 : endOf r e = .mark lo hi k) (h2 : endOf r' e = .mark lo' hi' k') : ∃ s : ℝ≥0, (s : ℝ) = mosaicTime u (endOf r e) ∧ mosaicTime (w₀,l') (endOf r' e) = θ b s := by
  obtain ⟨b₁,hbm,h3,-,h4,-⟩ := E.owner hr hr'
  obtain rfl := name_unique E.fine _ hb h3
  have hs := (E.form.form i r r' hr hr').1
  have hin := E.bands' r' (List.mem_of_getElem? hr')
  obtain ⟨S,hS⟩ := E.cuts i r hr b hb (fun _ _ => default)
  have R := E.partners.route b hbm
  have piece : P1823.isRing r = false → pieceAt y h' (ω',(w₀,l')) i = affineSphere z a ⁻¹' S := fun hk => by
    rw [E.pieces i, (E.seen.piece h u i r hr b hb).1 hk _ S hS]
  cases r with
  | sweep A t t' =>
    cases r' with
    | sweep A' t₁ t₁' =>
      obtain ⟨s,s',c1,c2,c3,c4,rfl⟩ := hS
      have hal := alive_same R (s := s') c4
      obtain ⟨p,p1,p2⟩ := id hal
      have hp : pieceAt y h' (ω',(w₀,l')) i = P1996.span (surfaceInput y ω') (φ b) (θ b s) (θ b s') := by
        rw [piece rfl, span_same R, span_reframe E.ha E.inj]
      have hm := E.clock'.sweep h' (w₀,l') i A' t₁ t₁' (φ b,θ b s,θ b s') hr' (hin _ (by simp [MosaicRequest.times])) (hin _ (by simp [MosaicRequest.times]))
        ⟨p,p1,(θ b).strictMono c3,p2⟩ hp
      cases e
      · obtain rfl : t = _ := h1
        obtain rfl : t₁ = _ := h2
        exact ⟨s,c1.1,(hm _ _ _).1 rfl⟩
      · obtain rfl : t' = _ := h1
        obtain rfl : t₁' = _ := h2
        exact ⟨s',c2.1,(hm _ _ _).2 rfl⟩
    | _ => exact hs.elim
  | terminal A t =>
    cases r' with
    | terminal A' t₁ =>
      obtain ⟨s,c1,c4,rfl⟩ := hS
      have hal := alive_same R (s := s) c4
      have hp : pieceAt y h' (ω',(w₀,l')) i = rest .marks (surfaceInput y ω') (φ b) (θ b s) := by
        rw [piece rfl, rest_same R c4, P1991.rest_reframe E.ha E.inj]
      have hm := E.clock'.terminal h' (w₀,l') i A' t₁ (φ b,θ b s,0) hr' (hin _ (by simp [MosaicRequest.times])) hal hp
      obtain rfl : t = _ := h1
      obtain rfl : t₁ = _ := h2
      exact ⟨s,c1.1,hm _ _ _ rfl⟩
    | _ => exact hs.elim
  | bridge => cases e <;> cases h1
  | fresh => cases e <;> cases h1
  | _ => cases hc

omit E [MeasurableSpace Ω] [MeasurableSpace Ω'] in
/-- The seed w near w₀ gives a time or fraction c near that of x. -/
theorem time_near (K : Set ℕ) (i : ℕ) (e : Bool) : ContinuousAt (fun w => cutsOf (mosaicRequests h') (mix K w₀ w,l') i e) w₀ := by
  unfold cutsOf
  cases (mosaicRequests h')[i]? with
  | none => exact continuousAt_const
  | some r => exact (time_continuous K w₀ l' (endOf r e)).continuousAt

/-- The clock clause of a number c for the end e of the request i. -/
def ClockOK (v v' : SurfaceInput) (q : MosaicRequests) (u : MosaicMarks) (q' : MosaicRequests) (u' : MosaicMarks) (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (i : ℕ) (e : Bool)
    (r r' : MosaicRequest) (c c₁ : ℝ) : Prop := ∀ b, TreeName v r.address b → ∀ c', TimeOf v' q' u' c₁ r'.address (φ b) (edgeOf i r' e) c' → ∃ c₀, TimeOf v q u c r.address b (edgeOf i r e) c₀ ∧ c' = (θ b c₀.1,c₀.2)

/-- A cut which is no mark goes back, whatever the numbers are. -/
theorem clock_any (inj : Inj m φ) {i : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') (e : Bool) (hn : ∀ lo hi k, edgeOf i r e ≠ .mark lo hi k)
    (w : Seeds) (c c₁ : ℝ) : ClockOK (surfaceInput x ω) (surfaceInput y ω') (mosaicRequests h) u (mosaicRequests h') (w,l') φ θ i e r r' c c₁ := by
  intro d hd c' hT
  have hs := edge_same (E.form.form i r r' hr hr').1 i e
  revert hT hn hs
  generalize edgeOf i r e = t
  generalize edgeOf i r' e = t'
  intro hn hT hs
  cases t <;> cases t' <;> try exact hs.elim
  · exact absurd rfl (hn _ _ _)
  · refine ⟨origin,rfl,?_⟩
    rw [show c' = origin from hT]
    exact Prod.ext (show (0 : ℝ≥0) = θ d 0 from (map_bot (θ d)).symm) rfl
  · exact hT.elim
  · obtain rfl : _ = _ := hs
    obtain ⟨g0,n,k,hJ⟩ := hT
    obtain ⟨n₁,τ,j1,j2⟩ := jump_named E inj hr hr' hd hJ
    exact ⟨(τ,false),⟨rfl,n₁,k,j1⟩,Prod.ext j2 g0⟩
  · obtain rfl : _ = _ := hs
    obtain ⟨g0,n,k,hJ⟩ := hT
    obtain ⟨n₁,τ,j1,j2⟩ := jump_named E inj hr hr' hd hJ
    exact ⟨(τ,true),⟨rfl,n₁,k,j1⟩,Prod.ext j2 g0⟩

/-- **Clocks.** -/
theorem clock_near' (inj : Inj m φ) (K : Set ℕ) {i : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') (e : Bool) {δ : ℝ} (hδ : 0 < δ) (hc : r.isChunk = false) :
    ∀ᶠ w in 𝓝 w₀, ∃ c, |c - cutsOf (mosaicRequests h) u i e| ≤ δ ∧
      ClockOK (surfaceInput x ω) (surfaceInput y ω') (mosaicRequests h) u (mosaicRequests h') (mix K w₀ w,l') φ θ i e r r' c (cutsOf (mosaicRequests h') (mix K w₀ w,l') i e) := by
  obtain ⟨b,hbm,hb,-,-,-⟩ := E.owner hr hr'
  have hs := (E.form.form i r r' hr hr').1
  have ex : cutsOf (mosaicRequests h) u i e = mosaicTime u (endOf r e) := by unfold cutsOf; rw [hr]; rfl
  by_cases hm : ∃ lo hi k, edgeOf i r e = .mark lo hi k
  · obtain ⟨lo,hi,k,hk⟩ := hm
    have e1 : endOf r e = .mark lo hi k := by
      cases r <;> first | exact hk | (cases e <;> cases hk)
    obtain ⟨lo',hi',hk',e2⟩ : ∃ lo' hi', edgeOf i r' e = .mark lo' hi' k ∧ endOf r' e = .mark lo' hi' k := by
      cases r with
      | sweep A t t' =>
        cases r' with
        | sweep A' t₁ t₁' =>
          cases e
          · obtain rfl : t = _ := hk
            have h0 := hs.1
            cases t₁ <;> first | exact h0.elim | skip
            obtain rfl : _ = _ := h0
            exact ⟨_,_,rfl,rfl⟩
          · obtain rfl : t' = _ := hk
            have h0 := hs.2
            cases t₁' <;> first | exact h0.elim | skip
            obtain rfl : _ = _ := h0
            exact ⟨_,_,rfl,rfl⟩
        | _ => exact hs.elim
      | terminal A t =>
        cases r' with
        | terminal A' t₁ =>
          obtain rfl : t = _ := hk
          cases t₁ <;> first | exact hs.elim | skip
          obtain rfl : _ = _ := hs
          exact ⟨_,_,rfl,rfl⟩
        | _ => exact hs.elim
      | _ => cases e <;> cases hk
    obtain ⟨s,s1,s2⟩ := mark_time E hr hr' hb hc e e1 e2
    have hcont : ContinuousAt (fun w => (((θ b).symm (cutsOf (mosaicRequests h') (mix K w₀ w,l') i e).toNNReal : ℝ≥0) : ℝ)) w₀ :=
      NNReal.continuous_coe.continuousAt.comp ((θ b).symm.continuous.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp (time_near K i e)))
    have hval : (((θ b).symm (cutsOf (mosaicRequests h') (mix K w₀ w₀,l') i e).toNNReal : ℝ≥0) : ℝ) = cutsOf (mosaicRequests h) u i e := by
      rw [ex, ← s1, mix_self]
      have : cutsOf (mosaicRequests h') (w₀,l') i e = θ b s := by unfold cutsOf; rw [hr']; exact s2
      rw [this, Real.toNNReal_coe, OrderIso.symm_apply_apply]
    filter_upwards [Metric.continuousAt_iff'.1 hcont δ hδ] with w hw
    rw [hval, Real.dist_eq] at hw
    refine ⟨_,hw.le,fun d hd c' hT => ?_⟩
    obtain rfl := name_unique E.fine _ hb hd
    rw [hk'] at hT
    rw [hk]
    refine ⟨((θ b).symm c'.1,true),⟨?_,rfl⟩,Prod.ext ((θ b).apply_symm_apply _).symm hT.2⟩
    have := hT.1
    rw [← this, Real.toNNReal_coe]
  · refine .of_forall fun w => ⟨cutsOf (mosaicRequests h) u i e,by simpa using hδ.le,clock_any E inj hr hr' e (fun lo hi k hk => hm ⟨lo,hi,k,hk⟩) _ _ _⟩

/-- The ring clause of a number c for the end e of the request i, for a ring with the change g. -/
def FracOK (g : ℝ → ℝ) (e : Bool) (r r' : MosaicRequest) (c c₁ : ℝ) : Prop := ∀ c', FracOf c₁ (endOf r' e) c' → ∃ c₀, FracOf c (endOf r e) c₀ ∧ c' = g c₀

/-- **Rings.** -/
theorem ring_near (R : Rims x y z a h ω u ω' m φ ρ ρ' g) (gc : ∀ d, Encodable.encode d < m → Whole' (surfaceInput x ω) m d → ContinuousOn (g d) (Icc 0 1)) (inj : Inj m φ) (K : Set ℕ) {i : ℕ} {r r' : MosaicRequest}
    (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') (hc : r.isChunk = true) (e : Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w in 𝓝 w₀, ∃ c, |c - cutsOf (mosaicRequests h) u i e| ≤ δ ∧
      (∀ b n s τ, Picked (surfaceInput x ω) (mosaicRequests h) u i r b n s τ → FracOK (g (kid b n)) e r r' c (cutsOf (mosaicRequests h') (mix K w₀ w,l') i e)) ∧
      (P866.moves r = false → FracOK (g []) e r r' c (cutsOf (mosaicRequests h') (mix K w₀ w,l') i e)) := by
  obtain ⟨d,cc,Q⟩ := E.ring R K hr hr' hc
  obtain ⟨b₀,hbm,hb₀,-,-,-⟩ := E.owner hr hr'
  -- which ring
  have which : (∀ b n s τ, Picked (surfaceInput x ω) (mosaicRequests h) u i r b n s τ → d = kid b n) ∧ (P866.moves r = false → d = []) := by
    rcases Q.kind with ⟨m1,rfl⟩ | ⟨m1,b,n,n',l,τ,I,I',rfl,hb,J⟩
    · refine ⟨fun b n s τ hP => ?_,fun _ => rfl⟩
      obtain ⟨-,-,r₀,f,ε,q1,-,q3,-⟩ := hP
      cases hr.symm.trans q1
      cases r <;> first | (cases q3; done) | (cases m1; done)
    · refine ⟨fun b₂ n₂ s τ₂ hP => ?_,fun h => by rw [m1] at h; cases h⟩
      obtain ⟨-,p2,p3⟩ := hP
      obtain rfl := name_unique E.fine _ hb p2
      obtain ⟨n₂',I₂,I₂',J₂⟩ := E.jump hr hr' hb p3
      obtain ⟨r₁,f₁,ε₁,q1,-,q3,q4,q5,q6⟩ := J.is' w₀
      obtain ⟨r₂,f₂,ε₂,p1,-,p3,p4,p5,p6⟩ := J₂.is' w₀
      cases p1.symm.trans q1
      cases q3.symm.trans p3
      obtain rfl := picks_unique E.fine' (by exact_mod_cast p4) p5 q5
      exact inj _ _ J.low J₂.low (J.kid_.trans J₂.kid_.symm)
  have hd : Encodable.encode d < m ∧ Whole' (surfaceInput x ω) m d := by
    rcases Q.kind with ⟨m1,rfl⟩ | ⟨m1,b,n,n',l,τ,I,I',rfl,hb,J⟩
    · refine ⟨?_,.inl rfl⟩
      have : b₀ = [] := by
        cases r <;> first | exact hb₀ | (cases hc; done) | (cases m1; done)
      exact this ▸ hbm
    · obtain rfl := name_unique E.fine _ hb₀ hb
      obtain ⟨p',c',a1,a2,-⟩ := id J.born'
      have hx : ∃ c, nodeAt (surfaceInput x ω) (kid b₀ n) = some c ∧ c.2.1 = true := by
        obtain ⟨S,hS⟩ := E.cuts i r hr b₀ hb (fun _ _ => default)
        have hj : r.isJump = true := by cases r <;> first | rfl | (cases hc; done) | (cases m1; done)
        obtain ⟨n₂,k₂,τ₂,hJ⟩ := shape_jump hS hj
        have hk : ix (if k₂ = 0 then F14.Side.left else .right) = k₂ := by fin_cases k₂ <;> rfl
        have e1 := which.1 b₀ n₂ (if k₂ = 0 then .left else .right) τ₂ ⟨hr,hb,by rw [hk]; exact hJ⟩
        obtain ⟨r₀,f,ε,q1,-,q3,-,⟨σ,⟨k,c,a1,a2,a3,-⟩,-⟩,-⟩ := hJ
        cases hr.symm.trans q1
        have : f = true := by cases r <;> cases q3 <;> first | rfl | (cases hc; done)
        exact ⟨c,e1 ▸ a2,a3.trans this⟩
      obtain ⟨c,k1,k2⟩ := hx
      exact ⟨J.low,.inr ⟨b₀,n,l,τ,c,rfl,hbm,J.born,k1,k2⟩⟩
  suffices H : ∀ᶠ w in 𝓝 w₀, ∃ c, |c - cutsOf (mosaicRequests h) u i e| ≤ δ ∧ FracOK (g d) e r r' c (cutsOf (mosaicRequests h') (mix K w₀ w,l') i e) from
    H.mono fun w ⟨c,h1,h2⟩ => ⟨c,h1,fun b n s τ hP => which.1 b n s τ hP ▸ h2,fun hm => which.2 hm ▸ h2⟩
  have G := Q.change
  have cont := gc d hd.1 hd.2
  have ce : ∀ {r : MosaicRequest}, r.isChunk = true → cutOf r e = endOf r e := fun {r} h => by cases r <;> first | rfl | cases h
  have ex : cutsOf (mosaicRequests h) u i e = mosaicTime u (endOf r e) := by unfold cutsOf; rw [hr]; rfl
  have S := Q.slot e
  rw [ce hc, ce (by rw [← same_chunk E hr hr']; exact hc)] at S
  rcases S with ⟨t1,t2,-⟩ | ⟨t1,t2,-⟩ | ⟨lo,hi,lo',hi',k,t1,t2,-,-,c1,c2,c3,c4⟩
  · refine .of_forall fun w => ⟨cutsOf (mosaicRequests h) u i e,by simpa using hδ.le,fun c' hF => ?_⟩
    rw [t2] at hF; rw [t1]
    exact ⟨0,rfl,(show c' = 0 from hF).trans G.zero.symm⟩
  · refine .of_forall fun w => ⟨cutsOf (mosaicRequests h) u i e,by simpa using hδ.le,fun c' hF => ?_⟩
    rw [t2] at hF; rw [t1]
    exact ⟨1,rfl,(show c' = 1 from hF).trans G.one.symm⟩
  set c := cc e with hcc
  set η := min δ (min c (1 - c)) with hη
  have η0 : 0 < η := lt_min hδ (lt_min c3 (by linarith))
  have η1 : η ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have η2 : η ≤ 1 - c := (min_le_right _ _).trans (min_le_right _ _)
  have i1 : c - η ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have i2 : c + η ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have i0 : c ∈ Icc (0:ℝ) 1 := ⟨c3.le,c4.le⟩
  have hval : cutsOf (mosaicRequests h') (mix K w₀ w₀,l') i e = g d c := by rw [mix_self]; unfold cutsOf; rw [hr']; exact c2
  have hN : ∀ᶠ w in 𝓝 w₀, cutsOf (mosaicRequests h') (mix K w₀ w,l') i e ∈ Ioo (g d (c - η)) (g d (c + η)) :=
    (time_near K i e).eventually_mem (by rw [hval]; exact Ioo_mem_nhds (G.mono i1 i0 (by linarith)) (G.mono i0 i2 (by linarith)))
  filter_upwards [hN] with w hw
  obtain ⟨c₀,⟨e1,e2⟩,e3⟩ := intermediate_value_Icc (by linarith : c - η ≤ c + η) (cont.mono (Icc_subset_Icc i1.1 i2.2)) ⟨hw.1.le,hw.2.le⟩
  refine ⟨c₀,?_,fun c' hF => ?_⟩
  · rw [ex, ← c1, abs_le]
    have := min_le_left δ (min c (1 - c))
    exact ⟨by linarith,by linarith⟩
  rw [t2] at hF; rw [t1]
  obtain ⟨f1,f2,f3⟩ := hF
  have i3 : c₀ ∈ Icc (0:ℝ) 1 := ⟨i1.1.trans e1,e2.trans i2.2⟩
  refine ⟨c₀,⟨rfl,?_,?_⟩,f1.trans e3.symm⟩
  · refine (G.mono.lt_iff_lt ⟨le_rfl,zero_le_one⟩ i3).1 ?_
    rw [G.zero, e3, ← f1]; exact f2
  · refine (G.mono.lt_iff_lt i3 ⟨zero_le_one,le_rfl⟩).1 ?_
    rw [G.one, e3, ← f1]; exact f3

/-- **Near the exact cut the cuts of y come from cuts of x.** -/
theorem cuts_near (R : Rims x y z a h ω u ω' m φ ρ ρ' g) (gc : ∀ d, Encodable.encode d < m → Whole' (surfaceInput x ω) m d → ContinuousOn (g d) (Icc 0 1)) (inj : Inj m φ) (K : Set ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w in 𝓝 w₀, ∃ C : ℕ → Bool → ℝ, (∀ i e, |C i e - cutsOf (mosaicRequests h) u i e| ≤ δ) ∧
      CutPair (surfaceInput x ω) (surfaceInput y ω') (mosaicRequests h) u C (mosaicRequests h') (mix K w₀ w,l') (cutsOf (mosaicRequests h') (mix K w₀ w,l')) m φ θ g := by
  have one : ∀ (i : ℕ) (e : Bool), ∀ᶠ w in 𝓝 w₀, ∃ c, |c - cutsOf (mosaicRequests h) u i e| ≤ δ ∧ ∀ r r', (mosaicRequests h)[i]? = some r → (mosaicRequests h')[i]? = some r' →
      ClockOK (surfaceInput x ω) (surfaceInput y ω') (mosaicRequests h) u (mosaicRequests h') (mix K w₀ w,l') φ θ i e r r' c (cutsOf (mosaicRequests h') (mix K w₀ w,l') i e) ∧ (r.isChunk = true →
      (∀ b n s τ, Picked (surfaceInput x ω) (mosaicRequests h) u i r b n s τ → FracOK (g (kid b n)) e r r' c (cutsOf (mosaicRequests h') (mix K w₀ w,l') i e)) ∧
      (P866.moves r = false → FracOK (g []) e r r' c (cutsOf (mosaicRequests h') (mix K w₀ w,l') i e))) := by
    intro i e
    cases hr : (mosaicRequests h)[i]? with
    | none => exact .of_forall fun w => ⟨cutsOf (mosaicRequests h) u i e,by simpa using hδ.le,fun r r' h => by cases h⟩
    | some r =>
      obtain ⟨r',hr'⟩ := E.partner hr
      by_cases hc : r.isChunk = true
      · filter_upwards [ring_near E R gc inj K hr hr' hc e hδ] with w ⟨c,h1,h2⟩
        refine ⟨c,h1,fun r₁ r₁' g1 g2 => ?_⟩
        cases g1; cases hr'.symm.trans g2
        exact ⟨clock_any E inj hr hr' e (fun lo hi k hk => by cases r <;> cases e <;> first | (cases hk; done) | (cases hc; done)) _ _ _,fun _ => h2⟩
      · filter_upwards [clock_near' E inj K hr hr' e hδ (by simpa using hc)] with w ⟨c,h1,h2⟩
        refine ⟨c,h1,fun r₁ r₁' g1 g2 => ?_⟩
        cases g1; cases hr'.symm.trans g2
        exact ⟨h2,fun h => absurd h hc⟩
  have fin : ∀ᶠ w in 𝓝 w₀, ∀ i ∈ Finset.range (mosaicRequests h).length, ∀ e : Bool, _ := (Filter.eventually_all_finset _).2 fun i _ => Filter.eventually_all.2 fun e => one i e
  filter_upwards [fin] with w hw
  have all : ∀ (i : ℕ) (e : Bool), ∃ c, |c - cutsOf (mosaicRequests h) u i e| ≤ δ ∧ ∀ r r', (mosaicRequests h)[i]? = some r → (mosaicRequests h')[i]? = some r' →
      ClockOK (surfaceInput x ω) (surfaceInput y ω') (mosaicRequests h) u (mosaicRequests h') (mix K w₀ w,l') φ θ i e r r' c (cutsOf (mosaicRequests h') (mix K w₀ w,l') i e) ∧ (r.isChunk = true →
      (∀ b n s τ, Picked (surfaceInput x ω) (mosaicRequests h) u i r b n s τ → FracOK (g (kid b n)) e r r' c (cutsOf (mosaicRequests h') (mix K w₀ w,l') i e)) ∧
      (P866.moves r = false → FracOK (g []) e r r' c (cutsOf (mosaicRequests h') (mix K w₀ w,l') i e))) := fun i e => by
    by_cases hi : i < (mosaicRequests h).length
    · exact hw i (Finset.mem_range.2 hi) e
    · exact ⟨cutsOf (mosaicRequests h) u i e,by simpa using hδ.le,fun r r' h => absurd (List.getElem?_eq_some_iff.1 h).1 hi⟩
  choose C hC1 hC2 using all
  have alive : ∀ {b : S12.Address} {s : ℝ≥0}, Encodable.encode b < m → Alive (surfaceInput y ω') (φ b) (θ b s) → Alive (surfaceInput x ω) b s := fun {b s} hb ⟨p',h1,h2⟩ => by
    obtain ⟨q,q',g1,g2,-,-,g3,-⟩ := (E.partners.route b hb).nodes
    cases Option.some.inj (h1.symm.trans g2)
    exact ⟨q,g1,(g3 s).1 h2⟩
  refine ⟨C,hC1,inj,?_,?_,?_,?_⟩
  · rintro b t c' hb ⟨hal,hT⟩
    have edge : ∀ i e, (∃ r', (mosaicRequests h')[i]? = some r' ∧ TreeName (surfaceInput y ω') r'.address (φ b) ∧
        TimeOf (surfaceInput y ω') (mosaicRequests h') (mix K w₀ w,l') (cutsOf (mosaicRequests h') (mix K w₀ w,l') i e) r'.address (φ b) (edgeOf i r' e) c') →
        ∃ c, Alive (surfaceInput x ω) b c.1 ∧ (∃ r, (mosaicRequests h)[i]? = some r ∧ TreeName (surfaceInput x ω) r.address b ∧ TimeOf (surfaceInput x ω) (mosaicRequests h) u (C i e) r.address b (edgeOf i r e) c) ∧
          c' = (θ b c.1,c.2) := by
      rintro i e ⟨r',h1,h2,h3⟩
      obtain ⟨r,h4,h5⟩ := owner_back E inj h1 hb h2
      obtain ⟨c₀,h6,rfl⟩ := (hC2 i e r r' h4 h1).1 b h5 c' h3
      exact ⟨c₀,alive hb hal,⟨r,h4,h5,h6⟩,rfl⟩
    cases t with
    | start =>
      obtain ⟨p,p1,p2,-⟩ := E.fine.live b
      refine ⟨origin,⟨⟨p,p1,by exact_mod_cast p2⟩,rfl⟩,?_⟩
      rw [show c' = origin from hT]
      exact Prod.ext (show (0 : ℝ≥0) = θ b 0 from (map_bot (θ b)).symm) rfl
    | first i => obtain ⟨c,h1,h2,h3⟩ := edge i false hT; exact ⟨c,⟨h1,h2⟩,h3⟩
    | last i => obtain ⟨c,h1,h2,h3⟩ := edge i true hT; exact ⟨c,⟨h1,h2⟩,h3⟩
  · rintro i r' b n' s τ' hb ⟨h1,h2,h3⟩
    obtain ⟨r,h4,h5⟩ := owner_back E inj h1 hb h2
    obtain ⟨n,τ,g1,g2,g3,g4⟩ := jump_back E h4 h1 h5 h3
    exact ⟨r,n,τ,⟨h4,h5,g1⟩,same_chunk E h4 h1,g2,g3,g4⟩
  · intro i r r' b n s τ e c' hb hc hP h1 hF
    exact ((hC2 i e r r' hP.1 h1).2 (by rw [same_chunk E hP.1 h1]; exact hc)).1 b n s τ hP c' hF
  · intro i t₁ t₁' h1
    obtain ⟨r,hr⟩ : ∃ r, (mosaicRequests h)[i]? = some r := ⟨_,List.getElem?_eq_getElem (by rw [← E.form.length]; exact (List.getElem?_eq_some_iff.1 h1).1)⟩
    have hs := (E.form.form i r _ hr h1).1
    cases r with
    | central t t' => exact ⟨t,t',hr,fun e c' hF => ((hC2 i e _ _ hr h1).2 rfl).2 rfl c' hF⟩
    | _ => exact hs.elim
end
end CriticalFK.P2114
#print axioms CriticalFK.P2114.cuts_near
