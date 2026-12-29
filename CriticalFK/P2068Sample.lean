import CriticalFK.P2068Defs
import CriticalFK.P2068Seen

/-! P2068, part 6: one pair of good samples. Every mark of the block of an exact cut of y stands at a time T which does not depend on the cut and is an affine function of the time of x, from a countable list. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2068
open I01 P701 P1621 P1622 P598 P1998 P1995 P1996

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {z a : ℂ} {e : LocalChartType}

theorem SameRequest.symm {r r' : MosaicRequest} (h : SameRequest r r') : SameRequest r' r := by
  have key : ∀ {s s' : MosaicTime}, SameTime s s' → SameTime s' s := by
    intro s s' h; cases s <;> cases s' <;> simp_all [SameTime]
  cases r <;> cases r' <;> simp only [SameRequest] at h ⊢
  case terminal.terminal => exact key h
  all_goals exact ⟨key h.1,key h.2⟩

theorem time_nonneg {m : MosaicMarks} {t : MosaicTime} (h : t.Interior m) : 0 ≤ mosaicTime m t := by
  cases t with
  | mark lo hi k => exact h.1.trans h.2.2.1.le
  | stop => exact zero_le_one
  | _ => exact le_rfl

theorem band {m : MosaicMarks} {lo hi : ℚ} {k : ℕ} (h : (MosaicTime.mark lo hi k).Interior m) : lo < hi := h.2.1

theorem same_mark {s s' : MosaicTime} (h : SameTime s s') {lo hi : ℚ} {k : ℕ} (e : s' = .mark lo hi k) : ∃ lo' hi', s = .mark lo' hi' k := by
  subst e; cases s <;> simp only [SameTime] at h
  subst h; exact ⟨_,_,rfl⟩

/-- What a valid ring piece says of its cuts. -/
theorem valid_ring {X : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest} {t t' : MosaicTime} (hr : CutsRing r t t') (h : (readMosaicPiece X P q m i r).Valid P q m) :
    t.Interior m ∧ t'.Interior m ∧ mosaicTime m t < mosaicTime m t' ∧ mosaicTime m t' ≤ 1 := by
  have cut : ∀ {n : ℕ} {u w : ℝ}, ⌊(n : ℝ) * u⌋₊ < ⌊(n : ℝ) * w⌋₊ → u < w := fun {n u w} h => by
    by_contra hn
    exact absurd (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (not_lt.1 hn) (Nat.cast_nonneg n))) (not_le.2 h)
  obtain ⟨-,-,-,h⟩ := h
  rw [P562.readMosaicPiece_request] at h
  rcases hr with ⟨A,ε,rfl⟩ | rfl
  · obtain ⟨-,h1,h2,-,-,-,h3,h4,-⟩ := h
    refine ⟨h1,h2,?_,h3⟩
    unfold readMosaicPiece at h4
    dsimp only at h4
    split at h4
    · exact absurd h4 (lt_irrefl _)
    · exact cut h4
  · obtain ⟨h1,h2,-,-,-,h3,h4,-⟩ := h
    exact ⟨h1,h2,cut h4,h3⟩

/-- All marks of the block of an exact cut stand at fixed times, which are affine functions from B of the times of x. -/
def Timed (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (z a : ℂ) (e : LocalChartType) (h' : ℕ) (l' : List ℕ) (p : Ω × MosaicMarks) (ω' : Ω') (B : Set (ℝ × ℝ)) (i : ℕ) : Prop :=
  ∀ w, Exact x y z a e p ω' h' l' w → ∀ rq', (mosaicRequests h')[i]? = some rq' → ∀ lo' hi' k, MosaicTime.mark lo' hi' k ∈ rq'.times →
    ∃ lo hi, lo < hi ∧ ∃ T, (∃ c ∈ B, T = c.1 * mosaicTime p.2 (.mark lo hi k) + c.2) ∧ ∀ w', Exact x y z a e p ω' h' l' w' → mosaicTime (w',l') (.mark lo' hi' k) = T

theorem Timed.mono {h' : ℕ} {l' : List ℕ} {p : Ω × MosaicMarks} {ω' : Ω'} {B B' : Set (ℝ × ℝ)} {i : ℕ} (h : Timed x y z a e h' l' p ω' B i) (hB : B ⊆ B') : Timed x y z a e h' l' p ω' B' i := by
  intro w hw rq' hr lo' hi' k hk
  obtain ⟨lo,hi,h1,T,⟨c,c1,c2⟩,h2⟩ := h w hw rq' hr lo' hi' k hk
  exact ⟨lo,hi,h1,T,⟨c,hB c1,c2⟩,h2⟩

section Clocks
variable {h' : ℕ} {l' : List ℕ} {p : Ω × MosaicMarks} {ω' : Ω'} {W : Window} {t : ℝ} {i : ℕ}

/-- **Sweeps and terminals.** -/
theorem clock_timed (ht : 0 < t) (ha : a ≠ 0) (hd : Function.Injective (surfaceInput x p.1).2.1.1.1.2) (hR : RoutesAgree t (points W) (reframe z a (surfaceInput x p.1)) (surfaceInput y ω'))
    (hE : EndsAgree t (points W) (reframe z a (surfaceInput x p.1)) (surfaceInput y ω')) (hU : Unique (surfaceInput y ω')) (cx : ClockRead x p.1) (cy : ClockRead y ω')
    (S : Seen x e (points (seen z a W)) p) (hi : i ∈ e.1.groups.getD e.2.val []) (hn : ∀ r, (mosaicRequests e.1.key.requests)[i]? = some r → ∀ s s', ¬ CutsRing r s s') :
    Timed x y z a e h' l' p ω' ((fun σ => (t⁻¹,σ)) '' shifts (seenBy t z a (surfaceInput x p.1)) (surfaceInput y ω')) i := by
  intro w hw rq' hr' lo' hi' k hk
  have hl : i < (mosaicRequests e.1.key.requests).length := by rw [← hw.form.length]; exact (List.getElem?_eq_some_iff.1 hr').1
  obtain ⟨r,hr⟩ : ∃ r, (mosaicRequests e.1.key.requests)[i]? = some r := ⟨_,List.getElem?_eq_getElem hl⟩
  have hs := (hw.form.form i r rq' hr hr').1
  obtain ⟨j,hv⟩ := (S.valid i r hr).exists
  have hin := S.inside i hi
  obtain ⟨-,-,-,hv⟩ := hv
  rw [P562.readMosaicPiece_request] at hv
  cases r with
  | fresh A => cases rq' <;> simp [SameRequest] at hs; simp [MosaicRequest.times] at hk
  | bridge A ε => cases rq' <;> simp [SameRequest] at hs; simp [MosaicRequest.times] at hk
  | face A ε => cases rq' <;> simp [SameRequest] at hs; simp [MosaicRequest.times] at hk
  | chunk A ε s s' => exact absurd (.inl ⟨A,ε,rfl⟩) (hn _ hr s s')
  | central s s' => exact absurd (.inr rfl) (hn _ hr s s')
  | sweep A s s' =>
    cases rq' <;> simp only [SameRequest] at hs
    case sweep A' u u' =>
    obtain ⟨⟨i1,-,-⟩,⟨i2,-,-⟩,-⟩ := hv
    obtain ⟨l,l1,l2⟩ := S.sweep i hi A s s' hr
    obtain ⟨l₁,g1,g2,σ,g3,g4,g5⟩ := sweep_clock ht ha hd W hR.2.1 hU l1 (l2 ▸ hin)
    have K := fun w' (hw' : Exact x y z a e p ω' h' l' w') => cy.sweep h' (w',l') i A' u u' l₁ hr' (hw'.bands _ (List.mem_of_getElem? hr') _ (by simp [MosaicRequest.times]))
      (hw'.bands _ (List.mem_of_getElem? hr') _ (by simp [MosaicRequest.times])) g1 (by rw [hw'.pieces i, l2, g2]) lo' hi' k
    simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with hk | hk
    · obtain ⟨lo,hi,rfl⟩ := same_mark hs.1 hk.symm
      exact ⟨lo,hi,band i1,(l₁.2.1 : ℝ),⟨_,⟨σ,g3,rfl⟩,by rw [(cx.sweep _ p.2 i A _ _ l hr i1 i2 l1 l2 lo hi k).1 rfl]; exact g4⟩,fun w' hw' => by rw [hk]; exact (K w' hw').1 hk.symm⟩
    · obtain ⟨lo,hi,rfl⟩ := same_mark hs.2 hk.symm
      exact ⟨lo,hi,band i2,(l₁.2.2 : ℝ),⟨_,⟨σ,g3,rfl⟩,by rw [(cx.sweep _ p.2 i A _ _ l hr i1 i2 l1 l2 lo hi k).2 rfl]; exact g5⟩,fun w' hw' => by rw [hk]; exact (K w' hw').2 hk.symm⟩
  | terminal A s =>
    cases rq' <;> simp only [SameRequest] at hs
    case terminal A' u =>
    obtain ⟨⟨i1,-,-⟩,-⟩ := hv
    obtain ⟨l,l1,l3,l2⟩ := S.terminal i hi A s hr
    obtain ⟨l₁,g1,g2,σ,g3,g4⟩ := rest_clock ht ha hd W hE hU l1 l3 (l2 ▸ hin)
    simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at hk
    obtain ⟨lo,hi,rfl⟩ := same_mark hs hk.symm
    exact ⟨lo,hi,band i1,(l₁.2.1 : ℝ),⟨_,⟨σ,g3,rfl⟩,by rw [cx.terminal _ p.2 i A _ l hr i1 l1 l2 lo hi k rfl]; exact g4⟩,fun w' hw' => by
      rw [hk]; exact cy.terminal h' (w',l') i A' u l₁ hr' (hw'.bands _ (List.mem_of_getElem? hr') _ (by simp [MosaicRequest.times])) g1 (by rw [hw'.pieces i, l2, g2]) lo' hi' k hk.symm⟩
end Clocks

/-! Rings. -/

/-- Two rings which correspond to each other: common arcs in W have their ends at corresponding places; g is locally affine. Finitely many places (the two ends of the numbering) are left out. -/
structure RingsMatch (z a : ℂ) (W : Set ℂ) (φ φ' : ℝ → ST1.Sphere) (g : ℝ → ℝ) (N : Set ℝ) (B : Set (ℝ × ℝ)) : Prop where
  few : N.Countable
  count : B.Countable
  slope : ∀ c ∈ B, c.1 ≠ 0
  ends : ∀ T T' s s' : ℝ, 0 ≤ T → T < T' → T' ≤ 1 → 0 ≤ s → s < s' → s' ≤ 1 → φ '' Icc T T' ⊆ pt '' W → φ' '' Icc s s' = affineSphere z a ⁻¹' (φ '' Icc T T') →
    (T ∉ N → s = g T ∧ ∃ c ∈ B, s = c.1 * T + c.2) ∧ (T' ∉ N → s' = g T' ∧ ∃ c ∈ B, s' = c.1 * T' + c.2)

theorem affine_onto (z : ℂ) {a : ℂ} (ha : a ≠ 0) : Function.Surjective (affineSphere z a) := by
  obtain ⟨B,hB⟩ := P1625.affine_homeo z ha
  rw [← hB]; exact B.surjective

/-- **Rings**, for one list l of ranks and one request i. -/
theorem ring_timed (ha : a ≠ 0) {ω : Ω} {ω' : Ω'} {D D' : K13.Data} {W : Window}
    (ax : ∀ h l i r t t', (mosaicRequests h)[i]? = some r → CutsRing r t t' → RingShown x ω h l i r → ∃ b n c, ShowsArcs x ω D h l i r t t' b n c)
    (ay : ∀ h l i r t t', (mosaicRequests h)[i]? = some r → CutsRing r t t' → RingShown y ω' h l i r → ∃ b n c, ShowsArcs y ω' D' h l i r t t' b n c)
    (hm : ∀ b n c b' n' c', RingOf (surfaceInput x ω) D b n c → RingOf (surfaceInput y ω') D' b' n' c' → (b' = [] ↔ b = []) →
      core .marks (surfaceInput y ω') b' = affineSphere z a ⁻¹' core .marks (surfaceInput x ω) b →
      ∃ g N B, RingsMatch z a (points (seen z a W)) (ringPath D n c (leftOf (surfaceInput x ω) b)) (ringPath D' n' c' (leftOf (surfaceInput y ω') b')) g N B)
    (h' : ℕ) (l' l : List ℕ) (i : ℕ) : ∃ (N : Set ℝ) (B : Set (ℝ × ℝ)), N.Countable ∧ B.Countable ∧ (∀ c ∈ B, c.1 ≠ 0) ∧ ∀ s : Seeds, Seen x e (points (seen z a W)) (ω,(s,l)) → i ∈ e.1.groups.getD e.2.val [] →
      (∀ lo hi k, lo < hi → mosaicTime (s,l) (.mark lo hi k) ∉ N) → (∃ r t t', (mosaicRequests e.1.key.requests)[i]? = some r ∧ CutsRing r t t') → Timed x y z a e h' l' (ω,(s,l)) ω' B i := by
  by_cases H : ∃ s w r t t', Seen x e (points (seen z a W)) (ω,(s,l)) ∧ Exact x y z a e (ω,(s,l)) ω' h' l' w ∧ (mosaicRequests e.1.key.requests)[i]? = some r ∧ CutsRing r t t'
  swap
  · refine ⟨∅,∅,countable_empty,countable_empty,fun _ h => h.elim,fun s hs _ _ ⟨r,t,t',h1,h2⟩ w hw => absurd ⟨s,w,r,t,t',hs,hw,h1,h2⟩ H⟩
  obtain ⟨s₀,w₀,r,t,t',S₀,X₀,hr,hc⟩ := H
  obtain ⟨r',hr'⟩ : ∃ r', (mosaicRequests h')[i]? = some r' :=
    ⟨_,List.getElem?_eq_getElem (by rw [X₀.form.length]; exact (List.getElem?_eq_some_iff.1 hr).1)⟩
  have hf := X₀.form.form i r r' hr hr'
  obtain ⟨u,u',hc',m1,m2,hj⟩ : ∃ u u', CutsRing r' u u' ∧ SameTime t u ∧ SameTime t' u' ∧ r'.isJump = r.isJump := by
    have hs := hf.1
    rcases hc with ⟨A,ε,rfl⟩ | rfl
    · cases r' <;> simp only [SameRequest] at hs
      exact ⟨_,_,.inl ⟨_,_,rfl⟩,hs.1,hs.2,rfl⟩
    · cases r' <;> simp only [SameRequest] at hs
      exact ⟨_,_,.inr rfl,hs.1,hs.2,rfl⟩
  have times {q : MosaicRequest} {v v' : MosaicTime} (h : CutsRing q v v') : q.times = [v,v'] := by rcases h with ⟨A,ε,rfl⟩ | rfl <;> rfl
  obtain ⟨b,n,c,A⟩ := ax _ l i r t t' hr hc (.inl ⟨s₀,S₀.valid i r hr⟩)
  -- arcs of x
  have xa : ∀ s, Seen x e (points (seen z a W)) (ω,(s,l)) → t.Interior (s,l) ∧ t'.Interior (s,l) ∧ mosaicTime (s,l) t < mosaicTime (s,l) t' ∧ mosaicTime (s,l) t' ≤ 1 ∧
      pieceAt x e.1.key.requests (ω,(s,l)) i = ringPath D n c (leftOf (surfaceInput x ω) b) '' Icc (mosaicTime (s,l) t) (mosaicTime (s,l) t') := fun s S => by
    obtain ⟨j,hv⟩ := (S.valid i r hr).exists
    obtain ⟨v1,v2,v3,v4⟩ := valid_ring hc hv
    have := A.arc s v1 v2 (by rw [min_eq_left v4]; exact v3)
    rw [min_eq_left v4] at this
    exact ⟨v1,v2,v3,v4,this⟩
  have ne : ∀ s w, Seen x e (points (seen z a W)) (ω,(s,l)) → Exact x y z a e (ω,(s,l)) ω' h' l' w → (pieceAt y h' (ω',(w,l')) i).Nonempty := fun s w S X => by
    obtain ⟨-,-,v3,-,v5⟩ := xa s S
    rw [X.pieces i, v5]
    exact ((nonempty_Icc.2 v3.le).image _).preimage (affine_onto z ha)
  have cx : r.isJump = true → P1995.jumpAt y h' (ω',(w₀,l')) i = affineSphere z a ⁻¹' core .marks (surfaceInput x ω) b := fun h => by
    rw [X₀.jumps i r hr h]; exact congrArg _ (A.child h s₀)
  obtain ⟨b',n',c',A'⟩ := ay _ l' i r' u u' hr' hc' (.inr ⟨w₀,ne s₀ w₀ S₀ X₀,fun h => by
    rw [cx (hj ▸ h)]
    obtain ⟨B,hB⟩ := P1625.affine_homeo z ha
    rw [← hB, ← B.preimage_interior]
    exact A.ring.inner.preimage B.surjective⟩)
  have hroot : b' = [] ↔ b = [] := by rw [A'.root, A.root, hj]
  have hcore : core .marks (surfaceInput y ω') b' = affineSphere z a ⁻¹' core .marks (surfaceInput x ω) b := by
    cases h : r.isJump with
    | true => rw [← A'.child (hj.trans h) w₀]; exact cx h
    | false =>
      rw [← A.whole h, ← A'.whole (hj.trans h)]
      have := X₀.callers i r r' hr hr' 0 (Nat.zero_le _)
      simpa using this
  obtain ⟨g,N,B,M⟩ := hm b n c b' n' c' A.ring A'.ring hroot hcore
  refine ⟨N ∪ ⋃ q ∈ B, {T | q.1 * T + q.2 = 1},B,M.few.union (M.count.biUnion fun q hq => ?_),M.count,M.slope,fun s S hi hN _ w X rq' hrq lo' hi' k hk => ?_⟩
  · refine Set.Subsingleton.countable fun T hT T' hT' => mul_left_cancel₀ (M.slope q hq) (add_right_cancel (b := q.2) ?_)
    exact (show _ = (1:ℝ) from hT).trans (show _ = (1:ℝ) from hT').symm
  rw [hr'] at hrq; cases hrq
  obtain ⟨v1,v2,v3,v4,v5⟩ := xa s S
  have hin : ringPath D n c (leftOf (surfaceInput x ω) b) '' Icc (mosaicTime (s,l) t) (mosaicTime (s,l) t') ⊆ pt '' points (seen z a W) := v5 ▸ S.inside i hi
  have K : ∀ w', Exact x y z a e (ω,(s,l)) ω' h' l' w' → _ := fun w' X' => by
    have b1 := X'.bands r' (List.mem_of_getElem? hr') u (by rw [times hc']; simp)
    have b2 := X'.bands r' (List.mem_of_getElem? hr') u' (by rw [times hc']; simp)
    have h1 : mosaicTime (w',l') u < min (mosaicTime (w',l') u') 1 := by
      by_contra h
      have := ne s w' S X'
      rw [A'.none w' b1 b2 h] at this
      exact not_nonempty_empty this
    exact M.ends _ _ _ _ (time_nonneg v1) v3 v4 (time_nonneg b1) h1 (min_le_right _ _) hin (by rw [← A'.arc w' b1 b2 h1, X'.pieces i, v5])
  rw [times hc'] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with hk | hk
  · obtain ⟨lo,hi,rfl⟩ := same_mark m1 hk.symm
    have h0 : mosaicTime (s,l) (.mark lo hi k) ∉ N := fun h => hN lo hi k (band v1) (.inl h)
    refine ⟨lo,hi,band v1,g (mosaicTime (s,l) (.mark lo hi k)),?_,fun w' X' => by rw [hk]; exact ((K w' X').1 h0).1⟩
    obtain ⟨h1,q,h2,h3⟩ := (K w X).1 h0
    exact ⟨q,h2,h1.symm.trans h3⟩
  · obtain ⟨lo,hi,rfl⟩ := same_mark m2 hk.symm
    have h0 : mosaicTime (s,l) (.mark lo hi k) ∉ N := fun h => hN lo hi k (band v2) (.inl h)
    refine ⟨lo,hi,band v2,g (mosaicTime (s,l) (.mark lo hi k)),?_,fun w' X' => ?_⟩
    · obtain ⟨h1,q,h2,h3⟩ := (K w X).2 h0
      exact ⟨q,h2,h1.symm.trans h3⟩
    · obtain ⟨h1,q,h2,h3⟩ := (K w' X').2 h0
      have h4 : min (mosaicTime (w',l') u') 1 ≠ 1 := fun h => hN lo hi k (band v2) (.inr (mem_iUnion₂.2 ⟨q,h2,h3.symm.trans h⟩))
      rw [hk, ← h1]
      rcases min_choice (mosaicTime (w',l') u') 1 with h | h
      · exact h.symm
      · exact absurd h h4

end CriticalFK.P2068
