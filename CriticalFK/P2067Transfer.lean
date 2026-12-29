import CriticalFK.P2067Write
import CriticalFK.P1752Ring

/-! P2067: **the new list of requests** (`transfer`). It has the form of the old one, it names the children of one caller with one cutoff, no slice has the code of the address of an earlier terminal, and every set which a request cuts out of x is cut out of y by the request with the same number. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2067
open I01 P701 P1621 P1622 P598 P1998 P1995 P1996

variable {m : ℕ} {v v' : SurfaceInput} {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0} {q : MosaicRequests} {u : MosaicMarks}

theorem Cast.named (C : Cast m v v' φ θ q u) {i : ℕ} {r : MosaicRequest} (h : q[i]? = some r) : r.address ∈ Named m v := (C.below i r h).1

/-- The number of a designated child is below m. -/
theorem Cast.child_lt (C : Cast m v v' φ θ q u) {i : ℕ} {A b : S12.Address} {n k τ} (hb : TreeName v A b) (h : JumpIs v q u i A b n k τ) : Encodable.encode (kid b n) < m := by
  obtain ⟨r,face,ε,h1,rfl,h3,h4,h5,-⟩ := h
  obtain ⟨b',n',g1,g2,g3⟩ := (C.below i r h1).2 face ε h3
  obtain rfl := name_unique C.fine _ hb g1
  rwa [picks_unique C.fine (by exact_mod_cast h4) h5 g2]

/-- New cutoffs and ranks, chosen as functions. -/
theorem Cast.cutoffs (C : Cast m v v' φ θ q u) : ∃ E : S12.Address → Bool → ℚ → ℕ → ℚ × ℕ, ∀ A face (ε : ℚ) rank b n, TreeName v A b → Encodable.encode b < m → Encodable.encode (kid b n) < m →
    0 < ε → Picks v b face ε rank n → 0 < (E A face ε rank).1 ∧ ∃ n', φ (kid b n) = kid (φ b) n' ∧ (∀ k τ, BornAt v b n k τ → BornAt v' (φ b) n' k (θ b τ)) ∧
      Picks v' (φ b) face (E A face ε rank).1 (E A face ε rank).2 n' := by
  have key : ∀ A face (ε : ℚ) rank, ∃ p : ℚ × ℕ, ∀ b n, TreeName v A b → Encodable.encode b < m → Encodable.encode (kid b n) < m →
      0 < ε → Picks v b face ε rank n → 0 < p.1 ∧ ∃ n', φ (kid b n) = kid (φ b) n' ∧ (∀ k τ, BornAt v b n k τ → BornAt v' (φ b) n' k (θ b τ)) ∧ Picks v' (φ b) face p.1 p.2 n' := by
    intro A face ε rank
    by_cases h : ∃ b n, TreeName v A b ∧ Encodable.encode b < m ∧ Encodable.encode (kid b n) < m ∧ 0 < ε ∧ Picks v b face ε rank n
    · obtain ⟨b,n,h1,h2,h3,h4,h5⟩ := h
      obtain ⟨ε',rank',n',e1,e2,e3,e4⟩ := jump_code C.fine' C.partners b face ε rank n h2 h3 h5
      refine ⟨(ε',rank'),fun b' n₁ g1 _ _ g4 g5 => ?_⟩
      obtain rfl := name_unique C.fine _ h1 g1
      obtain rfl := picks_unique C.fine (by exact_mod_cast h4) h5 g5
      exact ⟨e1,n',e2,e3,e4⟩
    · exact ⟨(0,0),fun b n g1 g2 g3 g4 g5 => absurd ⟨b,n,g1,g2,g3,g4,g5⟩ h⟩
  choose E hE using key
  exact ⟨E,hE⟩

/-- One cutoff in the names of all children of one caller: `P1629.NormalQ.cut` for a list of requests, `P1995.Exact.cut`. -/
def CutOnce (q : MosaicRequests) : Prop :=
  ∃ κ : S12.Address → ℚ, (∀ n, 0 < κ n) ∧ ∀ n s, P865.Occurs q (P873.child n s) → ∃ f ρ, s = P865.kid f (κ n) ρ

/-- No slice of a ring has a number which is the code of the address of an earlier terminal: `P1995.Exact.free` for a list of requests. -/
def CutFree (q : MosaicRequests) : Prop :=
  ∀ (i j : ℕ) (a : S12.Address) (t : MosaicTime) (r : MosaicRequest), q[i]? = some (.terminal a t) → q[j]? = some r → P1752.isCut r = true → i < j → Encodable.encode a ≠ j

/-- The code of an address is larger than its last letter. -/
theorem code_last : ∀ (l : S12.Address) (s : ℕ), s < Encodable.encode (l ++ [s])
  | [], s => by rw [List.nil_append, Encodable.encode_list_cons]; exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)
  | k :: l, s => by
    rw [List.cons_append, Encodable.encode_list_cons]
    exact (code_last l s).trans_le ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

/-- The beginnings of the addresses in q. -/
def Listed (q : MosaicRequests) : Set S12.Address := {A | ∃ r ∈ q, ∃ n ≤ r.address.length, A = r.address.take n}

theorem Listed.init {A : S12.Address} {i : ℕ} (h : A ++ [i] ∈ Listed q) : A ∈ Listed q := by
  obtain ⟨r,h1,n,hn,h2⟩ := h
  have e := congrArg List.length h2
  rw [List.length_append, List.length_take, List.length_singleton] at e
  have h3 := congrArg (List.take A.length) h2
  rw [List.take_left, List.take_take, min_eq_left (by omega)] at h3
  exact ⟨r,h1,A.length,by omega,h3⟩

theorem under_take (r : S12.Address) (n : ℕ) (h : r.take n ≠ []) : P865.Under (r.take n) r := by
  have key : ∀ l A : S12.Address, A ≠ [] → P865.Under A (A ++ l) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro A _; rw [List.append_nil]; exact .refl
    | append_singleton l i ih =>
      intro A hA
      refine (ih A hA).tail ⟨i,?_⟩
      rw [P873.child, ite_eq_right (by simp [hA]), List.append_assoc]
  have := key (r.drop n) _ h
  rwa [List.take_append_drop] at this

theorem child_of (A : S12.Address) (i : ℕ) (h : A = [] → i ≠ 0) : ∃ s, P873.child A s = A ++ [i] ∧ i = if A = [] then s + 1 else s := by
  by_cases hA : A = []
  · subst hA
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (h rfl)
    exact ⟨s,by simp [P873.child],by simp⟩
  · exact ⟨i,by simp [P873.child, hA],by simp [hA]⟩

theorem occurs_listed {A : S12.Address} (h : A ∈ Listed q) (hA : A ≠ []) : P865.Occurs q A := by
  obtain ⟨r,h1,n,-,rfl⟩ := h
  refine ⟨r,h1,fun hc => hA ?_,under_take _ _ hA⟩
  cases r <;> simp_all [P873.IsCentral, MosaicRequest.address]

theorem listed_occurs {A : S12.Address} (h : P865.Occurs q A) : A ∈ Listed q := by
  obtain ⟨r,h1,-,h2⟩ := h
  exact ⟨r,h1,A.length,h2.length.1,h2.length.2.symm⟩

/-- In a list with one cutoff for each caller the letters are old letters with this cutoff. -/
theorem old_letters {κ : S12.Address → ℚ} (h : ∀ n s, P865.Occurs q (P873.child n s) → ∃ f ρ, s = P865.kid f (κ n) ρ) (A : S12.Address) (i : ℕ) (hi : A ++ [i] ∈ Listed q) : OldLetter (κ A) A i := by
  have ho := occurs_listed hi (by simp)
  unfold OldLetter
  split_ifs with hA
  · subst hA
    cases i with
    | zero => trivial
    | succ i => exact h [] i (by simpa [P873.child] using ho)
  · exact h A i (by rw [P873.child, ite_eq_right hA]; exact ho)

/-- **The new list.** -/
theorem transfer (C : Cast m v v' φ θ q u) (hcut : CutOnce q) (hfree : CutFree q) {ρ ρ' : S12.Address → ℝ → ST1.Sphere} {H : S12.Address → ℝ → ℝ}
    (hR : ∀ d, Encodable.encode d < m → (d = [] ∨ ∃ b n k τ c, d = kid b n ∧ Encodable.encode b < m ∧ BornAt v b n k τ ∧ nodeAt v d = some c ∧ c.2.1 = true) → RingMatch (ρ d) (ρ' (φ d)) (H d)) :
    ∃ (q' : MosaicRequests) (l' : List ℕ) (w : Seeds), SameForm q q' ∧ marksHaveShape q' (w,l') ∧ (∀ r ∈ q', ∀ t ∈ r.times, t.Interior (w,l')) ∧ (∀ key, w key ∈ Ioo (0 : ℝ) 1) ∧ CutOnce q' ∧ CutFree q' ∧
      ∀ (i : ℕ) (r r' : MosaicRequest), q[i]? = some r → q'[i]? = some r' →
        (∀ n b, TreeName v (r.address.take n) b → n ≤ r.address.length → TreeName v' (r'.address.take n) (φ b)) ∧
        (∀ b S, TreeName v r.address b → Shape v ρ q u i b S r → Shape v' ρ' q' (w,l') i (φ b) S r') ∧
        ∀ b n k τ, TreeName v r.address b → JumpIs v q u i r.address b n k τ → ∃ n', φ (kid b n) = kid (φ b) n' ∧ JumpIs v' q' (w,l') i r'.address (φ b) n' k (θ b τ) := by
  have F := C.fine
  have P := C.partners
  obtain ⟨κ₀,-,hκ⟩ := hcut
  have inN : Listed q ⊆ Named m v := by
    rintro _ ⟨r,hr,n,hn,rfl⟩ k hk
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 hr
    rw [List.length_take] at hk
    rw [List.take_take, min_eq_left (by omega)]
    exact C.named hi k (by omega)
  have inG : ∀ {i : ℕ} {r : MosaicRequest} (n : ℕ), q[i]? = some r → r.address.take n ∈ Listed q := fun {i r} n h => by
    rcases le_total n r.address.length with h1 | h1
    · exact ⟨r,List.mem_of_getElem? h,n,h1,rfl⟩
    · exact ⟨r,List.mem_of_getElem? h,_,le_rfl,by rw [List.take_length, List.take_of_length_le h1]⟩
  have inG' : ∀ {i : ℕ} {r : MosaicRequest}, q[i]? = some r → r.address ∈ Listed q := fun {i r} h => ⟨r,List.mem_of_getElem? h,_,le_rfl,(List.take_length ..).symm⟩
  obtain ⟨ℓ,κ',k0,kM,k1,n1,n2,n3⟩ := codes F C.fine' P q.length (fun A i h => Listed.init h) inN (old_letters hκ)
  obtain ⟨E,hE⟩ := C.cutoffs
  obtain ⟨lo,hi,w,w1,w2,w3⟩ := new_marks (θ := θ) F C.shape H
  set Ψ := recode ℓ [] with hΨ
  have Ψ0 : Ψ [] = [] := rfl
  set rk : ℕ → ℕ := fun i => u.2[i]?.getD 0 with hrk
  set q' : MosaicRequests := q.mapIdx fun i r => requestOf Ψ E lo hi (rk i) r with hq'
  set l' : List ℕ := q.mapIdx fun i r => rankOf E (rk i) r with hl'
  have at' : ∀ {i r}, q[i]? = some r → q'[i]? = some (requestOf Ψ E lo hi (rk i) r) := fun {i r} h => by rw [hq', List.getElem?_mapIdx, h]; rfl
  have rk' : ∀ {i r}, q[i]? = some r → l'[i]? = some (rankOf E (rk i) r) := fun {i r} h => by rw [hl', List.getElem?_mapIdx, h]; rfl
  have back : ∀ {i r'}, q'[i]? = some r' → ∃ r, q[i]? = some r ∧ r' = requestOf Ψ E lo hi (rk i) r := fun {i r'} h => by
    rw [hq', List.getElem?_mapIdx] at h
    obtain ⟨r,h1,h2⟩ := Option.map_eq_some_iff.1 h
    exact ⟨r,h1,h2.symm⟩
  have addr : ∀ i r, (requestOf Ψ E lo hi (rk i) r).address = Ψ r.address := fun i r => requestOf_address Ψ0 r
  have tk : ∀ A n, (Ψ A).take n = Ψ (A.take n) := fun A n => recode_take A [] n
  have len : ∀ A, (Ψ A).length = A.length := fun A => recode_length A []
  -- a designated jump
  have jump : ∀ {i A b n k τ}, TreeName v A b → JumpIs v q u i A b n k τ → ∃ n', φ (kid b n) = kid (φ b) n' ∧ JumpIs v' q' (w,l') i (Ψ A) (φ b) n' k (θ b τ) := by
    intro i A b n k τ hb hj
    have hlt := C.child_lt hb hj
    obtain ⟨r,face,ε,h1,rfl,h3,h4,h5,h6⟩ := hj
    obtain ⟨p0,n',e1,e2,e3⟩ := hE _ face ε (rk i) b n hb (Named.name F (C.named h1) hb) hlt h4 h5
    refine ⟨n',e1,_,face,(E r.address face ε (rk i)).1,at' h1,addr i r,by rw [requestOf_jump, h3]; rfl,p0,?_,e2 k τ h6⟩
    rw [show (w,l').2[i]? = _ from rk' h1]
    simp only [Option.getD_some, rankOf, h3]
    exact e3
  -- a cut of a clock
  have clock : ∀ {i r A b late t s}, q[i]? = some r → markAxis (rk i) r = (0,A,0,0) → t ∈ r.times → A ∈ Named m v → TreeName v A b → CutAt v q u A b late t s →
      CutAt v' q' (w,l') (Ψ A) (φ b) late (timeOf lo hi t) (θ b s) := by
    intro i r A b late t s hi hax ht hA hb hc
    have R := P.route b (Named.name F hA hb)
    cases t with
    | start => exact ⟨hc.1,by rw [hc.2]; exact map_bot (θ b)⟩
    | stop => exact hc
    | mark a c k =>
      obtain ⟨c1,c2,c3⟩ := hc
      have h0 : 0 < θ b s := by
        have := (θ b).lt_iff_lt.2 c2
        rwa [show θ b 0 = 0 from map_bot (θ b)] at this
      exact ⟨(w3 k _ l' (NNReal.coe_pos.2 h0) ⟨i,r,a,c,hi,ht,.inl ⟨by rw [hax],b,s,by rw [hax]; exact hb,c1,rfl⟩⟩).symm,h0,unborn_same R c3⟩
    | beforeJump j =>
      obtain ⟨c1,n,k,c2⟩ := hc
      obtain ⟨n',-,h⟩ := jump hb c2
      exact ⟨c1,n',k,h⟩
    | afterJump j =>
      obtain ⟨c1,n,k,c2⟩ := hc
      obtain ⟨n',-,h⟩ := jump hb c2
      exact ⟨c1,n',k,h⟩
  -- a cut of a ring
  have ringcut : ∀ {i r t c d}, q[i]? = some r → t ∈ r.times → RingMatch (ρ d) (ρ' (φ d)) (H d) → (∀ X, X = H d c → Place v θ H (markAxis (rk i) r) c X) → RingCut u t c →
      RingCut (w,l') (timeOf lo hi t) (H d c) ∧ c ∈ Icc (0 : ℝ) 1 := by
    intro i r t c d hi ht hM hP hc
    cases t with
    | start => rw [show c = 0 from hc]; exact ⟨hM.zero,by simp⟩
    | stop => rw [show c = 1 from hc]; exact ⟨hM.one,by simp⟩
    | mark a b k =>
      obtain ⟨c1,c2,c3⟩ := hc
      have hI : c ∈ Icc (0 : ℝ) 1 := ⟨c2.le,c3.le⟩
      have h0 : 0 < H d c := by have := hM.mono (by simp) hI c2; rwa [hM.zero] at this
      have h1 : H d c < 1 := by have := hM.mono hI (by simp) c3; rwa [hM.one] at this
      exact ⟨⟨(w3 k _ l' h0 ⟨i,r,a,b,hi,ht,c1 ▸ hP _ rfl⟩).symm,h0,h1⟩,hI⟩
    | beforeJump j => exact hc.elim
    | afterJump j => exact hc.elim
  refine ⟨q',l',w,⟨List.length_mapIdx,fun i r r' h h' => ?_,fun i j r s r' s' h g h' g' n hn l hl => ?_⟩,⟨?_,fun i r' h' hj => ?_,fun i j r' s' h' g' a b a' b' k h1 h2 => ?_⟩,fun r' hr' t ht => ?_,w1,?_,fun i j a t r' h1 h2 hr' hij => ?_,fun i r r' h h' => ?_⟩
  · obtain rfl := Option.some.inj ((at' h).symm.trans h')
    rw [addr]
    exact ⟨sameRequest_of r,n2 _ (inG' h),len _⟩
  · obtain rfl := Option.some.inj ((at' h).symm.trans h')
    obtain rfl := Option.some.inj ((at' g).symm.trans g')
    rw [addr, addr, tk, tk]
    exact ⟨n3 _ (inG n h) _ (inG l g),congrArg Ψ⟩
  · show l'.length = q'.length
    rw [hl', hq', List.length_mapIdx, List.length_mapIdx]
  · obtain ⟨r,h,rfl⟩ := back h'
    show l'[i]? = some 0
    rw [rk' h]
    rw [isJump_iff, requestOf_jump, Option.isSome_map] at hj
    unfold rankOf
    rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hj
    rw [hj]
  · obtain ⟨r,h,rfl⟩ := back h'
    obtain ⟨s,g,rfl⟩ := back g'
    rw [requestOf_times, List.mem_map] at h1 h2
    obtain ⟨t,t1,t2⟩ := h1
    obtain ⟨t',t1',t2'⟩ := h2
    obtain ⟨rfl,rfl,x1,x2,rfl⟩ := mark_of t2
    obtain ⟨rfl,rfl,y1,y2,rfl⟩ := mark_of t2'
    refine ⟨rfl,rfl,?_⟩
    rw [show (w,l').2[i]? = _ from rk' h, show (w,l').2[j]? = _ from rk' g, Option.getD_some, Option.getD_some, markAxis_of, markAxis_of]
    exact congrArg _ (C.shape.2.2 i j r s h g _ _ _ _ k t1 t1').2.2
  · obtain ⟨i,hi'⟩ := List.mem_iff_getElem?.1 hr'
    obtain ⟨r,h,rfl⟩ := back hi'
    rw [requestOf_times, List.mem_map] at ht
    obtain ⟨t,-,rfl⟩ := ht
    cases t with
    | mark a b k => exact w2 k l'
    | _ => trivial
  · -- one cutoff for each new caller
    have back' : ∀ B ∈ Listed q', ∃ A ∈ Listed q, Ψ A = B := by
      rintro _ ⟨r',hr',n,-,rfl⟩
      obtain ⟨i,hi'⟩ := List.mem_iff_getElem?.1 hr'
      obtain ⟨r,h,rfl⟩ := back hi'
      exact ⟨_,inG n h,by rw [addr, tk]⟩
    refine ⟨fun B => if h : ∃ A ∈ Listed q, Ψ A = B then κ' h.choose else 1,fun B => ?_,fun B s ho => ?_⟩
    · dsimp only; split_ifs
      · exact k0 _
      · exact one_pos
    · obtain ⟨A₁,g1,g2⟩ := back' _ (listed_occurs ho)
      rcases List.eq_nil_or_concat A₁ with rfl | ⟨A,i,rfl⟩
      · have := congrArg List.length g2
        rw [len, P873.child] at this
        split_ifs at this <;> simp at this
      rw [List.concat_eq_append] at g1 g2
      have g3 := Listed.init g1
      have g4 : Ψ A ++ [ℓ A i] = P873.child B s := by rw [← g2]; exact (recode_append A [] i).symm
      have nil : Ψ A = [] ↔ A = [] := by rw [← List.length_eq_zero_iff, len, List.length_eq_zero_iff]
      have hl := k1 A i g1
      have g5 : Ψ A = B ∧ ∃ f ρ, s = P865.kid f (κ' A) ρ := by
        by_cases hB : B = []
        · subst hB
          have g6 := congrArg List.length g4
          simp only [P873.child, ite_true, List.length_append, List.length_singleton] at g6
          have g7 : A = [] := nil.1 (List.length_eq_zero_iff.1 (by omega))
          refine ⟨nil.2 g7,?_⟩
          subst g7
          have g8 : ℓ [] i = s + 1 := by simpa [P873.child, Ψ0] using g4
          unfold NewLetter at hl
          rw [ite_eq_left rfl] at hl
          cases i with
          | zero => rw [show ℓ [] 0 = 0 from hl] at g8; omega
          | succ i =>
            obtain ⟨j',e,f,ρ,-,h2⟩ := hl
            exact ⟨f,ρ,by omega⟩
        · rw [P873.child, ite_eq_right hB] at g4
          obtain ⟨g6,g7⟩ := List.append_inj' g4 rfl
          refine ⟨g6,?_⟩
          have hA : A ≠ [] := fun h => hB (g6 ▸ nil.2 h)
          unfold NewLetter at hl
          rw [ite_eq_right hA] at hl
          obtain ⟨f,ρ,-,h2⟩ := hl
          exact ⟨f,ρ,(List.singleton_injective g7).symm.trans h2⟩
      obtain ⟨g6,f,ρ,g7⟩ := g5
      have hex : ∃ A ∈ Listed q, Ψ A = B := ⟨A,g3,g6⟩
      refine ⟨f,ρ,?_⟩
      dsimp only
      rw [dite_eq_left hex, n3 _ hex.choose_spec.1 _ g3 (hex.choose_spec.2.trans g6.symm)]
      exact g7
  · -- no slice has the code of the address of an earlier terminal
    obtain ⟨r₀,g1,e1⟩ := back h1
    obtain ⟨r₁,g2,rfl⟩ := back h2
    have hj : j < q.length := (List.getElem?_eq_some_iff.1 g2).1
    have hc : P1752.isCut r₁ = true := by cases r₁ <;> first | rfl | exact hr'
    cases r₀ <;> simp only [requestOf, reduceCtorEq, MosaicRequest.terminal.injEq] at e1
    rename_i A t₀
    obtain ⟨rfl,-⟩ := e1
    rcases List.eq_nil_or_concat A with rfl | ⟨A,s,rfl⟩
    · rw [Ψ0]; exact (Nat.zero_le i).trans_lt hij |>.ne
    rw [List.concat_eq_append] at g1 ⊢
    have e : Ψ (A ++ [s]) = Ψ A ++ [ℓ A s] := recode_append A [] s
    have big : q.length < ℓ A s → Encodable.encode (Ψ (A ++ [s])) ≠ j := fun h => by
      rw [e]; exact ((hj.trans h).trans (code_last _ _)).ne'
    have hl := k1 A s (inG' g1)
    unfold NewLetter at hl
    split_ifs at hl with hA
    · subst hA
      cases s with
      | zero =>
        rw [e, show ℓ [] 0 = 0 from hl]
        exact hfree i j _ t₀ r₁ g1 g2 hc hij
      | succ s =>
        obtain ⟨j',e',f,ρ,-,rfl⟩ := hl
        exact big (by rw [e']; exact (kM _ f ρ).trans (Nat.lt_succ_self _))
    · obtain ⟨f,ρ,-,h⟩ := hl
      exact big (by rw [h]; exact kM _ f ρ)
  · obtain rfl := Option.some.inj ((at' h).symm.trans h')
    have hN := C.named h
    refine ⟨fun n b hb _ => ?_,fun b S hb hS => ?_,fun b n k τ hb hj => ?_⟩
    · rw [addr, tk]; exact n1 _ (inG n h) b hb
    swap
    · rw [addr]; exact jump hb hj
    have hlt := Named.name F hN hb
    have R := P.route b hlt
    have face : ∀ {A n k τ}, A = r.address → (jumpOf r).map Prod.fst = some true → JumpIs v q u i A b n k τ → RingMatch (ρ (kid b n)) (ρ' (φ (kid b n))) (H (kid b n)) := by
      rintro _ n k τ rfl hf hj
      refine hR _ (C.child_lt hb hj) (.inr ?_)
      obtain ⟨r₀,f,ε,h1,-,h3,-,h5,h6⟩ := hj
      cases Option.some.inj (h.symm.trans h1)
      rw [h3] at hf
      obtain rfl : f = true := Option.some.inj hf
      obtain ⟨-,⟨-,c,-,g2,g3,-⟩,-⟩ := h5
      exact ⟨b,n,k,τ,c,rfl,hlt,h6,g2,g3⟩
    cases r with
    | fresh A => exact hS
    | sweep A t t' =>
      obtain ⟨s,s',h1,h2,h3,h4,rfl⟩ := hS
      exact ⟨θ b s,θ b s',clock h rfl (by simp [MosaicRequest.times]) hN hb h1,clock h rfl (by simp [MosaicRequest.times]) hN hb h2,(θ b).lt_iff_lt.2 h3,alive_same R h4,(span_same R s s').symm⟩
    | terminal A t =>
      obtain ⟨s,h1,h2,rfl⟩ := hS
      exact ⟨θ b s,clock h rfl (by simp [MosaicRequest.times]) hN hb h1,alive_same R h2,(rest_same R h2).symm⟩
    | bridge A ε =>
      obtain ⟨n,k,τ,h1,rfl⟩ := hS
      obtain ⟨n',-,h2⟩ := jump hb h1
      exact ⟨n',k,θ b τ,h2,(tip_same R τ).symm⟩
    | face A ε =>
      obtain ⟨n,k,τ,h1,rfl⟩ := hS
      obtain ⟨n',e,h2⟩ := jump hb h1
      have M := face rfl rfl h1
      refine ⟨n',k,θ b τ,h2,?_⟩
      have := M.arcs 0 (by simp) 1 (by simp) one_pos
      rw [M.zero, M.one, e] at this
      exact this.symm
    | chunk A ε t t' =>
      obtain ⟨n,k,τ,c,c',h1,h2,h3,h4,rfl⟩ := hS
      obtain ⟨n',e,h5⟩ := jump hb h1
      have M := face rfl rfl h1
      have hP : ∀ c X, X = H (kid b n) c → Place v θ H (markAxis (rk i) (.chunk A ε t t')) c X := by
        rintro c X rfl
        obtain ⟨r₀,f,ε₀,g1,-,g3,g4,g5,-⟩ := h1
        cases Option.some.inj (h.symm.trans g1)
        cases g3
        exact .inr (.inl ⟨rfl,b,n,hb,g4,g5,rfl⟩)
      obtain ⟨r1,r2⟩ := ringcut h (by simp [MosaicRequest.times]) M (hP c) h2
      obtain ⟨r3,r4⟩ := ringcut h (by simp [MosaicRequest.times]) M (hP c') h3
      refine ⟨n',k,θ b τ,_,_,h5,r1,r3,M.mono r2 r4 h4,?_⟩
      rw [← e]
      exact (M.arcs c r2 c' r4 h4).symm
    | central t t' =>
      obtain ⟨c,c',h2,h3,h4,rfl⟩ := hS
      obtain rfl : b = [] := hb
      have M := hR [] hlt (.inl rfl)
      have hP : ∀ c X, X = H [] c → Place v θ H (markAxis (rk i) (.central t t')) c X := fun c X e => .inr (.inr ⟨rfl,e⟩)
      obtain ⟨r1,r2⟩ := ringcut h (by simp [MosaicRequest.times]) M (hP c) h2
      obtain ⟨r3,r4⟩ := ringcut h (by simp [MosaicRequest.times]) M (hP c') h3
      refine ⟨_,_,r1,r3,M.mono r2 r4 h4,?_⟩
      have e := (M.arcs c r2 c' r4 h4).symm
      rw [P.blue] at e
      exact e

end CriticalFK.P2067
