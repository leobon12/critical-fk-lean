import CriticalFK.P2150Names
import CriticalFK.P2150Move

/-! P2150, part 5: the list of requests of a tiling. L is the family in the order in which it is asked for: passages and negative jumps, slices, terminals. `req` asks for one part, `asks`: with marks at the places g the request number n asks for
the moved part `mv g (L n)`. The clauses of `Tiles` on shape, bands, names, `free`, `late`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2150
open I01 P1548
open P598 (BornAt nodeAt lifeOf perimOf below' kid)
open P2067 (TreeFine)
open P1995 (TreeName Picks)

/-- Numbers for the names, the jumps and the bands. -/
structure Code where
  N : S12.Address → S12.Address
  κ : S12.Address → ℚ
  E : S12.Address → ℚ
  R : S12.Address → ℕ → ℕ
  ix : S12.Address → ℕ → ℕ
  lo : ℕ → ℚ
  hi : ℕ → ℚ

variable (c : Code)

def Code.from (a : S12.Address) : Stop → MosaicTime
  | .start => .start
  | .jump i => .afterJump (c.ix a i)
  | .mark k _ => .mark (c.lo k) (c.hi k) k

def Code.to (a : S12.Address) : Stop → MosaicTime
  | .start => .start
  | .jump i => .beforeJump (c.ix a i)
  | .mark k _ => .mark (c.lo k) (c.hi k) k

def Code.cut : Cut → MosaicTime
  | .start => .start
  | .stop => .stop
  | .mark k _ => .mark (c.lo k) (c.hi k) k

def Code.req : Part → MosaicRequest
  | .sweep a e f => .sweep (c.N a) (c.from a e) (c.to a f)
  | .rest a e => .terminal (c.N a) (c.from a e)
  | .bridge a _ => .bridge (c.N a) (c.E a)
  | .slice a _ e f => .chunk (c.N a) (c.E a) (c.cut e) (c.cut f)
  | .central e f => .central (c.cut e) (c.cut f)

def Code.rank : Part → ℕ
  | .bridge a i => c.R a i
  | .slice a i _ _ => c.R a i
  | _ => 0

/-- First passages and jumps, then slices, then terminals. -/
def cls : Part → ℕ
  | .sweep _ _ _ | .bridge _ _ => 0
  | .slice _ _ _ _ | .central _ _ => 1
  | .rest _ _ => 2

/-- The list L asks for the family Λ. -/
structure Good (v : I01.SurfaceInput) (Λ L : List Part) (c : Code) : Prop where
  base : Base v
  whole : Whole v Λ
  naming : Naming v Λ c.N c.κ c.E c.R
  perm : L.Perm Λ
  sorted : L.Pairwise fun P Q => cls P ≤ cls Q
  ix : ∀ a i, CutAt Λ a i → ∃ P, L[c.ix a i]? = some P ∧ (P = .bridge a i ∨ ∃ e f, P = .slice a i e f)
  band : ∀ k, 0 ≤ c.lo k ∧ c.lo k < c.hi k

variable {c} {v : I01.SurfaceInput} {Λ L : List Part} {a b : S12.Address} {g : ℕ → ℝ} {P Q : Part} {q : MosaicRequests} {m : MosaicMarks}

theorem Good.mem (G : Good v Λ L c) {n : ℕ} (h : L[n]? = some P) : P ∈ Λ := G.perm.mem_iff.1 (List.mem_of_getElem? h)

theorem Good.only (G : Good v Λ L c) {n n' : ℕ} (h : L[n]? = some P) (h' : L[n']? = some P) : n = n' :=
  (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h).1 (G.perm.nodup_iff.2 G.whole.nodup)).1 (h.trans h'.symm)

theorem Good.at (_ : Good v Λ L c) {n : ℕ} (h : L[n]? = some P) : (L.map c.req)[n]? = some (c.req P) := by rw [List.getElem?_map, h]; rfl

theorem Good.back (_ : Good v Λ L c) {n : ℕ} {r : MosaicRequest} (h : (L.map c.req)[n]? = some r) : ∃ P, L[n]? = some P ∧ c.req P = r := by
  rw [List.getElem?_map] at h; exact Option.map_eq_some_iff.1 h

theorem home_vis (hP : P ∈ Λ) (h : P.home = some a) : Vis Λ a := ⟨P,hP,[],by rw [below_self]; exact h⟩

/-- The sign of a cut child. -/
theorem cut_sign (H : Whole v Λ) {i : ℕ} (hP : P ∈ Λ) (h : P = .bridge a i ∨ ∃ e f, P = .slice a i e f) : ∃ d, nodeAt v (kid a i) = some d ∧ d.2.1 = decide (cls P = 1) := by
  have hp := H.proper P hP
  rcases h with rfl | ⟨e,f,rfl⟩
  · obtain ⟨k,τ,d,-,h2,h3⟩ := hp; exact ⟨d,h2,by rw [h3]; rfl⟩
  · obtain ⟨⟨k,τ,d,-,h2,h3⟩,-⟩ := hp; exact ⟨d,h2,by rw [h3]; rfl⟩

/-- The marks m put the mark number k at the place g k. -/
structure Puts (c : Code) (L : List Part) (g : ℕ → ℝ) (m : MosaicMarks) : Prop where
  ranks : m.2 = L.map c.rank
  time : ∀ k, mosaicTime m (.mark (c.lo k) (c.hi k) k) = g k
  inside : ∀ k, (c.lo k : ℝ) < g k ∧ g k < c.hi k

theorem Good.rank (_ : Good v Λ L c) (hm : Puts c L g m) {n : ℕ} (h : L[n]? = some P) : m.2[n]? = some (c.rank P) := by rw [hm.ranks, List.getElem?_map, h]; rfl

theorem Good.pos (G : Good v Λ L c) (hm : Puts c L g m) (k : ℕ) : 0 < g k := lt_of_le_of_lt (by exact_mod_cast (G.band k).1) (hm.inside k).1

theorem Good.jump (G : Good v Λ L c) (hm : Puts c L g m) {i : ℕ} (h : CutAt Λ a i) : ReadsJump v (L.map c.req) m.2 (c.N a) a (c.ix a i) i := by
  obtain ⟨P,h1,h2⟩ := G.ix a i h
  obtain ⟨d,h3,h4⟩ := cut_sign G.whole (G.mem h1) h2
  have hp := G.naming.picks a i d h h3
  rcases h2 with rfl | ⟨e,f,rfl⟩
  · exact ⟨_,false,c.E a,G.at h1,rfl,rfl,by rw [G.rank hm h1, ← show d.2.1 = false from h4]; exact hp⟩
  · exact ⟨_,true,c.E a,G.at h1,rfl,rfl,by rw [G.rank hm h1, ← show d.2.1 = true from h4]; exact hp⟩

/-- **The request number n asks for the moved part.** -/
theorem Good.asks (G : Good v Λ L c) (hm : Puts c L g m) {n : ℕ} (h : L[n]? = some P) : Reads v (L.map c.req) m n (mv g P) := by
  have hP := G.mem h
  have frm : ∀ {a : S12.Address} {e : Stop}, StopIn Λ a e → ReadsFrom v (L.map c.req) m (c.N a) a (c.from a e) (stopMv g e) := fun {a e} he => by
    cases e with
    | start => trivial
    | jump i =>
      refine G.jump hm ?_
      rcases he with ⟨P,hP,h⟩ | ⟨i',h,hc⟩
      · refine G.whole.jumps a i (.inl ⟨P,hP,?_⟩)
        rcases h with ⟨f,rfl⟩ | ⟨f,rfl⟩ | rfl
        · exact ⟨.start,.inr (.inl ⟨f,rfl⟩)⟩
        · exact ⟨_,.inl rfl⟩
        · exact ⟨.start,.inr (.inr rfl)⟩
      · cases h; exact hc
    | mark k τ => exact ⟨rfl,(G.band k).2,(hm.time k).trans (Real.coe_toNNReal _ (G.pos hm k).le).symm⟩
  have til : ∀ {a : S12.Address} {e f : Stop}, Part.sweep a e f ∈ Λ → ReadsTo v (L.map c.req) m (c.N a) a (c.to a f) (stopMv g f) := fun {a e f} he => by
    cases f with
    | start =>
      obtain ⟨s,t,-,-,-,h2,h3,-⟩ := G.whole.proper _ he
      rw [show t = 0 from h2] at h3; exact absurd h3 not_lt_zero
    | jump i => exact G.jump hm (G.whole.jumps a i (.inl ⟨_,he,_,.inl rfl⟩))
    | mark k τ => exact ⟨rfl,(G.band k).2,(hm.time k).trans (Real.coe_toNNReal _ (G.pos hm k).le).symm⟩
  have ct : ∀ e : Cut, ReadsCut m (c.cut e) (cutMv g e) := fun e => by
    cases e with
    | start => trivial
    | stop => trivial
    | mark k φ => exact ⟨rfl,(G.band k).2,hm.time k⟩
  cases P with
  | sweep a e f => exact ⟨_,_,_,G.at h,G.naming.name a (home_vis hP rfl),frm (.inl ⟨_,hP,.inl ⟨f,rfl⟩⟩),til hP⟩
  | rest a e => exact ⟨_,_,G.at h,G.naming.name a (home_vis hP rfl),frm (.inl ⟨_,hP,.inr (.inr rfl)⟩)⟩
  | bridge a i =>
    obtain ⟨d,h3,h4⟩ := cut_sign G.whole hP (.inl rfl)
    refine ⟨_,_,G.at h,G.naming.name a (home_vis hP rfl),?_⟩
    rw [G.rank hm h, ← show d.2.1 = false from h4]
    exact G.naming.picks a i d ⟨_,hP,.inl rfl⟩ h3
  | slice a i e f =>
    obtain ⟨d,h3,h4⟩ := cut_sign G.whole hP (.inr ⟨e,f,rfl⟩)
    refine ⟨_,_,_,_,G.at h,G.naming.name a (home_vis hP rfl),?_,ct e,ct f⟩
    rw [G.rank hm h, ← show d.2.1 = true from h4]
    exact G.naming.picks a i d ⟨_,hP,.inr ⟨e,f,rfl⟩⟩ h3
  | central e f => exact ⟨_,_,G.at h,ct e,ct f⟩

/-! ### Marks -/

theorem time_mark {t : MosaicTime} {lo hi : ℚ} {k : ℕ} (ht : t ∈ (c.req P).times) (h : t = .mark lo hi k) : lo = c.lo k ∧ hi = c.hi k ∧ ∃ x φ, P.Uses k x φ ∧
    ∀ i, markAxis (c.rank P) (c.req P) = i → (∃ a, x = (0,a) ∧ i = (0,c.N a,0,0)) ∨ (∃ a j, x = (1,kid a j) ∧ i = (1,c.N a,c.E a,c.R a j)) ∨ x = (1,[]) ∧ i = (2,[],0,0) := by
  subst h
  have frm : ∀ {a : S12.Address} {e : Stop}, MosaicTime.mark lo hi k = c.from a e → lo = c.lo k ∧ hi = c.hi k ∧ ∃ τ, e = .mark k τ := fun {a e} h => by cases e <;> cases h; exact ⟨rfl,rfl,_,rfl⟩
  have til : ∀ {a : S12.Address} {e : Stop}, MosaicTime.mark lo hi k = c.to a e → lo = c.lo k ∧ hi = c.hi k ∧ ∃ τ, e = .mark k τ := fun {a e} h => by cases e <;> cases h; exact ⟨rfl,rfl,_,rfl⟩
  have ct : ∀ {e : Cut}, MosaicTime.mark lo hi k = c.cut e → lo = c.lo k ∧ hi = c.hi k ∧ ∃ τ, e = .mark k τ := fun {e} h => by cases e <;> cases h; exact ⟨rfl,rfl,_,rfl⟩
  cases P with
  | sweep a e f =>
    simp only [Code.req, MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | ht
    · obtain ⟨h1,h2,τ,h3⟩ := frm ht; exact ⟨h1,h2,_,_,⟨τ,.inl h3,rfl,rfl⟩,fun i hi => .inl ⟨a,rfl,hi.symm⟩⟩
    · obtain ⟨h1,h2,τ,h3⟩ := til ht; exact ⟨h1,h2,_,_,⟨τ,.inr h3,rfl,rfl⟩,fun i hi => .inl ⟨a,rfl,hi.symm⟩⟩
  | rest a e =>
    simp only [Code.req, MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at ht
    obtain ⟨h1,h2,τ,h3⟩ := frm ht; exact ⟨h1,h2,_,_,⟨τ,h3,rfl,rfl⟩,fun i hi => .inl ⟨a,rfl,hi.symm⟩⟩
  | bridge a i => simp [Code.req, MosaicRequest.times] at ht
  | slice a j e f =>
    simp only [Code.req, MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | ht
    · obtain ⟨h1,h2,τ,h3⟩ := ct ht; exact ⟨h1,h2,_,_,⟨.inl h3,rfl⟩,fun i hi => .inr (.inl ⟨a,j,rfl,hi.symm⟩)⟩
    · obtain ⟨h1,h2,τ,h3⟩ := ct ht; exact ⟨h1,h2,_,_,⟨.inr h3,rfl⟩,fun i hi => .inr (.inl ⟨a,j,rfl,hi.symm⟩)⟩
  | central e f =>
    simp only [Code.req, MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | ht
    · obtain ⟨h1,h2,τ,h3⟩ := ct ht; exact ⟨h1,h2,_,_,⟨.inl h3,rfl⟩,fun i hi => .inr (.inr ⟨rfl,hi.symm⟩)⟩
    · obtain ⟨h1,h2,τ,h3⟩ := ct ht; exact ⟨h1,h2,_,_,⟨.inr h3,rfl⟩,fun i hi => .inr (.inr ⟨rfl,hi.symm⟩)⟩

theorem Good.shape (G : Good v Λ L c) (hm : Puts c L g m) : marksHaveShape (L.map c.req) m := by
  refine ⟨by rw [hm.ranks, List.length_map, List.length_map],fun i r h hj => ?_,fun i j r s h h' lo hi lo' hi' k ht ht' => ?_⟩
  · obtain ⟨P,h1,rfl⟩ := G.back h
    rw [G.rank hm h1]
    cases P <;> first | rfl | cases hj
  · obtain ⟨P,h1,rfl⟩ := G.back h
    obtain ⟨Q,h1',rfl⟩ := G.back h'
    obtain ⟨rfl,rfl,x,φ,h2,h3⟩ := time_mark ht rfl
    obtain ⟨rfl,rfl,x',φ',h2',h3'⟩ := time_mark ht' rfl
    refine ⟨rfl,rfl,?_⟩
    rw [G.rank hm h1, G.rank hm h1', Option.getD_some, Option.getD_some]
    obtain ⟨rfl,-⟩ := (G.whole.marks P (G.mem h1) Q (G.mem h1') _ _ _ _ _ _ h2 h2').1 rfl
    rcases h3 _ rfl with ⟨a,e1,e2⟩ | ⟨a,j,e1,e2⟩ | ⟨e1,e2⟩ <;> rcases h3' _ rfl with ⟨a',e1',e2'⟩ | ⟨a',j',e1',e2'⟩ | ⟨e1',e2'⟩ <;> rw [e2, e2'] <;> have e3 := e1.symm.trans e1'
    · rw [(Prod.mk.inj e3).2]
    · simp at e3
    · simp at e3
    · simp at e3
    · obtain ⟨rfl,rfl⟩ := P2148.kid_two (Prod.mk.inj e3).2; rfl
    · exact absurd (Prod.mk.inj e3).2 (kid_nil a j)
    · simp at e3
    · exact absurd (Prod.mk.inj e3).2.symm (kid_nil a' j')

theorem Good.bands (G : Good v Λ L c) (hm : Puts c L g m) : ∀ r ∈ L.map c.req, ∀ t ∈ r.times, t.Interior m := by
  intro r hr t ht
  obtain ⟨P,hP,rfl⟩ := List.mem_map.1 hr
  cases t with
  | mark lo hi k =>
    obtain ⟨rfl,rfl,-⟩ := time_mark ht rfl
    show _ ∧ _ ∧ _ < _ ∧ _ < _
    rw [hm.time k]
    exact ⟨by exact_mod_cast (G.band k).1,(G.band k).2,hm.inside k⟩
  | _ => trivial

/-! ### Names and order -/

/-- The address of a request is a name; so are its beginnings. -/
theorem Good.address (G : Good v Λ L c) {r : MosaicRequest} (hr : r ∈ L.map c.req) : r.address = [] ∨ ∃ P ∈ Λ, ∃ a, P.home = some a ∧ r = c.req P ∧ r.address = c.N a := by
  obtain ⟨P,hP,rfl⟩ := List.mem_map.1 hr
  have hP := G.perm.mem_iff.1 hP
  cases P with
  | central e f => exact .inl rfl
  | _ => exact .inr ⟨_,hP,_,rfl,rfl,rfl⟩

theorem vis_take (hv : Vis Λ a) {n : ℕ} (h : a.take n ≠ []) : Vis Λ (a.take n) := by
  obtain ⟨P,hP,d,h1⟩ := hv
  by_cases ha : a = []
  · subst ha; simp at h
  · refine ⟨P,hP,a.drop n ++ d,h1.trans (congrArg some ?_)⟩
    rw [below_eq ha, below_eq h, ← List.append_assoc, List.take_append_drop]

theorem Good.named (G : Good v Λ L c) {r : MosaicRequest} (hr : r ∈ L.map c.req) (n : ℕ) {b : S12.Address} (h : TreeName v (r.address.take n) b) : r.address.take n = c.N b := by
  have nil : c.N [] = [] := List.length_eq_zero_iff.1 (by rw [G.naming.length]; rfl)
  have empty : ∀ {A : S12.Address}, A = [] → TreeName v A b → A = c.N b := fun {A} hA h => by
    subst hA; rw [show b = [] from h, nil]
  rcases G.address hr with h1 | ⟨P,hP,a,h1,-,h2⟩
  · exact empty (by rw [h1, List.take_nil]) h
  · rw [h2, G.naming.take] at h ⊢
    by_cases h3 : a.take n = []
    · exact empty (by rw [h3, nil]) h
    · rw [P2067.name_unique G.base.tree _ h (G.naming.name _ (vis_take (home_vis hP h1) h3))]

theorem Good.names (G : Good v Λ L c) : ∀ r ∈ L.map c.req, ∀ r' ∈ L.map c.req, ∀ i ≤ r.address.length, ∀ j ≤ r'.address.length, ∀ b,
    TreeName v (r.address.take i) b → TreeName v (r'.address.take j) b → r.address.take i = r'.address.take j :=
  fun _ hr _ hr' i _ j _ _ h h' => (G.named hr i h).trans (G.named hr' j h').symm

theorem Good.before (G : Good v Λ L c) {i j : ℕ} (hi : L[i]? = some P) (hj : L[j]? = some Q) (h : cls Q < cls P) : j < i := by
  obtain ⟨h1,rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨h2,rfl⟩ := List.getElem?_eq_some_iff.1 hj
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with q | rfl
  · exact absurd (List.pairwise_iff_getElem.1 G.sorted i j h1 h2 q) (not_le.2 h)
  · exact lt_irrefl _ h

theorem Good.free (G : Good v Λ L c) : P2112.Free (L.map c.req) := by
  intro i j A t r h1 h2 h3 h4
  obtain ⟨P,p1,p2⟩ := G.back h1
  obtain ⟨Q,q1,rfl⟩ := G.back h2
  refine absurd (G.before p1 q1 ?_) (lt_asymm h4)
  cases P <;> cases p2
  cases Q <;> first | (cases h3; done) | exact Nat.one_lt_two

theorem Good.late (G : Good v Λ L c) : Late (L.map c.req) := by
  intro i j A t r h1 h2 h3 h4
  obtain ⟨P,p1,p2⟩ := G.back h1
  obtain ⟨Q,q1,rfl⟩ := G.back h2
  cases P <;> cases p2
  rename_i a e
  cases Q with
  | sweep b e' f' => exact (G.before p1 q1 Nat.zero_lt_two).le
  | bridge b i' => exact (G.before p1 q1 Nat.zero_lt_two).le
  | slice => cases h4
  | central => cases h4
  | rest b e' =>
    obtain rfl := G.naming.inj G.base (home_vis (G.mem q1) rfl) (home_vis (G.mem p1) rfl) h3
    by_cases hne : Part.rest b e = .rest b e'
    · exact (G.only q1 (hne ▸ p1)).le
    · obtain ⟨s,-,-,k1,-⟩ := G.whole.proper _ (G.mem p1)
      obtain ⟨s',-,-,k1',-⟩ := G.whole.proper _ (G.mem q1)
      obtain ⟨x,x1⟩ := exists_gt (max s s')
      rw [max_lt_iff] at x1
      exact absurd (.inl ⟨rfl,s',k1',x1.2⟩) ((G.whole.apart _ (G.mem p1) _ (G.mem q1) hne).1 b x ⟨rfl,s,k1,x1.1⟩)

end CriticalFK.P2150
