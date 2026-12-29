import CriticalFK.P2170Order
import CriticalFK.P2170Late
import CriticalFK.P2169

/-! P2170: **`P2151.Gap2`**, the order of the pieces. `sep_ev`: two different requests of a tiling ask for parts which do nothing twice (`P1548.Apart`), so their steps are ordered from some size on (`P2170Late.clk_le`);
the other clauses of `P2151.Placed` are read from the list (`P2170Order`). Hypotheses: `S48.TreeExists`, `S48.FanTheorem` (good samples). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2170
open I01 P873 P865 P1995 P598 P1548
open P2151 (blank Placed)
open P1598 (rq pc pc_request)
open P2169 (JumpPart)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {h : ℕ} {u : MosaicMarks}

/-- Different requests of a tiling ask for parts which do nothing twice. -/
theorem pairs_of {r : Full} {J : List ℕ} {π : List Part} (hπ : Fits r π) (H : Tiles r h u J π) {i j : ℕ} (hi : i < (mosaicRequests h).length) (hj : j < (mosaicRequests h).length) (hij : i ≠ j) :
    ∃ P Q, Proper r.1.1 P ∧ Proper r.1.1 Q ∧ Reads r.1.1 (mosaicRequests h) u i P ∧ Reads r.1.1 (mosaicRequests h) u j Q ∧ Apart r.1.1 P Q := by
  obtain ⟨ρ,J',t,hp,hr⟩ := H.others
  have hall : List.Forall₂ (Reads r.1.1 (mosaicRequests h) u) (J ++ J') (π ++ ρ) := List.rel_append H.block hr
  have hlen := hall.length_eq
  obtain ⟨a,ha,ea⟩ := List.getElem_of_mem (hp.mem_iff.2 (List.mem_range.2 hi))
  obtain ⟨b,hb,eb⟩ := List.getElem_of_mem (hp.mem_iff.2 (List.mem_range.2 hj))
  have hab : a ≠ b := by rintro rfl; exact hij (ea.symm.trans eb)
  have pr : ∀ P ∈ π ++ ρ, Proper r.1.1 P := fun P hP => (List.mem_append.1 hP).elim (hπ.proper P) (t.proper P)
  have ra := (List.forall₂_iff_get.1 hall).2 a ha (hlen ▸ ha)
  have rb := (List.forall₂_iff_get.1 hall).2 b hb (hlen ▸ hb)
  simp only [List.get_eq_getElem, ea, eb] at ra rb
  refine ⟨_,_,pr _ (List.getElem_mem _),pr _ (List.getElem_mem _),ra,rb,?_⟩
  rcases lt_or_gt_of_ne hab with l | l
  · exact List.pairwise_iff_getElem.1 t.apart a b _ _ l
  · exact P2169.apart_symm (List.pairwise_iff_getElem.1 t.apart b a _ _ l)

section two
variable (S : P1860.Fit y ω) (hB : ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a))
  {m n : ℕ} {r s : MosaicRequest} (hr : (mosaicRequests h)[m]? = some r) (hs : (mosaicRequests h)[n]? = some s) (ha : r.address = s.address)
include S hB hr hs ha

/-- Two passages of one caller. -/
theorem sweep_sweep {a a' : S12.Address} {e f e' f' : Stop} (hP : Proper (surfaceInput y ω) (.sweep a e f)) (hQ : Proper (surfaceInput y ω) (.sweep a' e' f'))
    (hR : Reads (surfaceInput y ω) (mosaicRequests h) u m (.sweep a e f)) (hR' : Reads (surfaceInput y ω) (mosaicRequests h) u n (.sweep a' e' f')) (hA : Apart (surfaceInput y ω) (.sweep a e f) (.sweep a' e' f')) :
    ∀ᶠ j in atTop, lst y ω u h m r j ≤ fst y ω u h n s j ∨ lst y ω u h n s j ≤ fst y ω u h m r j := by
  obtain ⟨n1,s1,t1,l1,b1,c1,w1⟩ := sweep_facts S hB hr hP hR
  obtain ⟨n2,s2,t2,l2,b2,c2,w2⟩ := sweep_facts S hB hs hQ hR'
  obtain rfl := P2067.name_unique (P2135.tree_fine S) _ n1 (ha ▸ n2)
  rcases le_or_gt t1 s2 with q | q
  · exact (clk_le S c1 b2 q zero_le_one).mono fun _ => .inl
  rcases le_or_gt t2 s1 with q' | q'
  · exact (clk_le S c2 b1 q' zero_le_one).mono fun _ => .inr
  exfalso
  obtain ⟨τ,q1,q2⟩ := exists_between (show max s1 s2 < min t1 t2 from max_lt (lt_min l1 q') (lt_min q l2))
  exact hA.1 _ τ (w1 τ ((le_max_left _ _).trans_lt q1) (q2.trans_le (min_le_left _ _))) (.inl (w2 τ ((le_max_right _ _).trans_lt q1) (q2.trans_le (min_le_right _ _))))

/-- A passage and a jump. -/
theorem sweep_jump {a a' : S12.Address} {e f : Stop} {Q : Part} {i : ℕ} (hj : JumpPart Q a' i) (hP : Proper (surfaceInput y ω) (.sweep a e f)) (hQ : Proper (surfaceInput y ω) Q)
    (hR : Reads (surfaceInput y ω) (mosaicRequests h) u m (.sweep a e f)) (hR' : Reads (surfaceInput y ω) (mosaicRequests h) u n Q) (hA : Apart (surfaceInput y ω) (.sweep a e f) Q) :
    ∀ᶠ j in atTop, lst y ω u h m r j ≤ fst y ω u h n s j ∨ lst y ω u h n s j ≤ fst y ω u h m r j := by
  obtain ⟨n1,s1,t1,l1,b1,c1,w1⟩ := sweep_facts S hB hr hP hR
  obtain ⟨n2,-,k,τ,-,b2,c2,-,w2⟩ := jump_facts S hB hs hj hQ hR'
  obtain rfl := P2067.name_unique (P2135.tree_fine S) _ n1 (ha ▸ n2)
  rcases le_or_gt t1 τ with q | q
  · exact (clk_le S c1 b2 q le_rfl).mono fun _ => .inl
  rcases le_or_gt τ s1 with q' | q'
  · exact (clk_le S c2 b1 q' le_rfl).mono fun _ => .inr
  exact absurd w2 (hA.1 _ τ (w1 τ q' q))

/-- Nothing comes after what is left. -/
theorem rest_sweep {a a' : S12.Address} {e e' f' : Stop} (hP : Proper (surfaceInput y ω) (.rest a e)) (hQ : Proper (surfaceInput y ω) (.sweep a' e' f'))
    (hR : Reads (surfaceInput y ω) (mosaicRequests h) u m (.rest a e)) (hR' : Reads (surfaceInput y ω) (mosaicRequests h) u n (.sweep a' e' f')) (hA : Apart (surfaceInput y ω) (.rest a e) (.sweep a' e' f')) :
    ∀ᶠ j in atTop, lst y ω u h n s j ≤ fst y ω u h m r j := by
  obtain ⟨n1,s1,b1,w1⟩ := rest_facts S hB hr hP hR
  obtain ⟨n2,s2,t2,l2,b2,c2,w2⟩ := sweep_facts S hB hs hQ hR'
  obtain rfl := P2067.name_unique (P2135.tree_fine S) _ n1 (ha ▸ n2)
  rcases le_or_gt t2 s1 with q | q
  · exact clk_le S c2 b1 q zero_le_one
  obtain ⟨τ,q1,q2⟩ := exists_between (max_lt q l2)
  exact absurd (.inl (w2 τ ((le_max_right _ _).trans_lt q1) q2)) (hA.1 _ τ (w1 τ ((le_max_left _ _).trans_lt q1)))

theorem rest_jump {a a' : S12.Address} {e : Stop} {Q : Part} {i : ℕ} (hj : JumpPart Q a' i) (hP : Proper (surfaceInput y ω) (.rest a e)) (hQ : Proper (surfaceInput y ω) Q)
    (hR : Reads (surfaceInput y ω) (mosaicRequests h) u m (.rest a e)) (hR' : Reads (surfaceInput y ω) (mosaicRequests h) u n Q) (hA : Apart (surfaceInput y ω) (.rest a e) Q) :
    ∀ᶠ j in atTop, lst y ω u h n s j ≤ fst y ω u h m r j := by
  obtain ⟨n1,s1,b1,w1⟩ := rest_facts S hB hr hP hR
  obtain ⟨n2,-,k,τ,-,b2,c2,-,w2⟩ := jump_facts S hB hs hj hQ hR'
  obtain rfl := P2067.name_unique (P2135.tree_fine S) _ n1 (ha ▸ n2)
  rcases le_or_gt τ s1 with q | q
  · exact clk_le S c2 b1 q le_rfl
  · exact absurd w2 (hA.1 _ τ (w1 τ q))

/-- One caller, one terminal. -/
theorem rest_rest {a a' : S12.Address} {e e' : Stop} (hP : Proper (surfaceInput y ω) (.rest a e)) (hQ : Proper (surfaceInput y ω) (.rest a' e'))
    (hR : Reads (surfaceInput y ω) (mosaicRequests h) u m (.rest a e)) (hR' : Reads (surfaceInput y ω) (mosaicRequests h) u n (.rest a' e')) (hA : Apart (surfaceInput y ω) (.rest a e) (.rest a' e')) : False := by
  obtain ⟨n1,s1,-,w1⟩ := rest_facts S hB hr hP hR
  obtain ⟨n2,s2,-,w2⟩ := rest_facts S hB hs hQ hR'
  obtain rfl := P2067.name_unique (P2135.tree_fine S) _ n1 (ha ▸ n2)
  have q := lt_add_one (max s1 s2)
  exact hA.1 _ _ (w1 _ ((le_max_left _ _).trans_lt q)) (.inl (w2 _ ((le_max_right _ _).trans_lt q)))

/-- Two jumps of one caller: different steps, or two slices of one ring which do not overlap. -/
theorem jump_jump (V : ∀ᶠ j in atTop, AllValid (y.primary.finite j ω) (y.primary.scale j) u h) {a a' : S12.Address} {P Q : Part} {i i' : ℕ} (hi : JumpPart P a i) (hi' : JumpPart Q a' i')
    (hP : Proper (surfaceInput y ω) P) (hQ : Proper (surfaceInput y ω) Q)
    (hR : Reads (surfaceInput y ω) (mosaicRequests h) u m P) (hR' : Reads (surfaceInput y ω) (mosaicRequests h) u n Q) (hA : Apart (surfaceInput y ω) P Q) :
    ∀ᶠ j in atTop, lst y ω u h m r j = fst y ω u h m r j + 1 ∧ lst y ω u h n s j = fst y ω u h n s j + 1 ∧ (fst y ω u h m r j < fst y ω u h n s j ∨ fst y ω u h n s j < fst y ω u h m r j ∨
      isRing r = true ∧ isRing s = true ∧ fst y ω u h m r j = fst y ω u h n s j ∧
        ((pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u m r).outerStop ≤ (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n s).outerStart ∨
          (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n s).outerStop ≤ (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u m r).outerStart)) := by
  obtain ⟨n1,-,k,τ,d1,b1,-,c1,-⟩ := jump_facts S hB hr hi hP hR
  obtain ⟨n2,-,k',τ',d2,b2,-,c2,-⟩ := jump_facts S hB hs hi' hQ hR'
  obtain rfl := P2067.name_unique (P2135.tree_fine S) _ n1 (ha ▸ n2)
  rcases lt_trichotomy τ τ' with l | rfl | l
  · filter_upwards [c1,c2,clk_lt S b1 b2 l] with j e1 e2 e3 using ⟨e1,e2,.inl e3⟩
  swap
  · filter_upwards [c1,c2,clk_lt S b2 b1 l] with j e1 e2 e3 using ⟨e1,e2,.inr (.inl e3)⟩
  obtain rfl := (P2135.tree_fine S).apart _ _ _ _ _ _ d1 d2
  have fe : ∀ᶠ j in atTop, fst y ω u h m r j = fst y ω u h n s j := by
    filter_upwards [clk_le S b1 b2 le_rfl le_rfl,clk_le S b2 b1 le_rfl le_rfl] with j using le_antisymm
  rcases hi with rfl | ⟨e,f,rfl⟩ <;> rcases hi' with rfl | ⟨e',f',rfl⟩
  · exact absurd rfl (hA.2.2.1 _ _ rfl)
  · obtain ⟨_,_,_,-,q1,q2⟩ := hP
    obtain ⟨⟨_,_,_,-,q1',q2'⟩,-⟩ := hQ
    cases q1.symm.trans q1'
    exact absurd (q2.symm.trans q2') (by simp)
  · obtain ⟨_,_,_,-,q1,q2⟩ := hQ
    obtain ⟨⟨_,_,_,-,q1',q2'⟩,-⟩ := hP
    cases q1.symm.trans q1'
    exact absurd (q2.symm.trans q2') (by simp)
  obtain ⟨A,ε,t,t',g1,-,-,g2,g3⟩ := hR
  obtain ⟨A',ε',v,v',g1',-,-,g2',g3'⟩ := hR'
  cases hr.symm.trans g1
  cases hs.symm.trans g1'
  obtain rfl : A = A' := ha
  have e1 := (P2169.cut_data g2 hP.2.1).1
  have e2 := (P2169.cut_data g3 hP.2.2.1).1
  have e1' := (P2169.cut_data g2' hQ.2.1).1
  have e2' := (P2169.cut_data g3' hQ.2.2.1).1
  have o := hA.2.2.2 (P598.kid a i) e f e' f' (.inl ⟨a,i,rfl,rfl⟩) (.inl ⟨a,i,rfl,rfl⟩)
  filter_upwards [c1,c2,fe,V] with j k1 k2 k3 k4
  refine ⟨k1,k2,.inr (.inr ⟨rfl,rfl,k3,?_⟩)⟩
  obtain ⟨ev,sd,runs,z1,z2,z3,z4,-⟩ := slice_read k4 hr
  obtain ⟨ev',sd',runs',z1',z2',z3',z4',-⟩ := slice_read k4 hs
  have k3 : (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u m (.chunk A ε t t')).first = (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n (.chunk A ε' v v')).first := k3
  rw [k3] at z1
  cases z1.symm.trans z1'
  cases z2.symm.trans z2'
  rw [z3,z4,z3',z4',e1,e2,e1',e2']
  exact o.imp (fun o => Nat.floor_mono (mul_le_mul_of_nonneg_left o (Nat.cast_nonneg _))) fun o => Nat.floor_mono (mul_le_mul_of_nonneg_left o (Nat.cast_nonneg _))

end two

/-- Two arcs of the central ring. -/
theorem central_central (x : PalmSample) (P : ℝ) {m n : ℕ} {t t' v v' : MosaicTime} {e f e' f' : Cut} (hP : CutsOk e f) (hQ : CutsOk e' f') (h1 : ReadsCut u t e) (h2 : ReadsCut u t' f) (h3 : ReadsCut u v e') (h4 : ReadsCut u v' f')
    (hA : f.pos ≤ e'.pos ∨ f'.pos ≤ e.pos) : (pc (blank h) x P u m (.central t t')).outerStop ≤ (pc (blank h) x P u n (.central v v')).outerStart ∨
      (pc (blank h) x P u n (.central v v')).outerStop ≤ (pc (blank h) x P u m (.central t t')).outerStart := by
  change ⌊(palmBlue x : ℝ) * mosaicTime u t'⌋₊ ≤ ⌊(palmBlue x : ℝ) * mosaicTime u v⌋₊ ∨ ⌊(palmBlue x : ℝ) * mosaicTime u v'⌋₊ ≤ ⌊(palmBlue x : ℝ) * mosaicTime u t⌋₊
  rw [(P2169.cut_data h1 hP.1).1,(P2169.cut_data h2 hP.2.1).1,(P2169.cut_data h3 hQ.1).1,(P2169.cut_data h4 hQ.2.1).1]
  exact hA.imp (fun o => Nat.floor_mono (mul_le_mul_of_nonneg_left o (Nat.cast_nonneg _))) fun o => Nat.floor_mono (mul_le_mul_of_nonneg_left o (Nat.cast_nonneg _))

/-- What a request is, by its part: passage, rest, jump or arc of the central ring. -/
theorem kinds {v : SurfaceInput} {n : ℕ} {P : Part} {r : MosaicRequest} (hr : (mosaicRequests h)[n]? = some r) (hR : Reads v (mosaicRequests h) u n P) :
    (∃ a e f A t t', P = .sweep a e f ∧ r = .sweep A t t') ∨ (∃ a e A t, P = .rest a e ∧ r = .terminal A t) ∨ (∃ a i, JumpPart P a i ∧ ((∃ A ε, r = .bridge A ε) ∨ ∃ A ε t t', r = .chunk A ε t t')) ∨
      ∃ e f t t', P = .central e f ∧ r = .central t t' := by
  cases P with
  | sweep a e f => obtain ⟨A,t,t',h1,-⟩ := hR; cases hr.symm.trans h1; exact .inl ⟨a,e,f,A,t,t',rfl,rfl⟩
  | rest a e => obtain ⟨A,t,h1,-⟩ := hR; cases hr.symm.trans h1; exact .inr (.inl ⟨a,e,A,t,rfl,rfl⟩)
  | bridge a i => obtain ⟨A,ε,h1,-⟩ := hR; cases hr.symm.trans h1; exact .inr (.inr (.inl ⟨a,i,.inl rfl,.inl ⟨A,ε,rfl⟩⟩))
  | slice a i e f => obtain ⟨A,ε,t,t',h1,-⟩ := hR; cases hr.symm.trans h1; exact .inr (.inr (.inl ⟨a,i,.inr ⟨e,f,rfl⟩,.inr ⟨A,ε,t,t',rfl⟩⟩))
  | central e f => obtain ⟨t,t',h1,-⟩ := hR; cases hr.symm.trans h1; exact .inr (.inr (.inr ⟨e,f,t,t',rfl,rfl⟩))

/-- `Separate` for requests of the same or of different callers, from the order of the steps. -/
theorem separate_of {x : PalmSample} {p q : MosaicPiece x} {r s : MosaicRequest} (hp : p.request = r) (hq : q.request = s) (hk : (r.isSweep = true ∨ r.isJump = true) ∧ (s.isSweep = true ∨ s.isJump = true))
    (H : r.address = s.address → p.last ≤ q.first ∨ q.last ≤ p.first ∨ (r.isJump = true ∧ s.isJump = true ∧ p.first = q.first ∧ (p.outerStop ≤ q.outerStart ∨ q.outerStop ≤ p.outerStart))) : p.Separate q := by
  unfold MosaicPiece.Separate
  rw [hp,hq]
  obtain ⟨h1,h2⟩ := hk
  cases r <;> first | (simp [MosaicRequest.isSweep, MosaicRequest.isJump] at h1; done) | (cases s <;> first | (simp [MosaicRequest.isSweep, MosaicRequest.isJump] at h2; done) | exact H)

/-- **Two pieces are separate** from some size on, and two jumps at one step are slices of one ring. -/
theorem sep_ev (S : P1860.Fit y ω) (hB : ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)) (V : ∀ᶠ j in atTop, AllValid (y.primary.finite j ω) (y.primary.scale j) u h) {m n : ℕ} {r s : MosaicRequest}
    (hr : (mosaicRequests h)[m]? = some r) (hs : (mosaicRequests h)[n]? = some s) {P Q : Part} (hP : Proper (surfaceInput y ω) P) (hQ : Proper (surfaceInput y ω) Q)
    (hR : Reads (surfaceInput y ω) (mosaicRequests h) u m P) (hR' : Reads (surfaceInput y ω) (mosaicRequests h) u n Q) (hA : Apart (surfaceInput y ω) P Q) :
    ∀ᶠ j in atTop, (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u m r).Separate (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n s) ∧
      (r.isJump = true → s.isJump = true → r.address = s.address → fst y ω u h m r j = fst y ω u h n s j → isRing r = true ∧ isRing s = true) := by
  have hA' := P2169.apart_symm hA
  -- requests of different callers need nothing
  have same : ∀ {A : ℕ → Prop}, (r.address = s.address → ∀ᶠ j in atTop, A j) → ∀ᶠ j in atTop, r.address = s.address → A j := fun {A} H => by
    by_cases ha : r.address = s.address
    · exact (H ha).mono fun _ h _ => h
    · exact .of_forall fun _ h => absurd h ha
  have T : ∀ {n : ℕ} {r : MosaicRequest} {j : ℕ}, (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n r).request = r := pc_request _ _
  rcases kinds hr hR with ⟨a,e,f,A,t,t',rfl,rfl⟩ | ⟨a,e,A,t,rfl,rfl⟩ | ⟨a,i,hi,hk⟩ | ⟨e,f,t,t',rfl,rfl⟩ <;>
    rcases kinds hs hR' with ⟨a',e',f',A',v,v',rfl,rfl⟩ | ⟨a',e',A',v,rfl,rfl⟩ | ⟨a',i',hi',hk'⟩ | ⟨e',f',v,v',rfl,rfl⟩
  -- passage
  · filter_upwards [same fun ha => sweep_sweep S hB hr hs ha hP hQ hR hR' hA] with j k
    exact ⟨separate_of T T ⟨.inl rfl,.inl rfl⟩ fun ha => (k ha).imp_right .inl,fun h => by cases h⟩
  · filter_upwards [same fun ha => rest_sweep S hB hs hr ha.symm hQ hP hR' hR hA'] with j k
    refine ⟨?_,fun h => by cases h⟩
    unfold MosaicPiece.Separate; rw [T,T]; exact k
  · filter_upwards [same fun ha => sweep_jump S hB hr hs ha hi' hP hQ hR hR' hA] with j k
    exact ⟨separate_of T T ⟨.inl rfl,.inr (by rcases hk' with ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> rfl)⟩ fun ha => (k ha).imp_right .inl,fun h => by cases h⟩
  · refine .of_forall fun j => ⟨?_,fun h => by cases h⟩
    unfold MosaicPiece.Separate; rw [T,T]; trivial
  -- rest
  · filter_upwards [same fun ha => rest_sweep S hB hr hs ha hP hQ hR hR' hA] with j k
    refine ⟨?_,fun h => by cases h⟩
    unfold MosaicPiece.Separate; rw [T,T]; exact fun ha => k ha.symm
  · refine .of_forall fun j => ⟨?_,fun h => by cases h⟩
    unfold MosaicPiece.Separate; rw [T,T]; exact fun ha => rest_rest S hB hr hs ha hP hQ hR hR' hA
  · filter_upwards [same fun ha => rest_jump S hB hr hs ha hi' hP hQ hR hR' hA] with j k
    refine ⟨?_,fun h => by cases h⟩
    unfold MosaicPiece.Separate; rw [T,T]
    rcases hk' with ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> exact fun ha => k ha.symm
  · refine .of_forall fun j => ⟨?_,fun h => by cases h⟩
    unfold MosaicPiece.Separate; rw [T,T]; trivial
  -- jump
  · filter_upwards [same fun ha => sweep_jump S hB hs hr ha.symm hi hQ hP hR' hR hA'] with j k
    exact ⟨separate_of T T ⟨.inr (by rcases hk with ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> rfl),.inl rfl⟩ fun ha => (k ha).symm.imp_right .inl,fun _ h => by cases h⟩
  · filter_upwards [same fun ha => rest_jump S hB hs hr ha.symm hi hQ hP hR' hR hA'] with j k
    refine ⟨?_,fun _ h => by cases h⟩
    unfold MosaicPiece.Separate; rw [T,T]
    rcases hk with ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> exact k
  · have j1 : r.isJump = true := by rcases hk with ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> rfl
    have j2 : s.isJump = true := by rcases hk' with ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> rfl
    filter_upwards [same fun ha => jump_jump S hB hr hs ha V hi hi' hP hQ hR hR' hA] with j k
    refine ⟨separate_of T T ⟨.inr j1,.inr j2⟩ fun ha => ?_,fun _ _ ha he => ?_⟩
    · obtain ⟨k1,k2,k3 | k3 | ⟨-,-,k3,k4⟩⟩ := k ha
      · exact .inl (k1.trans_le k3)
      · exact .inr (.inl (k2.trans_le k3))
      · exact .inr (.inr ⟨j1,j2,k3,k4⟩)
    · obtain ⟨-,-,k3 | k3 | ⟨k3,k4,-⟩⟩ := k ha
      · exact absurd he k3.ne
      · exact absurd he k3.ne'
      · exact ⟨k3,k4⟩
  · refine .of_forall fun j => ⟨?_,fun _ h => by cases h⟩
    unfold MosaicPiece.Separate; rw [T,T]
    rcases hk with ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> trivial
  -- central ring
  · refine .of_forall fun j => ⟨?_,fun h => by cases h⟩
    unfold MosaicPiece.Separate; rw [T,T]; trivial
  · refine .of_forall fun j => ⟨?_,fun h => by cases h⟩
    unfold MosaicPiece.Separate; rw [T,T]; trivial
  · refine .of_forall fun j => ⟨?_,fun h => by cases h⟩
    unfold MosaicPiece.Separate; rw [T,T]
    rcases hk' with ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> trivial
  · obtain ⟨_,_,g1,g2,g3⟩ := hR
    obtain ⟨_,_,g1',g2',g3'⟩ := hR'
    cases hr.symm.trans g1
    cases hs.symm.trans g1'
    refine .of_forall fun j => ⟨?_,fun h => by cases h⟩
    unfold MosaicPiece.Separate; rw [T,T]
    exact central_central _ _ hP hQ g2 g3 g2' g3' (hA.2.2.2 [] e f e' f' (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩))

/-- **The order at one good sample.** -/
theorem placed_ev (S : P1860.Fit y ω) (hB : ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)) {r : Full} (hi : surfaceInput y ω = r.1.1) {J : List ℕ} {π : List Part} (hπ : Fits r π) (H : Tiles r h u J π) :
    ∀ᶠ j in atTop, Placed (blank h) (y.primary.scale j) u (y.primary.finite j ω) := by
  obtain ⟨Λ,K⟩ := P2169.known_of hπ H
  rw [← hi] at K
  have V : ∀ᶠ j in atTop, AllValid (y.primary.finite j ω) (y.primary.scale j) u h := (P2169.born_ev S hB K).mono fun j B => B.valid
  have key := P2111.ev_list (q := mosaicRequests h) (A := fun m r j => ∀ n s, (mosaicRequests h)[n]? = some s → m ≠ n →
      (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u m r).Separate (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n s) ∧
      (r.isJump = true → s.isJump = true → r.address = s.address → fst y ω u h m r j = fst y ω u h n s j → isRing r = true ∧ isRing s = true)) fun m r' hr =>
    P2111.ev_list (A := fun n s j => m ≠ n → (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u m r').Separate (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n s) ∧
      (r'.isJump = true → s.isJump = true → r'.address = s.address → fst y ω u h m r' j = fst y ω u h n s j → isRing r' = true ∧ isRing s = true)) fun n s hs => by
    by_cases hmn : m = n
    · exact .of_forall fun _ h => absurd hmn h
    obtain ⟨P,Q,g1,g2,g3,g4,g5⟩ := pairs_of hπ H (List.getElem?_eq_some_iff.1 hr).1 (List.getElem?_eq_some_iff.1 hs).1 hmn
    rw [← hi] at g1 g2 g3 g4 g5
    exact (sep_ev S hB V hr hs g1 g2 g3 g4 g5).mono fun _ h _ => h
  filter_upwards [V,key] with j v k
  refine ⟨fun m r n s hr hs hmn => (k m r hr n s hs hmn).1,fun m r n s hr hs hmn => (k m r hr n s hs hmn).2,nogap_of v H.normal H.shape fun m n a t t' hm hn => ?_,ring_of v H.normal H.shape,central_of H.normal⟩
  by_contra hmn
  exact P2151.terminals_apart (c := blank h) (fun m r n s hr hs hmn => (k m r hr n s hs hmn).1) hm hn hmn rfl

/-- **`P2151.Gap2`: order of the pieces.** -/
theorem Gap2_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2151.Gap2 := by
  intro Ω _ _ y hy q _
  refine ⟨{ω | P1860.Fit y ω ∧ ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)},univ,?_,.of_forall fun _ => mem_univ _,?_⟩
  · filter_upwards [P1860.fit_ae hT hF hy,P2110.busy_ae hT hF (P1621.kind_of_surface hy)] with ω a b using ⟨a.1,b⟩
  rintro ω ⟨S,hB⟩ r - hi
  exact .of_forall fun u h J π _ hπ T => placed_ev S hB hi hπ T

end CriticalFK.P2170
#print axioms CriticalFK.P2170.Gap2_of
