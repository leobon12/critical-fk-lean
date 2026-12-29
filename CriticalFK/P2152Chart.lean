import CriticalFK.P2152Mate
import CriticalFK.P2147Loose

/-! P2152, part 3: one good chart whose block consists of the pieces which meet an open set B. No jump and no arc in B is apart from all parts of the block (`no_more`): near a jump in B a part of the block works, and it goes on or stops at this jump, which is then asked for;
next to an arc in B a part of the block works behind the ring, so the ring is cut in the chart, and its slices which meet B belong to the block. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2152
open I01 P598 P1548 P1995
open K13 (Data Visit)
open P2067 (Alive)
open P2147 (Ctx IsBulk)
open P1855 (cell cell_ne)
open P2148 (tt kid_two prefix_kid point arc_eq ring_cont)

section
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit} {u : MosaicMarks} {c : FiniteChartCode} (C : Ctx y ω D V u c) (w : S10.WallSample)
include C

/-- **Every piece is the set of its part**, jumps included. -/
theorem piece_body {i : ℕ} {P : Part} (hP : Proper (surfaceInput y ω) P) (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P) :
    pieceAt y c.key.requests (ω,u) i = body ((surfaceInput y ω,w),D) P := by
  by_cases hb : ∃ a m, P = .bridge a m
  · obtain ⟨a,m,rfl⟩ := hb
    obtain ⟨k,τ,_,hb,-⟩ := hP
    obtain ⟨r,r1,r2,-,r3⟩ := C.jump_read hb hR (.inl rfl)
    obtain ⟨A,ε,q1,-⟩ := hR
    cases r1.symm.trans q1
    have e := ((P2136.at_sample C.fit).2 _ u i _ r1 a r2).1 rfl (fun _ _ => Classical.choice ⟨pt 0⟩) _ ⟨m,k,τ,r3,rfl⟩
    obtain ⟨t0,t1⟩ := P2148.born_alive hb
    rw [P2148.bridge_body (r := ((surfaceInput y ω,w),D)) C.tree hb,e]
    exact tip_turn (r := ((surfaceInput y ω,w),D)) C.fine t0 t1
  · push Not at hb
    exact P2151.place (r := ((surfaceInput y ω,w),D)) (C.good w) hP hR hb

/-- A request for a negative jump. -/
theorem bridge_read {A a : S12.Address} {j n : ℕ} {P : Part} (hR : ReadsJump (surfaceInput y ω) (mosaicRequests c.key.requests) u.2 A a j n) (hA : TreeName (surfaceInput y ω) A a)
    {d : S12.PrimaryNode} (hd : nodeAt (surfaceInput y ω) (P598.kid a n) = some d) (hn : d.2.1 = false)
    (hP : Proper (surfaceInput y ω) P) (hS : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j P) : P = .bridge a n := by
  obtain ⟨r,f,ε,h1,rfl,h3,h4⟩ := hR
  have hc := P2151.picks_pos C.fit C.busy h4
  obtain ⟨_,⟨_,d',-,g2,g3,-⟩,-⟩ := id h4
  cases Option.some.inj (hd.symm.trans g2)
  obtain rfl : f = false := g3.symm.trans hn
  cases P with
  | bridge a' n' =>
    obtain ⟨A',ε',q1,q2,q3⟩ := hS
    cases h1.symm.trans q1
    cases h3
    obtain rfl := C.name_only hA q2
    obtain rfl := P2067.picks_unique C.tree hc h4 q3
    rfl
  | slice a' n' e f => obtain ⟨A',ε',t,t',q1,-⟩ := hS; cases h1.symm.trans q1; cases h3
  | sweep a' e f => obtain ⟨_,_,_,q1,-⟩ := hS; cases h1.symm.trans q1; cases h3
  | rest a' e => obtain ⟨_,_,q1,-⟩ := hS; cases h1.symm.trans q1; cases h3
  | central e f => obtain ⟨_,_,q1,-⟩ := hS; cases h1.symm.trans q1; cases h3

section block
variable {J : List ℕ} {π : List Part} (hr : ∀ P ∈ π, ∃ j ∈ J, Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j P ∧ Proper (surfaceInput y ω) P)
  (hl : ∀ j ∈ J, ∃ P ∈ π, Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j P ∧ Proper (surfaceInput y ω) P) {B : Set ST1.Sphere}
  (hJ : ∀ i P, Proper (surfaceInput y ω) P → Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P → (body ((surfaceInput y ω,w),D) P ∩ B).Nonempty → i ∈ J)
include hl hJ

/-- The block covers B. -/
theorem block_cover : B ⊆ ⋃ P ∈ π, body ((surfaceInput y ω,w),D) P := by
  intro z hz
  obtain ⟨i,hi,h⟩ := P2071.cover_at C.real z
  obtain ⟨P,p1,p2⟩ := C.part_of (List.getElem?_eq_getElem hi)
  rw [piece_body C w p2 p1] at h
  obtain ⟨P',hP',q1,q2⟩ := hl i (hJ i P p2 p1 ⟨z,h,hz⟩)
  rw [← piece_body C w p2 p1,piece_body C w q2 q1] at h
  exact mem_iUnion₂.2 ⟨P',hP',h⟩

/-- A slice of the chart which meets B at an inner point of an arc Q is no other part. -/
theorem arc_clash {Q : Part} (hA : ∀ P ∈ π, Apart (surfaceInput y ω) P Q) {b : S12.Address} {e f : Cut} (hQ : ArcOf Q b e f) {T : ℝ} (hT : T ∈ Ioo e.pos f.pos)
    (hz : P2067.ringPath (surfaceInput y ω) D V b T ∈ B) (hc : ∃ i P e' f', Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P ∧ Proper (surfaceInput y ω) P ∧ ArcOf P b e' f' ∧ e'.pos ≤ T ∧ T ≤ f'.pos) : False := by
  obtain ⟨i,P,e',f',p1,p2,p3,p4,p5⟩ := hc
  have hi : i ∈ J := by
    refine hJ i P p2 p1 ⟨_,?_,hz⟩
    have : P2067.ringPath (surfaceInput y ω) D V b T ∈ arc ((surfaceInput y ω,w),D) b e'.pos f'.pos := by
      rw [arc_eq (r := ((surfaceInput y ω,w),D)) C.fine.good]; exact mem_image_of_mem _ ⟨p4,p5⟩
    rcases p3 with ⟨a,m,rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact this
  obtain ⟨P',hP',q1,q2⟩ := hl i hi
  have q3 := C.arc_once p2 p1 q1 p3
  rcases (hA P' hP').2.2.2 b e' f' e f q3 hQ with k | k <;> linarith [hT.1,hT.2]

include hr

/-- **Nothing in B is left**: a jump or an arc in B is not apart from the whole block. -/
theorem no_more {W : Window} (hO : IsOpen B) (hW : B ⊆ onSphere W) {Q : Part} (hQ : Proper (surfaceInput y ω) Q) (hb : ¬ IsBulk Q) (hin : body ((surfaceInput y ω,w),D) Q ⊆ B)
    (hA : ∀ P ∈ π, Apart (surfaceInput y ω) P Q) : False := by
  have F : P2148.Fine (tt ((surfaceInput y ω,w),D)) V := C.fine
  have hB := block_cover C w hl hJ
  have hp : ∀ P ∈ π, Proper (surfaceInput y ω) P := fun P h => by obtain ⟨_,_,_,h⟩ := hr P h; exact h
  -- the caller of Q lies behind a child which a part cuts off
  have back : ∀ {P : Part} {a d : S12.Address} {i : ℕ} {k : Fin 2} {σ : ℝ≥0}, P ∈ π → Q.home = some a → WorksAt (surfaceInput y ω) P d σ → BornAt (surfaceInput y ω) d i k σ → P598.kid d i <+: a → False := by
    rintro P a d i k σ hP hh w1 w2 ⟨c',w3⟩
    exact (hA P hP).1 d σ w1 (.inr (.inr ⟨i,k,a,c',w2,hh,(P2148.below_iff (P2147.kid_ne_nil d i)).2 w3.symm⟩))
  cases Q with
  | sweep _ _ _ => exact hb trivial
  | rest _ _ => exact hb trivial
  | bridge a n =>
    obtain ⟨k,τ,d,h1,h2,h3⟩ := id hQ
    have al := P2148.born_alive h1
    have e1 : body ((surfaceInput y ω,w),D) (.bridge a n) = {point (tt ((surfaceInput y ω,w),D)) V a τ} := by
      rw [P2148.bridge_body (r := ((surfaceInput y ω,w),D)) C.tree h1]; exact P2148.turn_point F al.1 al.2
    have hz : point (tt ((surfaceInput y ω,w),D)) V a τ ∈ B := hin (by rw [e1]; exact rfl)
    obtain ⟨P,hP,⟨s,hs,hw⟩ | ⟨d',i,k',σ,w1,w2,w3⟩⟩ := before (r := ((surfaceInput y ω,w),D)) F hp hB hO hW al.1 al.2 hz
    swap
    · exact back hP rfl w1 w2 w3
    have hn : ¬ WorksAt (surfaceInput y ω) P a τ := fun h => (hA P hP).1 a τ h (.inr (.inl ⟨n,k,h1,.inl rfl⟩))
    cases P with
    | bridge _ _ => obtain ⟨σ,s1,s2⟩ := exists_between hs; exact hw σ s1 s2
    | slice _ _ _ _ => obtain ⟨σ,s1,s2⟩ := exists_between hs; exact hw σ s1 s2
    | central _ _ => obtain ⟨σ,s1,s2⟩ := exists_between hs; exact hw σ s1 s2
    | rest a' e =>
      obtain ⟨σ,s1,s2⟩ := exists_between hs
      obtain ⟨rfl,x,x1,x3⟩ := hw σ s1 s2
      exact hn ⟨rfl,x,x1,x3.trans s2⟩
    | sweep a' e f =>
      obtain ⟨σ,s1,s2⟩ := exists_between hs
      obtain ⟨rfl,x,z,x1,x2,x3,x4⟩ := hw σ s1 s2
      have hle : z ≤ τ := not_lt.1 fun h => hn ⟨rfl,x,z,x1,x2,x3.trans s2,h⟩
      obtain rfl : z = τ := by
        refine hle.antisymm (not_lt.1 fun h => ?_)
        obtain ⟨σ',t1,t2⟩ := exists_between (max_lt hs h)
        obtain ⟨-,_,z',-,z2,-,z4⟩ := hw σ' ((le_max_left _ _).trans_lt t1) t2
        obtain rfl := P2148.at_only C.tree x2 z2
        exact absurd z4 (not_lt.2 ((le_max_right _ _).trans t1.le))
      cases f with
      | start => exact al.1.ne' x2
      | mark m ρ => obtain ⟨rfl,-,x5⟩ := x2; exact x5 _ _ h1
      | jump n' =>
        obtain ⟨k',x2⟩ := x2
        obtain rfl := C.tree.apart _ _ _ _ _ _ x2 h1
        obtain ⟨j,-,⟨A,t,t',-,g2,-,g4⟩,-⟩ := hr _ hP
        cases t' <;> simp only [ReadsTo] at g4
        rename_i j₀
        obtain ⟨r₀,_,_,g5,-⟩ := id g4
        obtain ⟨P₀,p1,p2⟩ := C.part_of g5
        obtain rfl := bridge_read C g4 g2 h2 h3 p2 p1
        obtain ⟨P₂,hP₂,q1,q2⟩ := hl j₀ (hJ j₀ _ p2 p1 ⟨_,by rw [e1]; exact rfl,hz⟩)
        obtain rfl := bridge_read C g4 g2 h2 h3 q2 q1
        exact (hA _ hP₂).2.2.1 _ _ rfl rfl
  | slice a n e f =>
    obtain ⟨⟨k,τ,d,h1,h2,h3⟩,ho⟩ := id hQ
    obtain ⟨d',c1,c2⟩ := P2148.kid_positive F.good (P598.kid a n)
    cases Option.some.inj (h2.symm.trans c1)
    have hpos := c2.symm.trans h3
    have he := P2148.cut_mem ho.1
    have hf := P2148.cut_mem ho.2.1
    have hT : (e.pos + f.pos) / 2 ∈ Ioo e.pos f.pos := ⟨by linarith [ho.2.2],by linarith [ho.2.2]⟩
    have hz : P2067.ringPath (surfaceInput y ω) D V (P598.kid a n) ((e.pos + f.pos) / 2) ∈ B := hin (by
      change _ ∈ arc ((surfaceInput y ω,w),D) (P598.kid a n) e.pos f.pos
      rw [arc_eq (r := ((surfaceInput y ω,w),D)) F.good]; exact mem_image_of_mem _ (Ioo_subset_Icc_self hT))
    have hz' := (F.good.core (P598.kid a n)).subset (P2148.loop_core F.good hpos (P2082.ring_mem F.good hpos ((e.pos + f.pos) / 2)))
    obtain ⟨z,z1,z2⟩ := mem_closure_iff.1 hz' B hO hz
    obtain ⟨P,hP,⟨d',i,k',σ,w1,w2,w3⟩ | ⟨c',w1,w2⟩⟩ := work_of (r := ((surfaceInput y ω,w),D)) F hp hB (P2147.kid_ne_nil a n) (P1855.kid_ne a n).2 (hO.inter (F.good.nest.opens (P598.kid a n))) ⟨z,z1,z2⟩ inter_subset_left inter_subset_right
    · rcases prefix_kid (P2147.kid_ne_nil d' i) w3 with e' | e'
      · obtain ⟨rfl,rfl⟩ := kid_two e'
        exact (hA P hP).1 _ σ w1 (.inr (.inl ⟨i,k',w2,.inr ⟨e,f,rfl⟩⟩))
      · exact back hP rfl w1 w2 e'
    · obtain ⟨j,-,p1,-⟩ := hr P hP
      obtain ⟨r,r1,r2,r3⟩ := P2147.reads_home p1 w1
      have hs : P1823.SignAt (surfaceInput y ω).1 (P598.kid a n) := by
        unfold P1823.SignAt; rw [P2036.nodeAt_inr h2]; exact h3
      exact arc_clash C w hl hJ hA (.inl ⟨a,n,rfl,rfl⟩) hT hz
        (C.ring_cover (P2147.kid_ne_nil a n) (P1855.kid_ne a n).2 hs (List.mem_of_getElem? r1) r3 rfl r2 w2 (he.1.trans_lt hT.1) (hT.2.le.trans hf.2))
  | central e f =>
    have ho : CutsOk e f := hQ
    have he := P2148.cut_mem ho.1
    have hf := P2148.cut_mem ho.2.1
    have hT : (e.pos + f.pos) / 2 ∈ Ioo e.pos f.pos := ⟨by linarith [ho.2.2],by linarith [ho.2.2]⟩
    exact arc_clash C w hl hJ hA (.inr ⟨rfl,rfl⟩) hT (hin (by
      change _ ∈ arc ((surfaceInput y ω,w),D) [] e.pos f.pos
      rw [arc_eq (r := ((surfaceInput y ω,w),D)) F.good]; exact mem_image_of_mem _ (Ioo_subset_Icc_self hT))) (C.central_cover (he.1.trans_lt hT.1) (hT.2.le.trans hf.2))

end block
end
end CriticalFK.P2152
