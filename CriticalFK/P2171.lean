import CriticalFK.P2151Plan
import CriticalFK.P2147

/-! P2171: **air** (`P2151.Gap3`): in a tiling every slice outside of the block has a point which the pieces of the block behind its ring leave free. Limits only, no finite map; true for all marks.
A clause of `Tiling` gives a point which the passages and rests with a home behind the ring leave free. They are closed, so a short arc around the point is free too. A passage or a rest which lies behind the ring has its home there (`home_behind`:
it holds two children of its caller); other rings do not touch the ring, arcs of the same ring are apart, and a negative jump shows one point. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2171
open I01 P598 P1548 P1995
open K13 (Data Visit IsExploration jointInput)
open P2147 (IsBulk)
open P2067 (Alive ringPath)

/-- What is used of a sample ω and its exploration D with visits V. -/
structure Site {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (ω : Ω) (D : Data) (V : S12.Address → Visit) : Prop where
  fit : P1860.Fit y ω
  seen : P1867.Seen y.primary ω
  busy : ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)
  fine : P2148.Fine (surfaceInput y ω,D) V

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit}

/-- A passage or a rest holds two children of its caller. -/
theorem two_inside (S : Site y ω D V) {P : Part} (hP : Proper (surfaceInput y ω) P) (hb : IsBulk P) : ∃ a m m', P.home = some a ∧ m ≠ m' ∧
    core .marks (surfaceInput y ω) (P598.kid a m) ⊆ bulk (surfaceInput y ω) P ∧ core .marks (surfaceInput y ω) (P598.kid a m') ⊆ bulk (surfaceInput y ω) P := by
  have key : ∀ {a : S12.Address} {τ : ℝ≥0} {m : ℕ} {k : Fin 2}, WorksAt (surfaceInput y ω) P a τ → BornAt (surfaceInput y ω) a m k τ → core .marks (surfaceInput y ω) (P598.kid a m) ⊆ bulk (surfaceInput y ω) P := by
    intro a τ m k h hk
    obtain ⟨-,-,s,-,-,-,g⟩ := P2147.work_window S.fine.tree hP h
    exact g m k hk
  cases P with
  | sweep a e f =>
    obtain ⟨s,t,p,p1,p2,p3,p4,p5⟩ := id hP
    obtain ⟨m,m',k,k',σ,σ',hne,h1,h2,h3,h4,h5,h6⟩ := P2148.two_kids S.fine p4 ⟨p,p1,p5⟩
    exact ⟨a,m,m',rfl,hne,key (τ := σ) ⟨rfl,s,t,p2,p3,h2,h3⟩ h1,key (τ := σ') ⟨rfl,s,t,p2,p3,h5,h6⟩ h4⟩
  | rest a e =>
    obtain ⟨s,p,p1,p2,p3,-⟩ := id hP
    obtain ⟨ℓ,l1,l2⟩ := P2148.alive_more ⟨p,p1,p3⟩
    obtain ⟨m,m',k,k',σ,σ',hne,h1,h2,h3,h4,h5,h6⟩ := P2148.two_kids S.fine (lt_add_of_pos_right s l1) l2
    exact ⟨a,m,m',rfl,hne,key (τ := σ) ⟨rfl,s,p2,h2⟩ h1,key (τ := σ') ⟨rfl,s,p2,h5⟩ h4⟩
  | bridge a i => exact hb.elim
  | slice a i e f => exact hb.elim
  | central e f => exact hb.elim

/-- **A passage or a rest which lies in the cell of d has its home below d.** -/
theorem home_behind (S : Site y ω D V) {P : Part} (hP : Proper (surfaceInput y ω) P) (hb : IsBulk P) {d : S12.Address} (hd : d ≠ []) (h : bulk (surfaceInput y ω) P ⊆ core .marks (surfaceInput y ω) d) :
    ∃ a, P.home = some a ∧ d <+: a := by
  obtain ⟨a,m,m',h1,hne,h2,h3⟩ := two_inside S hP hb
  have key : ∀ n, core .marks (surfaceInput y ω) (P598.kid a n) ⊆ bulk (surfaceInput y ω) P → d = P598.kid a n ∨ d <+: a := fun n hn => by
    refine P2148.prefix_kid hd ((P2148.inside_all S.fine.good hd fun z hz => ?_).resolve_right fun k => P2147.kid_ne_nil a n k.2)
    refine h (hn ?_)
    rw [P2147.core_eq, S.fine.good.core (P598.kid a n)]
    exact subset_closure hz
  refine ⟨a,h1,?_⟩
  rcases key m h2 with k | k
  · rcases key m' h3 with k' | k'
    · exact absurd (P2148.kid_two (k.symm.trans k')).2 hne
    · exact k'
  · exact k

/-- The closed disk behind the ring of a slice, in the input. -/
theorem behind_eq (S : Site y ω D V) {h i : ℕ} {u : MosaicMarks} {P : Part} (hP : Proper (surfaceInput y ω) P) (hR : Reads (surfaceInput y ω) (mosaicRequests h) u i P) {b : S12.Address} {e f : Cut}
    (hA : ArcOf P b e f) : ∃ d ≠ [], behind y h (ω,u) i = core .marks (surfaceInput y ω) d ∧ ∀ a, d <+: a → Behind b a := by
  rcases hA with ⟨a,m,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨⟨k,τ,_,hb,-⟩,-⟩ := hP
    obtain ⟨A,ε,t,t',h1,h2,h3,-⟩ := hR
    have e : behind y h (ω,u) i = jumpAt y h (ω,u) i := by unfold behind; rw [h1]
    refine ⟨P598.kid a m,P2147.kid_ne_nil a m,?_,fun c hc => ?_⟩
    · rw [e,((P2136.at_sample S.fit).2 h u i _ h1 a h2).2 m k τ (P2151.jump_is S.fit S.busy ⟨_,_,_,h1,rfl,rfl,h3⟩ hb),P2078.rest_zero S.fit]
    · unfold Behind; rw [ite_eq_right (P2147.kid_ne_nil a m)]
      obtain ⟨c',rfl⟩ := hc; exact ⟨c',rfl⟩
  · obtain ⟨t,t',h1,-⟩ := hR
    have e : behind y h (ω,u) i = callerAt y ω [0] := by unfold behind; rw [h1]
    refine ⟨[0],by simp,?_,fun c hc => ?_⟩
    · rw [e,(P2136.at_sample S.fit).1 [0] [0] rfl,P2078.rest_zero S.fit]
    · unfold Behind; rw [ite_eq_left rfl]
      obtain ⟨c',rfl⟩ := hc; exact ⟨c',rfl⟩

/-- A negative jump shows at most one point. -/
theorem bridge_point (S : Site y ω D V) {h i : ℕ} {u : MosaicMarks} {a : S12.Address} {m : ℕ} (hP : Proper (surfaceInput y ω) (.bridge a m)) (hR : Reads (surfaceInput y ω) (mosaicRequests h) u i (.bridge a m)) :
    (pieceAt y h (ω,u) i).Finite := by
  obtain ⟨k,τ,_,hb,-⟩ := hP
  obtain ⟨A,ε,q1,q2,q3⟩ := hR
  have hJ := P2151.jump_is S.fit S.busy ⟨_,_,_,q1,rfl,rfl,q3⟩ hb
  have hf := P2136.follows_of S.fit A a q2
  rw [((P2136.at_sample S.fit).2 h u i _ q1 a q2).1 rfl (fun _ _ => Classical.choice ⟨pt 0⟩) _ ⟨m,k,τ,hJ,rfl⟩]
  have F := P2066.facts_of S.fit
  have hv := F.tree.node a
  obtain ⟨-,I,hI,-,h2⟩ := P2136.jump_step S.fit hf hJ
  have h0 := (F.jump_of hb).1
  obtain ⟨w,hw⟩ := (P2078.point_limit S.fit (A := fun j => (readMosaicPiece (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u i (.bridge A ε)).cell)
    ⟨_,I,τ,hv,rfl,(P1160.node_good S.fit.sam.fine.good hv).last τ h0,h0,hI,by
      filter_upwards [hf, h2 _ _ _ q1 rfl] with j r1 ⟨e,r2,r3⟩
      obtain ⟨z,hz⟩ := P2136.state_at r2
      refine ⟨z,hz,?_⟩
      simp only [MosaicPiece.cell, readMosaicPiece, MosaicRequest.address, r3, P873.state_same r1, hz, Option.map_some, Option.getD_some]⟩).2
  rw [hw]; exact finite_singleton w

/-- The ring of an arc is the rim of a positive caller, and it is no second name of the central ring. -/
theorem arc_pos (S : Site y ω D V) {P : Part} (hP : Proper (surfaceInput y ω) P) {b : S12.Address} {e f : Cut} (hA : ArcOf P b e f) :
    (V b).positive = true ∧ b ≠ [0] ∧ 0 ≤ e.pos ∧ e.pos < f.pos ∧ f.pos ≤ 1 := by
  have ok : CutsOk e f := by
    rcases hA with ⟨a,m,rfl,-⟩ | ⟨rfl,-⟩
    · exact hP.2
    · exact hP
  have cuts : 0 ≤ e.pos ∧ e.pos < f.pos ∧ f.pos ≤ 1 := by
    refine ⟨?_,ok.2.2,?_⟩
    · have := ok.1; cases e with
      | start => exact le_rfl
      | stop => exact zero_le_one
      | mark k φ => exact this.1.le
    · have := ok.2.1; cases f with
      | start => exact zero_le_one
      | stop => exact le_rfl
      | mark k φ => exact this.2.le
  rcases hA with ⟨a,m,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨⟨_,_,c,-,h2,h3⟩,-⟩ := hP
    obtain ⟨p,p1,p2⟩ := Option.map_eq_some_iff.1 (S.fine.good.signs (P598.kid a m))
    cases Option.some.inj (h2.symm.trans p1)
    exact ⟨(congrArg Prod.fst p2).symm.trans h3,(P1855.kid_ne a m).2,cuts⟩
  · exact ⟨S.fine.good.tour.tour.blue.positive,by simp,cuts⟩

/-- **Air at one good sample**, for all marks. -/
theorem airy (S : Site y ω D V) (w : S10.WallSample) {h : ℕ} {u : MosaicMarks} {J : List ℕ} {π : List Part} (hF : Fits ((surfaceInput y ω,w),D) π) (hT : Tiles ((surfaceInput y ω,w),D) h u J π) :
    Airy y h J (ω,u) := by
  intro i q hi hc hiJ
  obtain ⟨ρ,J',T,hperm,hρ⟩ := hT.others
  have hi' : i ∈ J' := by
    have : i ∈ J ++ J' := hperm.mem_iff.2 (List.mem_range.2 (List.getElem?_eq_some_iff.1 hi).1)
    exact (List.mem_append.1 this).resolve_left hiJ
  obtain ⟨P,hP,hR⟩ := (P2147.reads_mem hρ).2 i hi'
  replace hR : Reads (surfaceInput y ω) (mosaicRequests h) u i P := hR
  have pP : Proper (surfaceInput y ω) P := T.proper P hP
  -- the part is an arc
  obtain ⟨b,e,f,hA⟩ : ∃ b e f, ArcOf P b e f := by
    cases P with
    | slice a m e f => exact ⟨_,e,f,.inl ⟨a,m,rfl,rfl⟩⟩
    | central e f => exact ⟨_,e,f,.inr ⟨rfl,rfl⟩⟩
    | sweep a e f => obtain ⟨_,_,_,h1,-⟩ := hR; cases hi.symm.trans h1; cases hc
    | rest a e => obtain ⟨_,_,h1,-⟩ := hR; cases hi.symm.trans h1; cases hc
    | bridge a m => obtain ⟨_,_,h1,-⟩ := hR; cases hi.symm.trans h1; cases hc
  obtain ⟨b1,b2,c1,c2,c3⟩ := arc_pos S pP hA
  have G : P2082.Good (P2148.tt ((surfaceInput y ω,w),D)) V := S.fine.good
  have earc := fun b φ ψ => P2148.arc_eq G b φ ψ
  have good : P2151.Good y ω (((surfaceInput y ω,w),D) : Full) := ⟨rfl,S.fit,S.seen,S.busy,V,S.fine.good.tour⟩
  have body_arc : ∀ {Q : Part} {b e f}, ArcOf Q b e f → body ((surfaceInput y ω,w),D) Q = arc ((surfaceInput y ω,w),D) b e.pos f.pos ∧ ∀ a m, Q ≠ .bridge a m := by
    rintro Q b e f (⟨a,m,rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> exact ⟨rfl,fun _ _ h => by cases h⟩
  have eP : pieceAt y h (ω,u) i = ringPath (surfaceInput y ω) D V b '' Icc e.pos f.pos := by
    rw [P2151.place good pP hR (body_arc hA).2,(body_arc hA).1,earc]
  obtain ⟨d,d1,d2,d3⟩ := behind_eq S pP hR hA
  have reads : ∀ k ∈ J, ∃ Q ∈ π, Reads (surfaceInput y ω) (mosaicRequests h) u k Q ∧ Proper (surfaceInput y ω) Q := fun k hk => by
    obtain ⟨Q,hQ,h1⟩ := (P2147.reads_mem hT.block).2 k hk
    exact ⟨Q,hQ,h1,hF.proper Q hQ⟩
  set g := ringPath (surfaceInput y ω) D V b with hg
  have cg : Continuous g := P2148.ring_cont G b1
  have og : P2110.Once g := P2082.ring_once G b1
  -- the closed set of the passages and rests behind the ring
  let B : Set ℕ := {k | k ∈ J ∧ (∃ Q ∈ π, Reads (surfaceInput y ω) (mosaicRequests h) u k Q ∧ Proper (surfaceInput y ω) Q ∧ IsBulk Q ∧ ∃ d, Q.home = some d ∧ Behind b d)}
  have fB : B.Finite := (List.finite_toSet J).subset fun k hk => hk.1
  have place_bulk : ∀ {k : ℕ} {Q : Part}, Reads (surfaceInput y ω) (mosaicRequests h) u k Q → Proper (surfaceInput y ω) Q → IsBulk Q → pieceAt y h (ω,u) k = bulk (surfaceInput y ω) Q := fun {k Q} h1 h2 h3 => by
    rw [P2151.place good h2 h1 (by rintro a m rfl; exact h3)]
    cases Q <;> first | rfl | exact h3.elim
  have cF : IsClosed (⋃ k ∈ B, pieceAt y h (ω,u) k) := fB.isClosed_biUnion fun k _ => by
    rw [P2071.pieceAt_raw]
    exact (gaugeMap .marks (y.sphere ω).1).isClosedMap _ (P2071.rawAt_closed h k)
  -- the points of the negative jumps
  let C : Set ℕ := {k | k ∈ J ∧ ∃ a m, Reads (surfaceInput y ω) (mosaicRequests h) u k (.bridge a m) ∧ Proper (surfaceInput y ω) (.bridge a m)}
  have fC : (⋃ k ∈ C, pieceAt y h (ω,u) k).Finite := ((List.finite_toSet J).subset fun k hk => hk.1).biUnion fun k ⟨_,a,m,h1,h2⟩ => bridge_point S h2 h1
  obtain ⟨z,z1,z2⟩ := T.loose P hP b e f hA
  rw [earc] at z1
  obtain ⟨c₀,hc₀,rfl⟩ := z1
  have hU : IsOpen (g ⁻¹' (⋃ k ∈ B, pieceAt y h (ω,u) k)ᶜ) := cF.isOpen_compl.preimage cg
  have h0 : c₀ ∈ g ⁻¹' (⋃ k ∈ B, pieceAt y h (ω,u) k)ᶜ := by
    intro hz
    obtain ⟨k,⟨-,Q,hQ,h1,h2,h3,h4⟩,hz⟩ := mem_iUnion₂.1 hz
    rw [place_bulk h1 h2 h3] at hz
    exact z2 Q hQ h4 hz
  rw [← closure_Ioo c2.ne] at hc₀
  have hinf : (g ⁻¹' (⋃ k ∈ B, pieceAt y h (ω,u) k)ᶜ ∩ Ioo e.pos f.pos).Infinite :=
    let ⟨x,hx⟩ := mem_closure_iff.1 hc₀ _ hU h0
    infinite_of_mem_nhds x ((hU.inter isOpen_Ioo).mem_nhds hx)
  have in1 : ∀ {c}, c ∈ Ioo e.pos f.pos → c ∈ Ioo (0 : ℝ) 1 := fun hc => ⟨c1.trans_lt hc.1,hc.2.trans_le c3⟩
  have ig : InjOn g (g ⁻¹' (⋃ k ∈ B, pieceAt y h (ω,u) k)ᶜ ∩ Ioo e.pos f.pos) := fun x hx x' hx' he => og x (in1 hx.2) x' (Ioo_subset_Icc_self (in1 hx'.2)) he
  obtain ⟨_,⟨c,⟨hcU,hcI⟩,rfl⟩,hcC⟩ := ((hinf.image ig).sdiff fC).nonempty
  refine ⟨g c,by rw [eP]; exact mem_image_of_mem _ (Ioo_subset_Icc_self hcI),fun k hk hsub hz => ?_⟩
  obtain ⟨Q,hQ,r1,r2⟩ := reads k hk
  by_cases hb : IsBulk Q
  · rw [d2,place_bulk r1 r2 hb] at hsub
    obtain ⟨a,h1,h2⟩ := home_behind S r2 hb d1 hsub
    exact hcU (mem_iUnion₂.2 ⟨k,⟨hk,Q,hQ,r1,r2,hb,a,h1,d3 a h2⟩,hz⟩)
  by_cases hj : ∃ a m, Q = .bridge a m
  · obtain ⟨a,m,rfl⟩ := hj
    exact hcC (mem_iUnion₂.2 ⟨k,⟨hk,a,m,r1,r2⟩,hz⟩)
  obtain ⟨b',e',f',hA'⟩ : ∃ b e f, ArcOf Q b e f := by
    cases Q with
    | slice a m e f => exact ⟨_,e,f,.inl ⟨a,m,rfl,rfl⟩⟩
    | central e f => exact ⟨_,e,f,.inr ⟨rfl,rfl⟩⟩
    | sweep a e f => exact absurd trivial hb
    | rest a e => exact absurd trivial hb
    | bridge a m => exact absurd ⟨a,m,rfl⟩ hj
  obtain ⟨b1',b2',c1',c2',c3'⟩ := arc_pos S r2 hA'
  rw [P2151.place good r2 r1 (body_arc hA').2,(body_arc hA').1,earc] at hz
  obtain ⟨c',hc',he⟩ := hz
  have m1 : g c ∈ P2082.loop (surfaceInput y ω,D) (V b) := P2082.ring_mem G b1 c
  have m2 : g c ∈ P2082.loop (surfaceInput y ω,D) (V b') := by rw [← he]; exact P2082.ring_mem G b1' c'
  have hn : b = [] ↔ b' = [] := by
    constructor
    · rintro rfl
      by_contra hn
      rw [P2082.root_loop S.fine.good (.inl rfl)] at m1
      exact disjoint_left.1 (P2082.far_loop S.fine.good b1' hn b2') m1 m2
    · rintro rfl
      by_contra hn
      rw [P2082.root_loop S.fine.good (.inl rfl)] at m2
      exact disjoint_left.1 (P2082.far_loop S.fine.good b1 hn b2) m2 m1
  obtain rfl := P2148.touch_one S.fine.good b1 b1' m1 m2 hn
  have hcc : c = c' := og c (in1 hcI) c' ⟨c1'.trans hc'.1,hc'.2.trans c3'⟩ he.symm
  subst hcc
  rcases ((List.pairwise_append.1 T.apart).2.2 Q hQ P hP).2.2.2 b e' f' e f hA' hA with k | k
  · exact absurd (hcI.1.trans_le hc'.2) (not_lt.2 k)
  · exact absurd (hcI.2.trans_le k) (not_lt.2 hc'.1)

/-- **The task.** The named statements are those of `P2147.Gap13_of`. -/
theorem Gap3_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2151.Gap3 := by
  intro Ω _ _ y hy q hq
  have H : P1860.CutInputs := ⟨h53,h53',h57,mixed,dense,clock⟩
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  obtain ⟨A,B,a1,b1,g⟩ := P2151.good_pairs H h1 h3 hy hq hF
  have b2 := P2148.fine_joint H hT hC h9 h6 hs h1 h3 hy hq
  refine ⟨A,{r | r ∈ B ∧ ∃ V, P2148.Fine (P2148.tt r) V},a1,b1.and b2,?_⟩
  rintro ω w1 r ⟨s1,V,s2⟩ hi
  obtain ⟨-,f1,f2,f3,-⟩ := g ω w1 r s1 hi
  obtain ⟨⟨v,w⟩,D⟩ := r
  obtain rfl : surfaceInput y ω = v := hi
  exact .of_forall fun u h J π _ hF hT => airy ⟨f1,f2,f3,s2⟩ w hF hT

end CriticalFK.P2171
#print axioms CriticalFK.P2171.Gap3_of
