import CriticalFK.P2147Read

/-! P2147, part 2: passages and remaining cells of a chart do not meet inside (`solid`, from `P2071.solid_apart`), every closed cell of the tree has inner points (`hole`); so two requests do nothing twice (`works_apart`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2147
open I01 P598 P1548 P1995
open K13 (Data Visit)
open P2067 (CutAt RingCut JumpIs Alive TreeFine)
open P1996 (span)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit} {u : MosaicMarks} {c : FiniteChartCode} (C : Ctx y ω D V u c)

/-- A passage or a remaining cell. -/
def IsBulk : Part → Prop
  | .sweep _ _ _ | .rest _ _ => True
  | _ => False

theorem bulk_empty {v : SurfaceInput} {P : Part} (h : ¬ IsBulk P) : bulk v P = ∅ := by cases P <;> first | exact absurd trivial h | rfl

theorem kid_eq (a : S12.Address) (k : ℕ) : P598.kid a k = P873.child a k := P1860.kid_child a k
theorem kid_ne_nil (a : S12.Address) (i : ℕ) : P598.kid a i ≠ [] := by rw [kid_eq]; exact (P1696.child_ne a i).1

section
include C

theorem Ctx.good (w : S10.WallSample) : P2151.Good y ω (((surfaceInput y ω,w),D) : Full) := ⟨rfl,C.fit,C.seen,C.busy,V,C.fine.good.tour⟩

/-- The two texts of a piece: the part and its place. -/
theorem Ctx.bulk_piece {i : ℕ} {P : Part} (hP : Proper (surfaceInput y ω) P) (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P) (hb : IsBulk P) :
    pieceAt y c.key.requests (ω,u) i = bulk (surfaceInput y ω) P := by
  have h := P2151.place (r := ((surfaceInput y ω,default),D)) (C.good _) hP hR (by rintro a n rfl; exact hb)
  rw [h]
  cases P <;> first | rfl | exact hb.elim

/-- **A passage or a remaining cell stays away from the inner points of the others.** -/
theorem Ctx.solid {i i' : ℕ} {q : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some q) (hs : P1824.Solid q) (hne : i ≠ i') {O : Set ST1.Sphere} (hO : IsOpen O)
    (h : O ⊆ pieceAt y c.key.requests (ω,u) i') : Disjoint O (pieceAt y c.key.requests (ω,u) i) := by
  let G := gaugeMap .marks (y.sphere ω).1
  have T := C.typ
  have key := P2071.solid_apart T.sample T.quiet C.real T.side (T.limits _ (Eventually.mono C.real fun _ h => h.1)) hi hs (I := {i'}) (by simpa using hne) (hO.preimage G.continuous) (by
    intro z hz
    have := h hz
    rw [P2071.pieceAt_raw] at this
    obtain ⟨z',h1,h2⟩ := this
    rw [← G.injective h2]
    exact mem_iUnion₂.2 ⟨i',rfl,h1⟩)
  rw [P2071.pieceAt_raw]
  refine disjoint_left.2 ?_
  rintro _ hz ⟨z,hz',rfl⟩
  exact disjoint_left.1 key hz hz'

omit C in
theorem core_eq (v : SurfaceInput) (b : S12.Address) : core .marks v b = K13.core v b := rfl

/-- Cells below a cell lie in it. -/
theorem Ctx.sub {b d : S12.Address} (hd : d ≠ []) (h : d <+: b) : core .marks (surfaceInput y ω) b ⊆ core .marks (surfaceInput y ω) d := by
  rw [core_eq, core_eq]
  exact P2148.core_below (r := (surfaceInput y ω,D)) C.fine.good hd h

/-- **Every cell of the tree has inner points.** -/
theorem Ctx.hole (d : S12.Address) (hd : d ≠ []) : ∃ O : Set ST1.Sphere, IsOpen O ∧ O.Nonempty ∧ O ⊆ core .marks (surfaceInput y ω) d := by
  obtain ⟨n,w,h1,h2⟩ := C.typ.sample.kid d
  have hs : P1823.SignAt (y.primary.limit ω).tree (P873.child d n) := by
    have h1' : (y.primary.limit ω).tree (P873.child d n) = .inr w := h1
    unfold P1823.SignAt; rw [h1']; exact h2
  have T : P2067.Toured (surfaceInput y ω) D V := C.fine.good.tour
  have hr := (P2104.ring_of T (.inr hs)).inner
  have hsub : core .marks (surfaceInput y ω) (P873.child d n) ⊆ core .marks (surfaceInput y ω) d := C.sub hd (by unfold P873.child; rw [ite_eq_right hd]; exact List.prefix_append _ _)
  exact ⟨interior (core .marks (surfaceInput y ω) (P873.child d n)),isOpen_interior,hr,interior_subset.trans hsub⟩

/-- Finite callers of a request. -/
theorem Ctx.follows {A a : S12.Address} (h : TreeName (surfaceInput y ω) A a) : P873.Follows y.primary ω A a := P2136.follows_of C.fit A a h

/-- **One name for each caller.** -/
theorem Ctx.one_name {i j : ℕ} {q q' : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some q) (hj : (mosaicRequests c.key.requests)[j]? = some q') {a : S12.Address}
    (h : TreeName (surfaceInput y ω) q.address a) (h' : TreeName (surfaceInput y ω) q'.address a) : q.address = q'.address := by
  obtain ⟨n,h1,h2,h3,h4⟩ := (C.real.and ((C.follows h).and ((C.follows h').and (P2110.follows_some C.fit (C.follows h))))).exists
  obtain ⟨d,hd⟩ := Option.isSome_iff_exists.1 h4
  have hd' := (h3.trans h2.symm).trans hd
  have := h1.1.2.2.2.2.2.2.2.2.2 q (List.mem_of_getElem? hi) q' (List.mem_of_getElem? hj) _ le_rfl _ le_rfl d d
  simp only [List.take_length] at this
  exact this hd hd' trivial

theorem Ctx.name_only {A a b : S12.Address} (h : TreeName (surfaceInput y ω) A a) (h' : TreeName (surfaceInput y ω) A b) : a = b := P2067.name_unique C.tree A h h'

/-- **Every named caller ends in a remaining cell of the chart.** -/
theorem Ctx.last {n b : S12.Address} (hn : P865.Occurs (mosaicRequests c.key.requests) n) (hb : TreeName (surfaceInput y ω) n b) :
    ∃ k t s, (mosaicRequests c.key.requests)[k]? = some (.terminal n t) ∧ Alive (surfaceInput y ω) b s ∧ rest .marks (surfaceInput y ω) b s ⊆ pieceAt y c.key.requests (ω,u) k := by
  obtain ⟨S,J,⟨k,t,hk,-⟩,-⟩ := C.norm.chains n hn
  obtain ⟨P,h1,h2⟩ := C.part_of hk
  cases P with
  | rest a e =>
    obtain ⟨A,t',h3,h4,-⟩ := id h1
    cases hk.symm.trans h3
    obtain rfl := C.name_only hb h4
    obtain ⟨s,p,p1,p2,p3,-⟩ := id h2
    refine ⟨k,t,s,hk,⟨p,p1,p3⟩,?_⟩
    rw [C.bulk_piece h2 h1 trivial]
    exact fun z hz => ⟨s,p2,hz⟩
  | sweep a e f => obtain ⟨_,_,_,h,-⟩ := h1; cases hk.symm.trans h
  | bridge a i => obtain ⟨_,_,h,-⟩ := h1; cases hk.symm.trans h
  | slice a i e f => obtain ⟨_,_,_,_,h,-⟩ := h1; cases hk.symm.trans h
  | central e f => obtain ⟨_,_,h,-⟩ := h1; cases hk.symm.trans h

end

/-! ### Work -/

/-- What a part works on just before τ. -/
theorem work_window {v : SurfaceInput} (F : TreeFine v) {P : Part} (hP : Proper v P) {a : S12.Address} {τ : ℝ≥0} (h : WorksAt v P a τ) :
    IsBulk P ∧ P.home = some a ∧ ∃ s < τ, Alive v a s ∧ (∀ t ≤ τ, span v a s t ⊆ bulk v P) ∧ ∀ i k, BornAt v a i k τ → core .marks v (P598.kid a i) ⊆ bulk v P := by
  cases P with
  | sweep b e f =>
    obtain ⟨rfl,s,t,h1,h2,h3,h4⟩ := h
    obtain ⟨s',t',p,p1,p2,p3,p4,p5⟩ := hP
    obtain rfl := P2148.at_only F p2 h1
    obtain rfl := P2148.at_only F p3 h2
    have e : ∀ z ∈ span v a s' t', z ∈ bulk v (.sweep a e f) := fun z hz => ⟨s',t',h1,h2,hz⟩
    exact ⟨trivial,rfl,s',h3,P2148.alive_mono ⟨p,p1,p5⟩ p4.le,fun t ht => (P2148.span_mono le_rfl (ht.trans h4.le)).trans e,fun i k hk => (P1996.kid_span hk h3 h4).trans e⟩
  | rest b e =>
    obtain ⟨rfl,s,h1,h3⟩ := h
    obtain ⟨s',p,p1,p2,p3,-⟩ := hP
    obtain rfl := P2148.at_only F p2 h1
    have e : ∀ z ∈ rest .marks v a s', z ∈ bulk v (.rest a e) := fun z hz => ⟨s',h1,hz⟩
    exact ⟨trivial,rfl,s',h3,⟨p,p1,p3⟩,fun t ht => P2148.rest_span.trans e,fun i k hk z hz => e z (subset_closure (mem_iUnion₂.2 ⟨i,⟨k,τ,hk,h3⟩,hz⟩))⟩
  | _ => exact h.elim

theorem bulk_solid {v : SurfaceInput} {q : MosaicRequests} {i : ℕ} {P : Part} (hR : Reads v q u i P) (hb : IsBulk P) : ∃ r, q[i]? = some r ∧ P1824.Solid r := by
  cases P with
  | sweep a e f => obtain ⟨_,_,_,h,-⟩ := hR; exact ⟨_,h,trivial⟩
  | rest a e => obtain ⟨_,_,h,-⟩ := hR; exact ⟨_,h,trivial⟩
  | _ => exact hb.elim

/-- The caller of a part is the caller of its request. -/
theorem reads_home {v : SurfaceInput} {q : MosaicRequests} {i : ℕ} {P : Part} (hR : Reads v q u i P) {a : S12.Address} (h : P.home = some a) :
    ∃ r, q[i]? = some r ∧ TreeName v r.address a ∧ ¬ P873.IsCentral r := by
  cases P with
  | sweep b e f => obtain ⟨A,_,_,h1,h2,-⟩ := hR; cases h; exact ⟨_,h1,h2,by rintro ⟨_,_,h⟩; cases h⟩
  | rest b e => obtain ⟨A,_,h1,h2,-⟩ := hR; cases h; exact ⟨_,h1,h2,by rintro ⟨_,_,h⟩; cases h⟩
  | bridge b n => obtain ⟨A,_,h1,h2,-⟩ := hR; cases h; exact ⟨_,h1,h2,by rintro ⟨_,_,h⟩; cases h⟩
  | slice b n e f => obtain ⟨A,_,_,_,h1,h2,-⟩ := hR; cases h; exact ⟨_,h1,h2,by rintro ⟨_,_,h⟩; cases h⟩
  | central e f => cases h

section
include C

/-- Inner points of a cell which one piece shows are not in another passage or remaining cell. -/
theorem Ctx.clash {i i' : ℕ} {q : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some q) (hs : P1824.Solid q) (hne : i ≠ i') {d : S12.Address} (hd : d ≠ [])
    (h : core .marks (surfaceInput y ω) d ⊆ pieceAt y c.key.requests (ω,u) i) (h' : core .marks (surfaceInput y ω) d ⊆ pieceAt y c.key.requests (ω,u) i') : False := by
  obtain ⟨O,o1,⟨z,hz⟩,o3⟩ := C.hole d hd
  exact disjoint_left.1 (C.solid hi hs hne o1 (o3.trans h')) hz (h (o3 hz))

/-- After every time a caller which is alive cuts off children. -/
theorem Ctx.later {a : S12.Address} {s : ℝ≥0} (h : Alive (surfaceInput y ω) a s) : ∃ i k τ, BornAt (surfaceInput y ω) a i k τ ∧ s < τ := by
  obtain ⟨ℓ,l1,l2⟩ := P2148.alive_more h
  obtain ⟨i,-,k,-,σ,-,-,h1,h2,-⟩ := P2148.two_kids C.fine (lt_add_of_pos_right s l1) l2
  exact ⟨i,k,σ,h1,h2⟩

/-- A named caller below a child which is cut off inside of a passage or remaining cell: impossible. -/
theorem Ctx.no_below {i : ℕ} {P : Part} (hP : Proper (surfaceInput y ω) P) (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P) {a : S12.Address} {τ : ℝ≥0} (h : WorksAt (surfaceInput y ω) P a τ)
    {m : ℕ} {k : Fin 2} (hk : BornAt (surfaceInput y ω) a m k τ) {n b : S12.Address} (hn : P865.Occurs (mosaicRequests c.key.requests) n) (hb : TreeName (surfaceInput y ω) n b) (hp : P598.kid a m <+: b) : False := by
  obtain ⟨g1,g2,-,-,-,-,g3⟩ := work_window C.tree hP h
  obtain ⟨j,t,s,h1,h2,h3⟩ := C.last hn hb
  have hb0 : b ≠ [] := by rintro rfl; exact kid_ne_nil a m (List.prefix_nil.1 hp)
  have hne : j ≠ i := by
    rintro rfl
    obtain ⟨r,r1,r2,-⟩ := reads_home hR g2
    cases h1.symm.trans r1
    obtain rfl := C.name_only r2 hb
    exact P2148.kid_long hp (List.prefix_refl _)
  obtain ⟨i',k',σ,h4,h5⟩ := C.later h2
  have e : core .marks (surfaceInput y ω) (P598.kid b i') ⊆ rest .marks (surfaceInput y ω) b s := fun z hz => subset_closure (mem_iUnion₂.2 ⟨i',⟨k',σ,h4,h5⟩,hz⟩)
  refine C.clash h1 trivial hne (kid_ne_nil b i') (e.trans h3) ?_
  rw [C.bulk_piece hP hR g1]
  refine Subset.trans ?_ (g3 m k hk)
  refine C.sub (kid_ne_nil a m) (hp.trans ?_)
  rw [kid_eq]; unfold P873.child; rw [ite_eq_right hb0]; exact List.prefix_append _ _

/-- **A jump of the caller does not happen inside of a passage or a remaining cell.** -/
theorem Ctx.no_jump {i j : ℕ} {P : Part} (hP : Proper (surfaceInput y ω) P) (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P) {a : S12.Address} {τ : ℝ≥0} (h : WorksAt (surfaceInput y ω) P a τ)
    {m : ℕ} {k : Fin 2} {r : MosaicRequest} (hr : (mosaicRequests c.key.requests)[j]? = some r) (hj : JumpIs (surfaceInput y ω) (mosaicRequests c.key.requests) u j r.address a m k τ)
    (ha : TreeName (surfaceInput y ω) r.address a) : False := by
  have g := C.fit.sam.fine.base
  have hv := (P2066.facts_of C.fit).tree.node a
  obtain ⟨-,I,hI,hd,-⟩ := P2136.jump_step C.fit (C.follows ha) hj
  have lI := P1374.at_tendsto g hv hI
  cases P with
  | sweep b e f =>
    obtain ⟨rfl,s,t,h1,h2,h3,h4⟩ := h
    obtain ⟨A,t1,t2,r1,r2,r3,r4⟩ := hR
    obtain rfl : A = r.address := C.one_name r1 hr r2 ha
    obtain ⟨f1,l1,e1⟩ := P2136.cut_stop C.fit (C.follows ha) (P2151.cut_from C.fit C.busy r3 h1)
    obtain ⟨f2,l2,e2⟩ := P2136.cut_stop C.fit (C.follows ha) (P2151.cut_to C.fit C.busy r4 h2)
    obtain ⟨n,q1,q2,q3,q4,q5,q6⟩ := (C.separate.and (hd.and (e1.and (e2.and ((P1374.lt_ev g tendsto_id l1.1 lI (NNReal.coe_lt_coe.2 h3)).and (P1374.lt_ev g tendsto_id lI l2.1 (NNReal.coe_lt_coe.2 h4))))))).exists
    exact P1866.sweep_avoids q1 r1 q2 (q3.le.trans (le_of_lt q5)) (lt_of_lt_of_eq q6 q4.symm)
  | rest b e =>
    obtain ⟨rfl,s,h1,h3⟩ := h
    obtain ⟨A,t1,r1,r2,r3⟩ := hR
    obtain rfl : A = r.address := C.one_name r1 hr r2 ha
    obtain ⟨f1,l1,e1⟩ := P2136.cut_stop C.fit (C.follows ha) (P2151.cut_from C.fit C.busy r3 h1)
    obtain ⟨n,q1,q2,q3,q5⟩ := (C.separate.and (hd.and (e1.and (P1374.lt_ev g tendsto_id l1.1 lI (NNReal.coe_lt_coe.2 h3))))).exists
    exact P1866.terminal_avoids q1 r1 q2 (q3.le.trans (le_of_lt q5))
  | _ => exact h.elim

/-- What a part which jumps reads. -/
theorem Ctx.jump_read {j : ℕ} {a : S12.Address} {m : ℕ} {k : Fin 2} {τ : ℝ≥0} (hb : BornAt (surfaceInput y ω) a m k τ) {Q : Part} (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j Q)
    (h : Q = .bridge a m ∨ ∃ e f, Q = .slice a m e f) : ∃ r, (mosaicRequests c.key.requests)[j]? = some r ∧ TreeName (surfaceInput y ω) r.address a ∧ r.isJump = true ∧
      JumpIs (surfaceInput y ω) (mosaicRequests c.key.requests) u j r.address a m k τ := by
  rcases h with rfl | ⟨e,f,rfl⟩
  · obtain ⟨A,ε,h1,h2,h3⟩ := hR
    exact ⟨_,h1,h2,rfl,P2151.jump_is C.fit C.busy ⟨_,_,_,h1,rfl,rfl,h3⟩ hb⟩
  · obtain ⟨A,ε,t,t',h1,h2,h3,-⟩ := hR
    exact ⟨_,h1,h2,rfl,P2151.jump_is C.fit C.busy ⟨_,_,_,h1,rfl,rfl,h3⟩ hb⟩

/-- **Nothing happens twice**, clauses 1 and 2 of `P1548.Apart`. -/
theorem Ctx.works_apart {i j : ℕ} (hij : i ≠ j) {P Q : Part} (hP : Proper (surfaceInput y ω) P) (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P)
    (hQ : Proper (surfaceInput y ω) Q) (hS : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j Q) (a : S12.Address) (τ : ℝ≥0) (h : WorksAt (surfaceInput y ω) P a τ) :
    ¬ Happens (surfaceInput y ω) Q a τ := by
  rintro (h' | ⟨m,k,hk,h'⟩ | ⟨m,k,b,d,hk,hh,rfl⟩)
  · obtain ⟨g1,-,s,s1,s2,s3,-⟩ := work_window C.tree hP h
    obtain ⟨g1',-,s',s1',s2',s3',-⟩ := work_window C.tree hQ h'
    have hmax : Alive (surfaceInput y ω) a (max s s') := by rcases max_choice s s' with e | e <;> rw [e] <;> assumption
    obtain ⟨ℓ,l1,l2⟩ := P2148.alive_more hmax
    have hlt : max s s' < min (max s s' + ℓ) τ := lt_min (lt_add_of_pos_right _ l1) (max_lt s1 s1')
    obtain ⟨n,-,k,-,σ,-,-,h1,h2,h3,-⟩ := P2148.two_kids C.fine hlt (P2148.alive_mono l2 (min_le_left _ _))
    have hsub := P1996.kid_span h1 h2 h3
    obtain ⟨r,r1,r2⟩ := bulk_solid hR g1
    refine C.clash r1 r2 hij (kid_ne_nil a n) ?_ ?_
    · rw [C.bulk_piece hP hR g1]
      exact hsub.trans ((P2148.span_mono (le_max_left _ _) le_rfl).trans (s3 _ (min_le_right _ _)))
    · rw [C.bulk_piece hQ hS g1']
      exact hsub.trans ((P2148.span_mono (le_max_right _ _) le_rfl).trans (s3' _ (min_le_right _ _)))
  · obtain ⟨r,r1,r2,-,r3⟩ := C.jump_read hk hS h'
    exact C.no_jump hP hR h r1 r3 r2
  · obtain ⟨r,r1,r2,r3⟩ := reads_home hS hh
    refine C.no_below hP hR h hk ⟨r,List.mem_of_getElem? r1,r3,.refl⟩ r2 ?_
    unfold below'; rw [ite_eq_right (kid_ne_nil a m)]; exact List.prefix_append _ _

end
end CriticalFK.P2147
#print axioms CriticalFK.P2147.Ctx.works_apart
