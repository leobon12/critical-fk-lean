import CriticalFK.P2152Chart
import CriticalFK.P2147
import CriticalFK.P2071Block

/-! P2152: **`P1548.Gap18`** (protection). The second chart asks for the partners of the parts of the first block. The block of the first chart consists of the pieces which meet the balls B of `Round`; so its parts cover B, their partners show the same sets and cover B too.
A piece of the second chart outside of the block does not meet B: passages and remaining cells by `P2071.solid_apart`; a jump or a small arc in B (`small_part`) has a partner in the first input, which is apart from the whole first block, against `no_more`.
`transfer` is the statement for two good samples, `Gap18_of` the task. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2152
open I01 P598 P1548 P1995
open K13 (Data Visit IsExploration jointInput)
open P2147 (Ctx IsBulk)
open P2148 (tt Link Mate arc_eq)

theorem forall_mem {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (H : List.Forall₂ R l l') : (∀ x ∈ l, ∃ z ∈ l', R x z) ∧ ∀ z ∈ l', ∃ x ∈ l, R x z := by
  induction H with
  | nil => simp
  | cons h1 _ ih =>
    refine ⟨fun x hx => ?_,fun z hz => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_,List.mem_cons_self,h1⟩
      · obtain ⟨z,hz,h⟩ := ih.1 x hx; exact ⟨z,List.mem_cons_of_mem _ hz,h⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨_,List.mem_cons_self,h1⟩
      · obtain ⟨x,hx,h⟩ := ih.2 z hz; exact ⟨x,List.mem_cons_of_mem _ hx,h⟩

theorem reads_lt {v : SurfaceInput} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {P : Part} (h : Reads v q m i P) : i < q.length := by
  have : ∃ r, q[i]? = some r := by
    cases P with
    | sweep a e f => obtain ⟨_,_,_,h,-⟩ := h; exact ⟨_,h⟩
    | rest a e => obtain ⟨_,_,h,-⟩ := h; exact ⟨_,h⟩
    | bridge a i => obtain ⟨_,_,h,-⟩ := h; exact ⟨_,h⟩
    | slice a i e f => obtain ⟨_,_,_,_,h,-⟩ := h; exact ⟨_,h⟩
    | central e f => obtain ⟨_,_,h,-⟩ := h; exact ⟨_,h⟩
  obtain ⟨r,h⟩ := this
  exact (List.getElem?_eq_some_iff.1 h).1

/-- What is apart from an arc is apart from a smaller arc. -/
theorem apart_slice {v : SurfaceInput} {P : Part} {a : S12.Address} {n : ℕ} {e f e₁ f₁ : Cut} (h : Apart v P (.slice a n e f)) (h1 : e.pos ≤ e₁.pos) (h2 : f₁.pos ≤ f.pos) : Apart v P (.slice a n e₁ f₁) := by
  refine ⟨fun b τ hw hh => h.1 b τ hw ?_,fun _ _ hw => hw.elim,fun b i _ => (by rintro ⟨⟩),fun b e' f' e'' f'' q1 q2 => ?_⟩
  · rcases hh with hh | ⟨i,k,hb,hh | ⟨e',f',hh⟩⟩ | hh
    · exact hh.elim
    · cases hh
    · cases hh; exact .inr (.inl ⟨n,k,hb,.inr ⟨e,f,rfl⟩⟩)
    · exact .inr (.inr hh)
  · rcases q2 with ⟨a',n',q2,rfl⟩ | ⟨q2,-⟩
    · cases q2
      rcases h.2.2.2 _ e' f' e f q1 (.inl ⟨a,n,rfl,rfl⟩) with k | k
      · exact .inl (k.trans h1)
      · exact .inr (h2.trans k)
    · cases q2

theorem apart_central {v : SurfaceInput} {P : Part} {e f e₁ f₁ : Cut} (h : Apart v P (.central e f)) (h1 : e.pos ≤ e₁.pos) (h2 : f₁.pos ≤ f.pos) : Apart v P (.central e₁ f₁) := by
  refine ⟨fun b τ hw hh => h.1 b τ hw ?_,fun _ _ hw => hw.elim,fun b i _ => (by rintro ⟨⟩),fun b e' f' e'' f'' q1 q2 => ?_⟩
  · rcases hh with hh | ⟨i,k,hb,hh | ⟨e',f',hh⟩⟩ | ⟨i,k,b,c,hb,hh,-⟩
    · exact hh.elim
    · cases hh
    · cases hh
    · cases hh
  · rcases q2 with ⟨a',n',q2,-⟩ | ⟨q2,rfl⟩
    · cases q2
    · cases q2
      rcases h.2.2.2 _ e' f' e f q1 (.inr ⟨rfl,rfl⟩) with k | k
      · exact .inl (k.trans h1)
      · exact .inr (h2.trans k)

/-- An arc which meets an open set contains a small arc in it. -/
theorem small_arc {r : Full} {V : S12.Address → Visit} (h : P2148.Fine (tt r) V) {b : S12.Address} (hp : (V b).positive = true) {e f : Cut} (ho : CutsOk e f) {B : Set ST1.Sphere} (hB : IsOpen B)
    (hm : (arc r b e.pos f.pos ∩ B).Nonempty) : ∃ e₁ f₁, CutsOk e₁ f₁ ∧ e.pos ≤ e₁.pos ∧ f₁.pos ≤ f.pos ∧ arc r b e₁.pos f₁.pos ⊆ B := by
  rw [arc_eq h.good] at hm
  obtain ⟨_,⟨T,hT,rfl⟩,hz⟩ := hm
  have hU : IsOpen (P2067.ringPath r.1.1 r.2 V b ⁻¹' B) := hB.preimage (P2148.ring_cont h.good hp)
  have hT' : T ∈ closure (Ioo e.pos f.pos) := by rw [closure_Ioo ho.2.2.ne]; exact hT
  obtain ⟨T',t1,t2⟩ := mem_closure_iff.1 hT' _ hU hz
  obtain ⟨l,m,⟨l1,l2⟩,l3⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨e.pos,t2.1⟩ ⟨f.pos,t2.2⟩).1 ((hU.inter isOpen_Ioo).mem_nhds ⟨t1,t2⟩)
  obtain ⟨x,x1,x2⟩ := exists_between l1
  obtain ⟨z,z1,z2⟩ := exists_between l2
  have hx := (l3 ⟨x1,x2.trans l2⟩).2
  have hy := (l3 ⟨l1.trans z1,z2⟩).2
  have he := P2148.cut_mem ho.1
  have hf := P2148.cut_mem ho.2.1
  refine ⟨.mark 0 x,.mark 1 z,⟨⟨he.1.trans_lt hx.1,hx.2.trans_le hf.2⟩,⟨he.1.trans_lt hy.1,hy.2.trans_le hf.2⟩,x2.trans z1⟩,hx.1.le,hy.2.le,?_⟩
  rw [arc_eq h.good]
  rintro _ ⟨S,hS,rfl⟩
  exact (l3 ⟨x1.trans_le hS.1,hS.2.trans_lt z2⟩).1

/-- **A jump or an arc which meets B contains a jump or an arc in B**, and what is apart from the first is apart from the second. -/
theorem small_part {r : Full} {V : S12.Address → Visit} (h : P2148.Fine (tt r) V) {Q : Part} (hQ : Proper r.1.1 Q) (hb : ¬ IsBulk Q) {B : Set ST1.Sphere} (hB : IsOpen B) (hm : (body r Q ∩ B).Nonempty) :
    ∃ Q₁, Proper r.1.1 Q₁ ∧ ¬ IsBulk Q₁ ∧ body r Q₁ ⊆ B ∧ ∀ P, Apart r.1.1 P Q → Apart r.1.1 P Q₁ := by
  cases Q with
  | sweep _ _ _ => exact absurd trivial hb
  | rest _ _ => exact absurd trivial hb
  | bridge a i =>
    refine ⟨_,hQ,hb,?_,fun _ h => h⟩
    obtain ⟨k,τ,c,h1,-⟩ := hQ
    have al := P2148.born_alive h1
    rw [P2148.bridge_body h.tree h1,show turn r.1.1 a τ = _ from P2148.turn_point h al.1 al.2] at hm ⊢
    obtain ⟨z,hz,hz'⟩ := hm
    rintro z' hz''
    rw [show z' = z from hz''.trans hz.symm]; exact hz'
  | slice a i e f =>
    obtain ⟨⟨k,τ,c,h1,h2,h3⟩,ho⟩ := hQ
    obtain ⟨c',c1,c2⟩ := P2148.kid_positive h.good (P598.kid a i)
    cases Option.some.inj (h2.symm.trans c1)
    obtain ⟨e₁,f₁,g1,g2,g3,g4⟩ := small_arc h (c2.symm.trans h3) ho hB hm
    exact ⟨.slice a i e₁ f₁,⟨⟨k,τ,c,h1,h2,h3⟩,g1⟩,fun h => h,g4,fun P hP => apart_slice hP g2 g3⟩
  | central e f =>
    obtain ⟨e₁,f₁,g1,g2,g3,g4⟩ := small_arc h h.good.tour.tour.blue.positive hQ hB hm
    exact ⟨.central e₁ f₁,g1,fun h => h,g4,fun P hP => apart_central hP g2 g3⟩

theorem mate_thin {W : Window} {r r' : Full} {V V' : S12.Address → Visit} {P P' : Part} (h : Mate W r r' V V' P P') (hb : ¬ IsBulk P) : ¬ IsBulk P' := by
  cases h <;> first | exact absurd trivial hb | exact fun h => h

section
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω}

/-- A passage or a remaining cell outside of a list of pieces misses every open set which these pieces fill. -/
theorem solid_list {ω : Ω} {D : Data} {V : S12.Address → Visit} {u : MosaicMarks} {c : FiniteChartCode} (C : Ctx y ω D V u c) {J : List ℕ} {i : ℕ} {q : MosaicRequest}
    (hi : (mosaicRequests c.key.requests)[i]? = some q) (hs : P1824.Solid q) (hn : i ∉ J) {O : Set ST1.Sphere} (hO : IsOpen O) (h : O ⊆ ⋃ j ∈ J, pieceAt y c.key.requests (ω,u) j) : Disjoint O (pieceAt y c.key.requests (ω,u) i) := by
  let G := gaugeMap .marks (y.sphere ω).1
  have T := C.typ
  have key := P2071.solid_apart T.sample T.quiet C.real T.side (T.limits _ (Eventually.mono C.real fun _ h => h.1)) hi hs (I := {j | j ∈ J}) hn (hO.preimage G.continuous) (by
    intro z hz
    obtain ⟨j,hj,h1⟩ := mem_iUnion₂.1 (h hz)
    rw [P2071.pieceAt_raw] at h1
    obtain ⟨z',h2,h3⟩ := h1
    rw [← G.injective h3]
    exact mem_iUnion₂.2 ⟨j,hj,h2⟩)
  rw [P2071.pieceAt_raw]
  refine disjoint_left.2 ?_
  rintro _ hz ⟨z,hz',rfl⟩
  exact disjoint_left.1 key hz hz'

/-- **Two good samples.** The block of the second chart consists of the pieces which meet B too, and stays in W. -/
theorem transfer {ω ω' : Ω} {D D' : Data} {V V' : S12.Address → Visit} {u u' : MosaicMarks} {c c' : FiniteChartCode} (C : Ctx y ω D V u c) (C' : Ctx y ω' D' V' u' c') {w w' : S10.WallSample} {W : Window}
    (L : Link W (surfaceInput y ω,D) (surfaceInput y ω',D') V V') {J J' : List ℕ} {π π' : List Part} {B : Set ST1.Sphere} (hO : IsOpen B)
    (hJ : ∀ i, i ∈ J ↔ i < (mosaicRequests c.key.requests).length ∧ (pieceAt y c.key.requests (ω,u) i ∩ B).Nonempty)
    (h1 : ReadsAll (surfaceInput y ω) c.key.requests u J π) (h2 : ∀ P ∈ π, Proper (surfaceInput y ω) P) (hin : ∀ P ∈ π, body ((surfaceInput y ω,w),D) P ⊆ onSphere W)
    (h1' : ReadsAll (surfaceInput y ω') c'.key.requests u' J' π') (h2' : ∀ P ∈ π', Proper (surfaceInput y ω') P)
    (hS : List.Forall₂ (SamePart (points W) ((surfaceInput y ω,w),D) ((surfaceInput y ω',w'),D')) π π') :
    (∀ i, i ∈ J' ↔ i < (mosaicRequests c'.key.requests).length ∧ (pieceAt y c'.key.requests (ω',u') i ∩ B).Nonempty) ∧ ∀ i ∈ J', pieceAt y c'.key.requests (ω',u') i ⊆ onSphere W := by
  let r : Full := ((surfaceInput y ω,w),D)
  let r' : Full := ((surfaceInput y ω',w'),D')
  have L : Link W (tt r) (tt r') V V' := L
  obtain ⟨r1,r2⟩ := P2147.reads_mem h1
  obtain ⟨r1',r2'⟩ := P2147.reads_mem h1'
  have hr : ∀ P ∈ π, ∃ j ∈ J, Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j P ∧ Proper (surfaceInput y ω) P := fun P hP => by
    obtain ⟨j,hj,h⟩ := r1 P hP; exact ⟨j,hj,h,h2 P hP⟩
  have hl : ∀ j ∈ J, ∃ P ∈ π, Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j P ∧ Proper (surfaceInput y ω) P := fun j hj => by
    obtain ⟨P,hP,h⟩ := r2 j hj; exact ⟨P,hP,h,h2 P hP⟩
  have hJ' : ∀ i P, Proper (surfaceInput y ω) P → Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P → (body r P ∩ B).Nonempty → i ∈ J := fun i P p1 p2 p3 =>
    (hJ i).2 ⟨reads_lt p2,by rw [piece_body C w p1 p2]; exact p3⟩
  -- partners
  obtain ⟨s1,s2⟩ := forall_mem hS
  have m1 : ∀ P ∈ π, ∃ P' ∈ π', Mate W r r' V V' P P' := fun P hP => by
    obtain ⟨P',hP',h⟩ := s1 P hP; exact ⟨P',hP',mate_of_same L (h2 P hP) (h2' P' hP') (hin P hP) h⟩
  have m2 : ∀ P' ∈ π', ∃ P ∈ π, Mate W r r' V V' P P' := fun P' hP' => by
    obtain ⟨P,hP,h⟩ := s2 P' hP'; exact ⟨P,hP,mate_of_same L (h2 P hP) (h2' P' hP') (hin P hP) h⟩
  have cov := block_cover C w hl hJ'
  have hW : B ⊆ onSphere W := fun z hz => by
    obtain ⟨P,hP,h⟩ := mem_iUnion₂.1 (cov hz); exact hin P hP h
  -- the pieces of the second block
  have same : ∀ i ∈ J', ∃ P ∈ π, pieceAt y c'.key.requests (ω',u') i = body r P := fun i hi => by
    obtain ⟨P',hP',h⟩ := r2' i hi
    obtain ⟨P,hP,hM⟩ := m2 P' hP'
    exact ⟨P,hP,(piece_body C' w' (h2' P' hP') h).trans (body_eq L hM)⟩
  have cov' : B ⊆ ⋃ i ∈ J', pieceAt y c'.key.requests (ω',u') i := fun z hz => by
    obtain ⟨P,hP,h⟩ := mem_iUnion₂.1 (cov hz)
    obtain ⟨P',hP',hM⟩ := m1 P hP
    obtain ⟨i,hi,g⟩ := r1' P' hP'
    refine mem_iUnion₂.2 ⟨i,hi,?_⟩
    rw [piece_body C' w' (h2' P' hP') g,body_eq L hM]; exact h
  refine ⟨fun i => ⟨fun hi => ?_,?_⟩,fun i hi => ?_⟩
  · obtain ⟨P',hP',g⟩ := r2' i hi
    obtain ⟨P,hP,e⟩ := same i hi
    obtain ⟨j,hj,q1,q2⟩ := hr P hP
    refine ⟨reads_lt g,?_⟩
    rw [e,← piece_body C w q2 q1]; exact ((hJ j).1 hj).2
  · rintro ⟨hlt,hne⟩
    by_contra hn
    obtain ⟨Q,q1,q2⟩ := C'.part_of (List.getElem?_eq_getElem hlt)
    by_cases hb : IsBulk Q
    · obtain ⟨q,g1,g2⟩ := P2147.bulk_solid q1 hb
      obtain ⟨z,z1,z2⟩ := hne
      exact disjoint_left.1 (solid_list C' g1 g2 hn hO cov') z2 z1
    · rw [piece_body C' w' q2 q1] at hne
      obtain ⟨Q₁,g1,g2,g3,g4⟩ := small_part (r := r') C'.fine q2 hb hO hne
      obtain ⟨Q₂,hM,-⟩ := P2148.mate_exists L.symm g1 (g3.trans hW)
      refine no_more C w hr hl hJ' hO hW (hM.proper L.symm) (mate_thin hM g2) ((body_eq L.symm hM).subset.trans g3) fun P hP => ?_
      obtain ⟨P',hP',hM'⟩ := m1 P hP
      obtain ⟨j,hj,p1⟩ := r1' P' hP'
      exact P2148.apart_of L.symm (hM'.symm L) hM (g4 P' (C'.apart (by rintro rfl; exact hn hj) (h2' P' hP') p1 q2 q1))
  · obtain ⟨P,hP,e⟩ := same i hi
    rw [e]; exact hin P hP

end

theorem ball_open (n : ℕ) : IsOpen (ballUnion n) := by
  unfold ballUnion region
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

/-- **`P1548.Gap18`.** -/
theorem Gap18_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P1548.Gap18 := by
  intro Ω _ _ y hy q hq K U W hK _ hWU
  have H : P1860.CutInputs := ⟨h53,h53',h57,mixed,dense,clock⟩
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  obtain ⟨A,B,a1,b1,g⟩ := P2151.good_pairs H h1 h3 hy hq hF
  have a2 := Measure.ae_ae_of_ae_prod (P2071.typical_ae h1 h3 hT h9 hy)
  have b2 := P2148.fine_joint H hT hC h9 h6 hs h1 h3 hy hq
  refine ⟨{ω | ω ∈ A ∧ ∀ᵐ u ∂mosaicMarkLaw, P2071.Typical y (ω,u)},{r | r ∈ B ∧ ∃ V, P2148.Fine (tt r) V},a1.and a2,b1.and b2,?_⟩
  rintro ω ⟨w1,w2⟩ r ⟨s1,V,s2⟩ ω' ⟨w1',w2'⟩ r' ⟨s1',V',s2'⟩ hi hi' tw
  have L := P2148.link_of hWU s2 s2' tw
  obtain ⟨-,f1,f2,f3,-⟩ := g ω w1 r s1 hi
  obtain ⟨-,f1',f2',f3',-⟩ := g ω' w1' r' s1' hi'
  obtain ⟨⟨v,w⟩,D⟩ := r
  obtain ⟨⟨v',w'⟩,D'⟩ := r'
  obtain rfl : surfaceInput y ω = v := hi
  obtain rfl : surfaceInput y ω' = v' := hi'
  refine ⟨{u | ¬ (P2071.Typical y (ω,u) ∧ P1867.Fair u)},{u | ¬ (P2071.Typical y (ω',u) ∧ P1867.Fair u)},ae_iff.1 (w2.and P1867.fair_ae),ae_iff.1 (w2'.and P1867.fair_ae),?_⟩
  intro u hu u' hu' e e' J J' π π' hg hn hTi rd fit wi st hTi' ha' fit' tl hS
  obtain ⟨t1,t2⟩ := not_not.1 hu
  obtain ⟨t1',t2'⟩ := not_not.1 hu'
  obtain ⟨bound,hst⟩ := hg.1.2.1
  obtain ⟨hsep,⟨bound',hst'⟩,hres⟩ := st
  have hR : P1824.Real y e.1 (ω,u) := Eventually.mono hst fun j hj => hj.2
  have hR' : P1824.Real y e'.1 (ω',u') := Eventually.mono hst' fun j hj => hj.2
  have C : Ctx y ω D V u e.1 := ⟨f1,f2,f3,s2,t1,hR,t2,hTi.1.form⟩
  have C' : Ctx y ω' D' V' u' e'.1 := ⟨f1',f2',f3',s2',t1',hR',t2',hTi'.1.form⟩
  obtain ⟨J₀,hJ₀,-,n,n1,n2⟩ := hn
  obtain rfl : J₀ = J := by have := hJ₀.2.2.1.symm.trans hTi.2.2.1; simpa using this
  obtain ⟨k1,k2⟩ := transfer C C' (w := w) (w' := w') L (ball_open n) n2 rd fit.proper wi tl.block fit'.proper hS
  have hb : e'.1.groups.getD e'.2.val [] = J' := by
    have h0 : e'.2.val = 0 := by have := e'.2.isLt; have := hTi'.2.1; omega
    rw [h0,hTi'.2.2.1]; rfl
  refine ⟨⟨⟨hsep,⟨bound',hst'⟩,?_⟩,hres,?_⟩,J',hTi',ha',n,n1,k1⟩
  · refine P2071.protects_of_apart t1' hR' e'.2 hK fun i hi hI => ?_
    rw [hb] at hI
    exact disjoint_left.2 fun z hz hz' => hI ((k1 i).2 ⟨hi,z,hz',n1 hz⟩)
  · refine P2071.inside_of_pieces t1' hR' e'.2 W.isOpen fun i hi => ?_
    rw [hb] at hi
    exact k2 i hi

end CriticalFK.P2152
#print axioms CriticalFK.P2152.Gap18_of
