import CriticalFK.P2147Ring

/-! P2147, part 6: every gap between the arcs of a block has a point which the block leaves free from inside (`Ctx.loose`); the parts lie in W (`Ctx.within`). -/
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
include C

/-- A part lies in the cell of its caller. -/
theorem Ctx.bulk_core {P : Part} (hP : Proper (surfaceInput y ω) P) {d : S12.Address} (hd : P.home = some d) : bulk (surfaceInput y ω) P ⊆ core .marks (surfaceInput y ω) d := by
  have key : ∀ s, P598.rest .marks (surfaceInput y ω) d s ⊆ core .marks (surfaceInput y ω) d := fun s => by
    rw [← P2078.rest_zero C.fit d]
    exact closure_mono (biUnion_mono (fun _ ⟨k,τ,h1,h2⟩ => ⟨k,τ,h1,lt_of_le_of_lt zero_le h2⟩) fun _ _ => subset_rfl)
  cases P with
  | sweep a e f => cases hd; rintro z ⟨s,t,-,-,hz⟩; exact key s (P2148.rest_span hz)
  | rest a e => cases hd; rintro z ⟨s,-,hz⟩; exact key s hz
  | bridge a i => exact empty_subset _
  | slice a i e f => exact empty_subset _
  | central e f => exact empty_subset _

/-- What lies behind a ring lies in the closed disk behind it. -/
theorem Ctx.bulk_behind {P Q : Part} (hP : Proper (surfaceInput y ω) P) {b : S12.Address} (hd : ∃ d, P.home = some d ∧ Behind b d) {i : ℕ} (hQ : Proper (surfaceInput y ω) Q)
    (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i Q) {e f : Cut} (hA : ArcOf Q b e f) : bulk (surfaceInput y ω) P ⊆ behind y c.key.requests (ω,u) i := by
  obtain ⟨d,h1,h2⟩ := hd
  refine (C.bulk_core hP h1).trans ?_
  rcases hA with ⟨a,m,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨⟨k,τ,_,hb,-⟩,-⟩ := hQ
    obtain ⟨r,r1,r2,-,r3⟩ := C.jump_read hb hR (.inr ⟨_,_,rfl⟩)
    have e : behind y c.key.requests (ω,u) i = jumpAt y c.key.requests (ω,u) i := by
      obtain ⟨A,ε,t,t',h,-⟩ := hR
      unfold behind; rw [h]
    rw [e,((P2136.at_sample C.fit).2 _ u i r r1 a r2).2 _ _ _ r3,P2078.rest_zero C.fit]
    unfold Behind at h2
    rw [ite_eq_right (kid_ne_nil a m)] at h2
    obtain ⟨c',rfl⟩ := h2
    exact C.sub (kid_ne_nil a m) (List.prefix_append _ _)
  · have e : behind y c.key.requests (ω,u) i = callerAt y ω [0] := by
      obtain ⟨t,t',h,-⟩ := hR
      unfold behind; rw [h]
    rw [e,(P2136.at_sample C.fit).1 [0] [0] rfl,P2078.rest_zero C.fit]
    unfold Behind at h2
    rw [ite_eq_left rfl] at h2
    obtain ⟨c',rfl⟩ := h2
    exact C.sub (by simp) ⟨c',rfl⟩

omit C in
theorem cut_unique {t : MosaicTime} {e e' : Cut} (h : ReadsCut u t e) (h' : ReadsCut u t e') : e = e' := by
  cases t <;> cases e <;> cases e' <;> simp only [ReadsCut] at h h' <;> try rfl
  obtain ⟨rfl,-,rfl⟩ := h
  obtain ⟨rfl,-,rfl⟩ := h'
  rfl

/-- The arc of a request is determined. -/
theorem Ctx.arc_once {i : ℕ} {P Q : Part} (hQ : Proper (surfaceInput y ω) Q) (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i Q) (hS : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P)
    {b : S12.Address} {e f : Cut} (h : ArcOf Q b e f) : ArcOf P b e f := by
  rcases h with ⟨a,m,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨⟨_,_,_,hb,-⟩,-⟩ := hQ
    obtain ⟨r,r1,-,-,q⟩ := C.jump_read hb hR (.inr ⟨_,_,rfl⟩)
    obtain ⟨A,ε,t,t',h1,h2,h3,h4,h5⟩ := hR
    have hκ : 0 < ε := by
      obtain ⟨r'',f'',ε',k1,-,k2,k3,-⟩ := q
      cases h1.symm.trans k1
      cases k2
      exact k3
    cases P with
    | slice a' m' e' f' =>
      obtain ⟨A',ε',s,s',g1,g2,g3,g4,g5⟩ := hS
      cases h1.symm.trans g1
      obtain rfl := C.name_only h2 g2
      obtain rfl := P2067.picks_unique C.tree (by exact_mod_cast hκ) h3 g3
      obtain rfl := cut_unique h4 g4
      obtain rfl := cut_unique h5 g5
      exact .inl ⟨a,m,rfl,rfl⟩
    | sweep a e f => obtain ⟨_,_,_,h,-⟩ := hS; cases h1.symm.trans h
    | bridge a i => obtain ⟨_,_,h,-⟩ := hS; cases h1.symm.trans h
    | rest a e => obtain ⟨_,_,h,-⟩ := hS; cases h1.symm.trans h
    | central e f => obtain ⟨_,_,h,-⟩ := hS; cases h1.symm.trans h
  · obtain ⟨t,t',h1,h4,h5⟩ := hR
    cases P with
    | central e' f' =>
      obtain ⟨s,s',g1,g4,g5⟩ := hS
      cases h1.symm.trans g1
      obtain rfl := cut_unique h4 g4
      obtain rfl := cut_unique h5 g5
      exact .inr ⟨rfl,rfl⟩
    | sweep a e f => obtain ⟨_,_,_,h,-⟩ := hS; cases h1.symm.trans h
    | bridge a i => obtain ⟨_,_,h,-⟩ := hS; cases h1.symm.trans h
    | rest a e => obtain ⟨_,_,h,-⟩ := hS; cases h1.symm.trans h
    | slice a i e f => obtain ⟨_,_,_,_,h,-⟩ := hS; cases h1.symm.trans h

/-- **The clause `loose`.** -/
theorem Ctx.loose (w : S10.WallSample) {J : List ℕ} {π : List Part} (hr : ∀ P ∈ π, ∃ j ∈ J, Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j P ∧ Proper (surfaceInput y ω) P)
    (hl : ∀ j ∈ J, ∃ P ∈ π, Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j P ∧ Proper (surfaceInput y ω) P) (ha : Airy y c.key.requests J (ω,u))
    {b : S12.Address} (hb : b = [] ∨ P1823.SignAt (surfaceInput y ω).1 b ∧ b ≠ [0]) {φ ψ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < ψ) (h2 : ψ ≤ 1)
    (hφ : φ = 0 ∨ ∃ P ∈ π, ∃ e f, ArcOf P b e f ∧ f.pos = φ) (hψ : ψ = 1 ∨ ∃ P ∈ π, ∃ e f, ArcOf P b e f ∧ e.pos = ψ)
    (hg : ∀ P ∈ π, ∀ e f, ArcOf P b e f → ψ ≤ e.pos ∨ f.pos ≤ φ) :
    ∃ z ∈ arc ((surfaceInput y ω,w),D) b φ ψ, ∀ P ∈ π, (∃ d, P.home = some d ∧ Behind b d) → z ∉ bulk (surfaceInput y ω) P := by
  have hG : P2082.Good (P2148.tt ((surfaceInput y ω,w),D)) V := C.fine.good
  have earc := fun φ ψ => P2148.arc_eq hG b φ ψ
  by_cases hB : ∃ P ∈ π, ∃ d, P.home = some d ∧ Behind b d
  swap
  · obtain ⟨z,hz⟩ : (arc ((surfaceInput y ω,w),D) b φ ψ).Nonempty := by rw [earc]; exact (nonempty_Icc.2 h1.le).image _
    exact ⟨z,hz,fun P hP hd => absurd ⟨P,hP,hd⟩ hB⟩
  have t0 : 0 < (φ + ψ) / 2 := by linarith
  have t1 : (φ + ψ) / 2 ≤ 1 := by linarith
  obtain ⟨i,Q,e,f,q1,q2,q3,q4,q5⟩ : ∃ i P e f, Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P ∧ Proper (surfaceInput y ω) P ∧ ArcOf P b e f ∧ e.pos ≤ (φ + ψ) / 2 ∧ (φ + ψ) / 2 ≤ f.pos := by
    by_cases hb1 : b = []
    · subst hb1; exact C.central_cover t0 t1
    · obtain ⟨hs,hb0⟩ := hb.resolve_left hb1
      obtain ⟨P,hP,d,g1,g2⟩ := hB
      obtain ⟨j,-,p1,p2⟩ := hr P hP
      obtain ⟨r,r1,r2,r3⟩ := reads_home p1 g1
      unfold Behind at g2
      rw [ite_eq_right hb1] at g2
      obtain ⟨c',rfl⟩ := g2
      exact C.ring_cover hb1 hb0 hs (List.mem_of_getElem? r1) r3 rfl r2 (List.prefix_append _ _) t0 t1
  have hcut : e.pos < f.pos ∧ 0 ≤ e.pos ∧ f.pos ≤ 1 := by
    have ok : CutsOk e f := by
      rcases q3 with ⟨a,m,rfl,-⟩ | ⟨rfl,-⟩
      · exact q2.2
      · exact q2
    refine ⟨ok.2.2,?_,?_⟩
    · have := ok.1; cases e with
      | start => exact le_rfl
      | stop => exact zero_le_one
      | mark k φ => exact this.1.le
    · have := ok.2.1; cases f with
      | start => exact zero_le_one
      | stop => exact le_rfl
      | mark k φ => exact this.2.le
  have hi : i ∉ J := by
    intro hi
    obtain ⟨P,hP,p1,p2⟩ := hl i hi
    -- the part which i reads
    have : ArcOf P b e f := C.arc_once q2 q1 p1 q3
    rcases hg P hP e f this with h | h <;> linarith
  have side : ∀ P ∈ π, ∀ e' f', ArcOf P b e' f' → f'.pos ≤ e.pos ∨ f.pos ≤ e'.pos := by
    intro P hP e' f' h
    obtain ⟨j,hj,p1,p2⟩ := hr P hP
    exact (C.apart (by rintro rfl; exact hi hj) p2 p1 q2 q1).2.2.2 b e' f' e f h q3
  have ok' : ∀ P ∈ π, ∀ e' f', ArcOf P b e' f' → e'.pos < f'.pos := by
    intro P hP e' f' h
    obtain ⟨j,hj,p1,p2⟩ := hr P hP
    rcases h with ⟨a,m,rfl,-⟩ | ⟨rfl,-⟩
    · exact p2.2.2.2
    · exact p2.2.2
  have l1 : φ ≤ e.pos := by
    rcases hφ with rfl | ⟨P,hP,e',f',h,rfl⟩
    · exact hcut.2.1
    · rcases side P hP e' f' h with k | k
      · exact k
      · have := ok' P hP e' f' h; linarith
  have l2 : f.pos ≤ ψ := by
    rcases hψ with rfl | ⟨P,hP,e',f',h,rfl⟩
    · exact hcut.2.2
    · rcases side P hP e' f' h with k | k
      · have := ok' P hP e' f' h; linarith
      · exact k
  obtain ⟨q,hq,hch⟩ : ∃ q, (mosaicRequests c.key.requests)[i]? = some q ∧ q.isChunk = true := by
    rcases q3 with ⟨a,m,rfl,-⟩ | ⟨rfl,-⟩
    · obtain ⟨A,ε,t,t',h,-⟩ := q1; exact ⟨_,h,rfl⟩
    · obtain ⟨t,t',h,-⟩ := q1; exact ⟨_,h,rfl⟩
  obtain ⟨z,z1,z2⟩ := ha i q hq hch hi
  refine ⟨z,?_,fun P hP hd => ?_⟩
  · rw [P2151.place (r := ((surfaceInput y ω,w),D)) (C.good w) q2 q1 (by rcases q3 with ⟨a,m,rfl,-⟩ | ⟨rfl,-⟩ <;> (intro _ _ h; cases h))] at z1
    have z3 : z ∈ arc ((surfaceInput y ω,w),D) b e.pos f.pos := by
      rcases q3 with ⟨a,m,rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact z1
    rw [earc] at z3 ⊢
    exact image_mono (Icc_subset_Icc l1 l2) z3
  · by_cases hb' : IsBulk P
    · obtain ⟨j,hj,p1,p2⟩ := hr P hP
      have e' := C.bulk_piece p2 p1 hb'
      rw [← e']
      exact z2 j hj (by rw [e']; exact C.bulk_behind p2 hd q2 q1 q3)
    · rw [bulk_empty hb']; exact notMem_empty z

/-- **The parts lie in W.** -/
theorem Ctx.within (w : S10.WallSample) {W : Set ℂ} {i : ℕ} {P : Part} (hP : Proper (surfaceInput y ω) P) (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P)
    (h : pieceAt y c.key.requests (ω,u) i ⊆ pt '' W) : body ((surfaceInput y ω,w),D) P ⊆ pt '' W := by
  by_cases hb : ∃ a m, P = .bridge a m
  · obtain ⟨a,m,rfl⟩ := hb
    obtain ⟨k,τ,_,hb,-⟩ := hP
    obtain ⟨r,r1,r2,-,r3⟩ := C.jump_read hb hR (.inl rfl)
    obtain ⟨A,ε,q1,-⟩ := hR
    cases r1.symm.trans q1
    have e := ((P2136.at_sample C.fit).2 _ u i _ r1 a r2).1 rfl (fun _ _ => Classical.choice ⟨pt 0⟩) _ ⟨m,k,τ,r3,rfl⟩
    obtain ⟨t0,t1⟩ := P2148.born_alive hb
    refine Subset.trans ?_ h
    rw [P2148.bridge_body (r := ((surfaceInput y ω,w),D)) C.tree hb,e]
    have hp : turn (surfaceInput y ω) a τ = _ := P2148.turn_point C.fine t0 t1
    change turn (surfaceInput y ω) a τ ⊆ _
    rw [hp]
    refine singleton_subset_iff.2 (mem_iInter₂.2 fun s hs => ?_)
    exact P1996.trunk_span a s τ (P2148.point_trunk C.fine hs t1 (le_of_lt hs) le_rfl)
  · push Not at hb
    rw [← P2151.place (r := ((surfaceInput y ω,w),D)) (C.good w) hP hR hb]
    exact h

end CriticalFK.P2147
#print axioms CriticalFK.P2147.Ctx.loose
#print axioms CriticalFK.P2147.Ctx.within
