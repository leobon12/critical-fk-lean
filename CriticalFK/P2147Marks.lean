import CriticalFK.P2147Apart

/-! P2147, part 4: one mark is used once (`Ctx.marks`); a sweep or remaining cell outside of the block leaves room (`Ctx.room`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2147
open I01 P598 P1548 P1995
open K13 (Data Visit)
open P2067 (CutAt RingCut JumpIs Alive TreeFine)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit} {u : MosaicMarks} {c : FiniteChartCode} (C : Ctx y ω D V u c)

/-- The axis x of a part is the axis of its request. -/
def Axis (v : SurfaceInput) (z : ℕ × S12.Address × ℚ × ℕ) (x : ℕ × S12.Address) : Prop :=
  (∃ A a, z = (0,A,0,0) ∧ x = (0,a) ∧ TreeName v A a) ∨ (∃ A a ε r m, z = (1,A,ε,r) ∧ x = (1,P598.kid a m) ∧ TreeName v A a ∧ 0 < ε ∧ Picks v a true ε r m) ∨ (z = (2,[],0,0) ∧ x = (1,[]))

theorem axis_unique {v : SurfaceInput} (F : TreeFine v) {z : ℕ × S12.Address × ℚ × ℕ} {x x' : ℕ × S12.Address} (h : Axis v z x) (h' : Axis v z x') : x = x' := by
  rcases h with ⟨A,a,rfl,rfl,h1⟩ | ⟨A,a,ε,r,m,rfl,rfl,h1,h0,h2⟩ | ⟨rfl,rfl⟩ <;> rcases h' with ⟨A',a',e,rfl,h1'⟩ | ⟨A',a',ε',r',m',e,rfl,h1',h0',h2'⟩ | ⟨e,rfl⟩ <;> simp only [Prod.mk.injEq] at e <;> try omega
  · obtain ⟨-,rfl,-⟩ := e
    rw [P2067.name_unique F _ h1 h1']
  · obtain ⟨-,rfl,rfl,rfl⟩ := e
    obtain rfl := P2067.name_unique F _ h1 h1'
    rw [P2067.picks_unique F (by exact_mod_cast h0) h2 h2']
  · rfl

theorem from_mark {v : SurfaceInput} {q : MosaicRequests} {A b : S12.Address} {t : MosaicTime} {k : ℕ} {τ : ℝ≥0} (h : ReadsFrom v q u A b t (.mark k τ)) : ∃ lo hi, t = .mark lo hi k ∧ lo < hi ∧ mosaicTime u (.mark lo hi k) = τ := by
  cases t <;> simp only [ReadsFrom] at h
  obtain ⟨rfl,h1,h2⟩ := h; exact ⟨_,_,rfl,h1,h2⟩
theorem to_mark {v : SurfaceInput} {q : MosaicRequests} {A b : S12.Address} {t : MosaicTime} {k : ℕ} {τ : ℝ≥0} (h : ReadsTo v q u A b t (.mark k τ)) : ∃ lo hi, t = .mark lo hi k ∧ lo < hi ∧ mosaicTime u (.mark lo hi k) = τ := by
  cases t <;> simp only [ReadsTo] at h
  obtain ⟨rfl,h1,h2⟩ := h; exact ⟨_,_,rfl,h1,h2⟩
theorem cut_mark {t : MosaicTime} {k : ℕ} {φ : ℝ} (h : ReadsCut u t (.mark k φ)) : ∃ lo hi, t = .mark lo hi k ∧ lo < hi ∧ mosaicTime u (.mark lo hi k) = φ := by
  cases t <;> simp only [ReadsCut] at h
  obtain ⟨rfl,h1,h2⟩ := h; exact ⟨_,_,rfl,h1,h2⟩

include C

/-- A mark of a part is a mark of its request. -/
theorem Ctx.uses {i : ℕ} {P : Part} (hP : Proper (surfaceInput y ω) P) (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P) {k : ℕ} {x : ℕ × S12.Address} {φ : ℝ} (h : P.Uses k x φ) :
    ∃ r lo hi, (mosaicRequests c.key.requests)[i]? = some r ∧ MosaicTime.mark lo hi k ∈ r.times ∧ lo < hi ∧ mosaicTime u (.mark lo hi k) = φ ∧ Axis (surfaceInput y ω) (markAxis (u.2[i]?.getD 0) r) x := by
  cases P with
  | sweep a e f =>
    obtain ⟨A,t,t',h1,h2,h3,h4⟩ := hR
    obtain ⟨τ,rfl | rfl,rfl,rfl⟩ := h
    · obtain ⟨lo,hi,rfl,h5,h6⟩ := from_mark h3
      exact ⟨_,lo,hi,h1,by simp [MosaicRequest.times],h5,h6,.inl ⟨A,a,rfl,rfl,h2⟩⟩
    · obtain ⟨lo,hi,rfl,h5,h6⟩ := to_mark h4
      exact ⟨_,lo,hi,h1,by simp [MosaicRequest.times],h5,h6,.inl ⟨A,a,rfl,rfl,h2⟩⟩
  | rest a e =>
    obtain ⟨A,t,h1,h2,h3⟩ := hR
    obtain ⟨τ,rfl,rfl,rfl⟩ := h
    obtain ⟨lo,hi,rfl,h5,h6⟩ := from_mark h3
    exact ⟨_,lo,hi,h1,by simp [MosaicRequest.times],h5,h6,.inl ⟨A,a,rfl,rfl,h2⟩⟩
  | bridge a m => exact h.elim
  | slice a m e f =>
    obtain ⟨⟨_,_,_,hb,-⟩,-⟩ := hP
    obtain ⟨r,g1,-,-,g⟩ := C.jump_read hb hR (.inr ⟨_,_,rfl⟩)
    obtain ⟨A,ε,t,t',h1,h2,h3,h4,h4'⟩ := hR
    have h0 : 0 < ε := by
      obtain ⟨r',f',ε',l1,-,l2,l3,-⟩ := g
      cases h1.symm.trans l1
      cases l2
      exact l3
    obtain ⟨rfl | rfl,rfl⟩ := h
    · obtain ⟨lo,hi,rfl,h5,h6⟩ := cut_mark h4
      exact ⟨_,lo,hi,h1,by simp [MosaicRequest.times],h5,h6,.inr (.inl ⟨A,a,ε,_,m,rfl,rfl,h2,h0,h3⟩)⟩
    · obtain ⟨lo,hi,rfl,h5,h6⟩ := cut_mark h4'
      exact ⟨_,lo,hi,h1,by simp [MosaicRequest.times],h5,h6,.inr (.inl ⟨A,a,ε,_,m,rfl,rfl,h2,h0,h3⟩)⟩
  | central e f =>
    obtain ⟨t,t',h1,h4,h4'⟩ := hR
    obtain ⟨rfl | rfl,rfl⟩ := h
    · obtain ⟨lo,hi,rfl,h5,h6⟩ := cut_mark h4
      exact ⟨_,lo,hi,h1,by simp [MosaicRequest.times],h5,h6,.inr (.inr ⟨rfl,rfl⟩)⟩
    · obtain ⟨lo,hi,rfl,h5,h6⟩ := cut_mark h4'
      exact ⟨_,lo,hi,h1,by simp [MosaicRequest.times],h5,h6,.inr (.inr ⟨rfl,rfl⟩)⟩

/-- **One mark for each cut, one cut for each mark.** -/
theorem Ctx.marks {i j : ℕ} {P Q : Part} (hP : Proper (surfaceInput y ω) P) (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P)
    (hQ : Proper (surfaceInput y ω) Q) (hS : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j Q) {k : ℕ} {x : ℕ × S12.Address} {φ : ℝ} {k' : ℕ} {x' : ℕ × S12.Address} {φ' : ℝ}
    (h : P.Uses k x φ) (h' : Q.Uses k' x' φ') : k = k' ↔ x = x' ∧ φ = φ' := by
  obtain ⟨r,lo,hi,h1,h2,h3,h4,h5⟩ := C.uses hP hR h
  obtain ⟨r',lo',hi',h1',h2',h3',h4',h5'⟩ := C.uses hQ hS h'
  constructor
  · rintro rfl
    obtain ⟨N,n1⟩ := C.real.exists
    obtain ⟨rfl,rfl,e⟩ := n1.1.1.2.2 i j r r' h1 h1' lo hi lo' hi' k h2 h2'
    rw [e] at h5
    exact ⟨axis_unique C.tree h5 h5',h4.symm.trans h4'⟩
  · rintro ⟨-,rfl⟩
    by_contra hk
    have h6 := h4.trans h4'.symm
    simp only [mosaicTime] at h6
    have h7 : (0 : ℝ) < (hi : ℝ) - lo := sub_pos.2 (by exact_mod_cast h3)
    refine C.fair k k' hk ((lo' - lo) / (hi - lo)) ((hi' - lo') / (hi - lo)) ?_
    push_cast
    field_simp
    linarith

/-- A passage and a remaining cell contain a cell of the tree. -/
theorem Ctx.bulk_kid {P : Part} (hP : Proper (surfaceInput y ω) P) (hb : IsBulk P) : ∃ d ≠ [], core .marks (surfaceInput y ω) d ⊆ bulk (surfaceInput y ω) P := by
  have key : ∀ {a : S12.Address} {τ : ℝ≥0} {m : ℕ} {k : Fin 2}, WorksAt (surfaceInput y ω) P a τ → BornAt (surfaceInput y ω) a m k τ → ∃ d ≠ [], core .marks (surfaceInput y ω) d ⊆ bulk (surfaceInput y ω) P := by
    intro a τ m k h hk
    obtain ⟨-,-,s,-,-,-,g⟩ := work_window C.tree hP h
    exact ⟨_,kid_ne_nil a m,g m k hk⟩
  cases P with
  | sweep a e f =>
    obtain ⟨s,t,p,p1,p2,p3,p4,p5⟩ := id hP
    obtain ⟨m,-,k,-,σ,-,-,h1,h2,h3,-⟩ := P2148.two_kids C.fine p4 ⟨p,p1,p5⟩
    exact key (τ := σ) ⟨rfl,s,t,p2,p3,h2,h3⟩ h1
  | rest a e =>
    obtain ⟨s,p,p1,p2,p3,-⟩ := id hP
    obtain ⟨m,k,σ,h1,h2⟩ := C.later ⟨p,p1,p3⟩
    exact key (τ := σ) ⟨rfl,s,p2,h2⟩ h1
  | bridge _ _ => exact hb.elim
  | slice _ _ _ _ => exact hb.elim
  | central _ _ => exact hb.elim

/-- **Something is left.** -/
theorem Ctx.room {J : List ℕ} {π : List Part} (hr : ∀ P ∈ π, ∃ j ∈ J, Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j P ∧ Proper (surfaceInput y ω) P)
    {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hs : P1824.Solid r) (hJ : i ∉ J) : ∃ O : Set ST1.Sphere, IsOpen O ∧ O.Nonempty ∧ ∀ P ∈ π, Disjoint O (bulk (surfaceInput y ω) P) := by
  obtain ⟨P,h1,h2⟩ := C.part_of hi
  have hb : IsBulk P := by
    cases P with
    | sweep _ _ _ => trivial
    | rest _ _ => trivial
    | bridge a m => obtain ⟨_,_,h,-⟩ := h1; cases hi.symm.trans h; exact hs
    | slice a m e f => obtain ⟨_,_,_,_,h,-⟩ := h1; cases hi.symm.trans h; exact hs
    | central e f => obtain ⟨_,_,h,-⟩ := h1; cases hi.symm.trans h; exact hs
  obtain ⟨d,hd,hsub⟩ := C.bulk_kid h2 hb
  obtain ⟨O,o1,o2,o3⟩ := C.hole _ hd
  refine ⟨O,o1,o2,fun Q hQ => ?_⟩
  obtain ⟨j,hj,q1,q2⟩ := hr Q hQ
  by_cases hb' : IsBulk Q
  · obtain ⟨r',r1,r2⟩ := bulk_solid q1 hb'
    rw [← C.bulk_piece q2 q1 hb']
    refine C.solid r1 r2 (show j ≠ i by rintro rfl; exact hJ hj) o1 (o3.trans ?_)
    rw [C.bulk_piece h2 h1 hb]; exact hsub
  · rw [bulk_empty hb']; exact disjoint_empty _

end CriticalFK.P2147
#print axioms CriticalFK.P2147.Ctx.marks
#print axioms CriticalFK.P2147.Ctx.room
