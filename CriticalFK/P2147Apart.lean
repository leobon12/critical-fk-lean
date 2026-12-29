import CriticalFK.P2147Solid
import CriticalFK.P1514Late
import CriticalFK.P865Births
import CriticalFK.P1629Syntax

/-! P2147, part 3: two slices of one ring do not overlap (`slice_apart`, `central_apart`), one request for each negative jump (`bridge_once`); so the parts of a block are `Apart` (`Ctx.apart`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2147
open I01 P598 P1548 P1995
open K13 (Data Visit)
open P2067 (CutAt RingCut JumpIs Alive TreeFine)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit} {u : MosaicMarks} {c : FiniteChartCode} (C : Ctx y ω D V u c)

theorem cut_pos {m : MosaicMarks} {t : MosaicTime} {e : Cut} (h : ReadsCut m t e) : mosaicTime m t = e.pos := by
  cases t <;> cases e <;> first | exact h.elim | rfl | exact h.2.2

theorem kid_inj {a a' : S12.Address} {m m' : ℕ} (h : P598.kid a m = P598.kid a' m') : a = a' ∧ m = m' := P1629.child_inj (by rw [← kid_eq, ← kid_eq]; exact h)

include C

theorem Ctx.sit : ∀ᶠ j in atTop, P1514.Sit (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests c.key.requests) u :=
  P1514.sit_ev ⟨C.fit.sam.fine.base,C.fit.sam.fine.good,C.typ.quiet,C.legal⟩

/-- Two requests for one jump have the same step. -/
theorem Ctx.same_step {i j : ℕ} {r r' : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hj : (mosaicRequests c.key.requests)[j]? = some r') {a : S12.Address} {m : ℕ} {k k' : Fin 2} {τ τ' : ℝ≥0}
    (ha : TreeName (surfaceInput y ω) r.address a) (ha' : TreeName (surfaceInput y ω) r'.address a) (h : r.isJump = true) (h' : r'.isJump = true)
    (hJ : JumpIs (surfaceInput y ω) (mosaicRequests c.key.requests) u i r.address a m k τ) (hJ' : JumpIs (surfaceInput y ω) (mosaicRequests c.key.requests) u j r'.address a m k' τ') :
    r.address = r'.address ∧ ∀ᶠ N in atTop, P865.firstAt (y.primary.finite N ω) (y.primary.scale N) u (mosaicRequests c.key.requests) i = P865.firstAt (y.primary.finite N ω) (y.primary.scale N) u (mosaicRequests c.key.requests) j := by
  have g := C.fit.sam.fine.base
  have hv := (P2066.facts_of C.fit).tree.node a
  have ea := C.one_name hi hj ha ha'
  refine ⟨ea,?_⟩
  obtain ⟨b1,I,hI,hd,-⟩ := P2136.jump_step C.fit (C.follows ha) hJ
  obtain ⟨b2,I',hI',hd',-⟩ := P2136.jump_step C.fit (C.follows ha') hJ'
  obtain rfl := C.tree.once _ _ _ _ _ _ b1 b2
  filter_upwards [hd,hd',P1374.At.same g hv hI hI',C.real] with N h1 h2 h3 h4
  have F := P865.fine_of h4.1
  have e1 := (P865.jump_step hi h (F.valid i r hi)).1
  have e2 := (P865.jump_step hj h' (F.valid j r' hj)).1
  have e3 := Option.some.inj (e1.symm.trans h1)
  have e4 := Option.some.inj (e2.symm.trans h2)
  rw [e3,e4,h3]

/-- **One request for each negative jump.** -/
theorem Ctx.bridge_once {i j : ℕ} {a : S12.Address} {m : ℕ} (hP : Proper (surfaceInput y ω) (.bridge a m)) (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i (.bridge a m))
    (hS : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j (.bridge a m)) : i = j := by
  obtain ⟨k,τ,_,hb,-⟩ := hP
  obtain ⟨r,h1,h2,h3,h4⟩ := C.jump_read hb hR (.inl rfl)
  obtain ⟨r',h1',h2',h3',h4'⟩ := C.jump_read hb hS (.inl rfl)
  obtain ⟨ea,h⟩ := C.same_step h1 h1' h2 h2' h3 h3' h4 h4'
  obtain ⟨A,ε,q1,-⟩ := hR
  obtain ⟨A',ε',q1',-⟩ := hS
  cases h1.symm.trans q1
  cases h1'.symm.trans q1'
  obtain rfl : A = A' := ea
  obtain ⟨S,J,⟨_,_,-,hch⟩,-,hJ,-⟩ := C.norm.chains A ⟨_,List.mem_of_getElem? q1,(fun h => by obtain ⟨_,_,h⟩ := h; cases h),.refl⟩
  obtain ⟨N,n1,n2⟩ := (h.and C.real).exists
  exact (P865.first_inj (P865.fine_of n2.1) hch).1 (hJ i ε q1) (hJ j ε' q1') n1

/-- **Two slices of one ring do not overlap.** -/
theorem Ctx.slice_apart {i j : ℕ} (hij : i ≠ j) {a : S12.Address} {m : ℕ} {e f e' f' : Cut} (hP : Proper (surfaceInput y ω) (.slice a m e f)) (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i (.slice a m e f))
    (hS : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j (.slice a m e' f')) : f.pos ≤ e'.pos ∨ f'.pos ≤ e.pos := by
  obtain ⟨⟨k,τ,_,hb,-⟩,-⟩ := hP
  obtain ⟨r,h1,h2,h3,h4⟩ := C.jump_read hb hR (.inr ⟨_,_,rfl⟩)
  obtain ⟨r',h1',h2',h3',h4'⟩ := C.jump_read hb hS (.inr ⟨_,_,rfl⟩)
  obtain ⟨ea,h⟩ := C.same_step h1 h1' h2 h2' h3 h3' h4 h4'
  obtain ⟨A,ε,t,s,q1,-,-,q2,q3⟩ := hR
  obtain ⟨A',ε',t',s',q1',-,-,q2',q3'⟩ := hS
  cases h1.symm.trans q1
  cases h1'.symm.trans q1'
  obtain ⟨N,n1,n2,n3⟩ := (h.and (C.real.and C.sit)).exists
  have F : P865.Fine (y.primary.finite N ω) (y.primary.scale N) (mosaicRequests c.key.requests) u := P865.fine_of n2.1
  rw [P865.firstAt_eq q1,P865.firstAt_eq q1'] at n1
  have sep := F.separate i _ j _ q1 q1' hij
  have l1 : (readMosaicPiece (y.primary.finite N ω) (y.primary.scale N) (mosaicRequests c.key.requests) u i (.chunk A ε t s)).last = (readMosaicPiece (y.primary.finite N ω) (y.primary.scale N) (mosaicRequests c.key.requests) u i (.chunk A ε t s)).first + 1 := by
    obtain ⟨_,_,_,_,_,-,-,-,-,l,-⟩ := P865.ring_read (r := .chunk A ε t s) rfl (F.valid i _ q1); exact l
  have l2 : (readMosaicPiece (y.primary.finite N ω) (y.primary.scale N) (mosaicRequests c.key.requests) u j (.chunk A' ε' t' s')).last = (readMosaicPiece (y.primary.finite N ω) (y.primary.scale N) (mosaicRequests c.key.requests) u j (.chunk A' ε' t' s')).first + 1 := by
    obtain ⟨_,_,_,_,_,-,-,-,-,l,-⟩ := P865.ring_read (r := .chunk A' ε' t' s') rfl (F.valid j _ q1'); exact l
  unfold MosaicPiece.Separate at sep
  rw [P865.request_eq,P865.request_eq] at sep
  have k1 := (P1514.ring_iff n3 q1 q1' rfl rfl ea n1)
  have k2 := (P1514.ring_iff n3 q1' q1 rfl rfl ea.symm n1.symm)
  rcases sep ea with h | h | ⟨-,-,-,h | h⟩
  · omega
  · omega
  · left; rw [← cut_pos q3, ← cut_pos q2']; exact k1.1 h
  · right; rw [← cut_pos q3', ← cut_pos q2]; exact k2.1 h

/-- **Two slices of the central ring do not overlap.** -/
theorem Ctx.central_apart {i j : ℕ} (hij : i ≠ j) {e f e' f' : Cut} (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i (.central e f))
    (hS : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j (.central e' f')) : f.pos ≤ e'.pos ∨ f'.pos ≤ e.pos := by
  obtain ⟨t,s,q1,q2,q3⟩ := hR
  obtain ⟨t',s',q1',q2',q3'⟩ := hS
  obtain ⟨N,n2,n3⟩ := (C.real.and C.sit).exists
  have sep := (P865.fine_of n2.1).separate i _ j _ q1 q1' hij
  unfold MosaicPiece.Separate at sep
  rw [P865.request_eq,P865.request_eq] at sep
  rcases sep with h | h
  · left; rw [← cut_pos q3, ← cut_pos q2']; exact (P1514.central_iff n3 q1 q1').1 h
  · right; rw [← cut_pos q3', ← cut_pos q2]; exact (P1514.central_iff n3 q1' q1).1 h

/-- **Two parts of a block are apart.** -/
theorem Ctx.apart {i j : ℕ} (hij : i ≠ j) {P Q : Part} (hP : Proper (surfaceInput y ω) P) (hR : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P)
    (hQ : Proper (surfaceInput y ω) Q) (hS : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u j Q) : Apart (surfaceInput y ω) P Q := by
  refine ⟨C.works_apart hij hP hR hQ hS,C.works_apart hij.symm hQ hS hP hR,?_,?_⟩
  · rintro a m rfl rfl
    exact hij (C.bridge_once hP hR hS)
  · rintro b e f e' f' (⟨a,m,rfl,rfl⟩ | ⟨rfl,rfl⟩) (⟨a',m',rfl,h⟩ | ⟨rfl,h⟩)
    · obtain ⟨rfl,rfl⟩ := kid_inj h
      exact C.slice_apart hij hP hR hS
    · exact absurd h (kid_ne_nil _ _)
    · exact absurd h.symm (kid_ne_nil _ _)
    · exact C.central_apart hij hR hS

end CriticalFK.P2147
#print axioms CriticalFK.P2147.Ctx.apart
