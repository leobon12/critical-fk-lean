import CriticalFK.P2151Places
import CriticalFK.P2135
import CriticalFK.P2148
import CriticalFK.P2071Block

/-! P2147, part 1: at one good sample every request of a stable chart in normal form asks for a part of the input (`part_of`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2147
open I01 P598 P1548 P1995
open K13 (Data Visit)
open P2067 (CutAt RingCut JumpIs Alive TreeFine)

/-- What is used of a sample ω, its exploration D with visits V, the marks u and a chart c. -/
structure Ctx {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (ω : Ω) (D : Data) (V : S12.Address → Visit) (u : MosaicMarks) (c : FiniteChartCode) : Prop where
  fit : P1860.Fit y ω
  seen : P1867.Seen y.primary ω
  busy : ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)
  fine : P2148.Fine (surfaceInput y ω,D) V
  typ : P2071.Typical y (ω,u)
  real : P1824.Real y c (ω,u)
  fair : P1867.Fair u
  norm : P1629.NormalQ (mosaicRequests c.key.requests)

section stops
variable {v : SurfaceInput} {q : MosaicRequests} {u : MosaicMarks} {A b : S12.Address} {t : MosaicTime} {s : ℝ≥0}

theorem read_jump {j n : ℕ} {k : Fin 2} (h : JumpIs v q u j A b n k s) : ReadsJump v q u.2 A b j n := by
  obtain ⟨r,f,ε,h1,h2,h3,-,h4,-⟩ := h
  exact ⟨r,f,ε,h1,h2,h3,h4⟩

theorem jump_birth {j n : ℕ} {k : Fin 2} (h : JumpIs v q u j A b n k s) : BornAt v b n k s := by
  obtain ⟨r,f,ε,-,-,-,-,-,h⟩ := h; exact h

theorem from_cut (h : CutAt v q u A b true t s) (hm : t.Interior u) : ∃ e, ReadsFrom v q u A b t e ∧ e.At v b s := by
  cases t with
  | start => exact ⟨.start,trivial,h.2⟩
  | stop => exact h.elim
  | mark lo hi k => exact ⟨.mark k s,⟨rfl,hm.2.1,h.1.symm⟩,rfl,h.2.1,h.2.2⟩
  | beforeJump i => exact absurd h.1 (by simp)
  | afterJump i => obtain ⟨-,n,k,h⟩ := h; exact ⟨.jump n,read_jump h,k,jump_birth h⟩

theorem to_cut (h : CutAt v q u A b false t s) (hm : t.Interior u) : ∃ e, ReadsTo v q u A b t e ∧ e.At v b s := by
  cases t with
  | start => exact absurd h.1 (by simp)
  | stop => exact h.elim
  | mark lo hi k => exact ⟨.mark k s,⟨rfl,hm.2.1,h.1.symm⟩,rfl,h.2.1,h.2.2⟩
  | beforeJump i => obtain ⟨-,n,k,h⟩ := h; exact ⟨.jump n,read_jump h,k,jump_birth h⟩
  | afterJump i => exact absurd h.1 (by simp)

theorem cut_of {φ : ℝ} (h : RingCut u t φ) (hm : t.Interior u) : ∃ e, ReadsCut u t e ∧ e.Inner ∧ e.pos = φ := by
  cases t with
  | start => exact ⟨.start,trivial,trivial,(show φ = 0 from h).symm⟩
  | stop => exact ⟨.stop,trivial,trivial,(show φ = 1 from h).symm⟩
  | mark lo hi k => exact ⟨.mark k φ,⟨rfl,hm.2.1,h.1.symm⟩,h.2,rfl⟩
  | beforeJump i => exact h.elim
  | afterJump i => exact h.elim

end stops

section sample
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit} {u : MosaicMarks} {c : FiniteChartCode} (C : Ctx y ω D V u c)
include C

theorem Ctx.legal : P1311.Legal y.primary ω u c.key.requests := Eventually.mono C.real fun _ hj => hj.1.2.1
theorem Ctx.separate : ∀ᶠ j in atTop, (finiteMosaicPieces (y.primary.finite j ω) (y.primary.scale j) c.key.requests u).Pairwise MosaicPiece.Separate := Eventually.mono C.real fun _ hj => hj.1.2.2.1
theorem Ctx.tree : TreeFine (surfaceInput y ω) := C.fine.tree

/-- The caller of a request has a tree address. -/
theorem Ctx.name {i : ℕ} {q : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some q) : ∃ a, TreeName (surfaceInput y ω) q.address a := by
  obtain ⟨a,-,h⟩ := (P2066.request_names C.fit C.legal hi).1 q.address.length
  rw [List.take_length] at h
  exact ⟨a,h⟩

/-- **Every request asks for a part.** -/
theorem Ctx.part_of {i : ℕ} {q : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some q) :
    ∃ P, Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P ∧ Proper (surfaceInput y ω) P := by
  obtain ⟨a,ha⟩ := C.name hi
  obtain ⟨j,hj⟩ := (C.legal.at hi).exists
  have hp := C.norm.plain q (List.mem_of_getElem? hi)
  have pick : ∀ {f ε}, jumpOf q = some (f,ε) → ∃ n k τ d, Picks (surfaceInput y ω) a f ε (u.2[i]?.getD 0) n ∧ BornAt (surfaceInput y ω) a n k τ ∧ nodeAt (surfaceInput y ω) (P598.kid a n) = some d ∧ d.2.1 = f := by
    intro f ε hf
    obtain ⟨n,k,τ,r,f',ε',h1,-,h3,-,h4,h5⟩ := P2135.jump_request C.fit C.legal hi ha hf
    cases hi.symm.trans h1
    cases hf.symm.trans h3
    obtain ⟨σ,⟨k',d,-,h6,h7,-⟩,-⟩ := id h4
    exact ⟨n,k,τ,d,h4,h5,h6,h7⟩
  cases q with
  | fresh A => exact absurd rfl (hp A).1
  | face A ε => exact absurd rfl ((hp A).2 ε)
  | sweep A t t' =>
    obtain ⟨s,s',h1,h2,h3,p,h4,h5⟩ := P2135.sweep_shape C.fit C.legal C.separate C.typ.quiet hi ha
    obtain ⟨e,e1,e2⟩ := from_cut h1 hj.2.2.2.1.1
    obtain ⟨f,f1,f2⟩ := to_cut h2 hj.2.2.2.2.1.1
    exact ⟨.sweep a e f,⟨A,t,t',hi,ha,e1,f1⟩,s,s',p,h4,e2,f2,h3,h5⟩
  | terminal A t =>
    obtain ⟨s,h1,p,h4,h5⟩ := P2135.terminal_shape C.fit C.legal C.separate C.typ.quiet hi ha
    obtain ⟨e,e1,e2⟩ := from_cut h1 hj.2.2.2.1.1
    obtain ⟨p',h6,-,h7⟩ := C.tree.live a
    cases Option.some.inj (h4.symm.trans h6)
    exact ⟨.rest a e,⟨A,t,hi,ha,e1⟩,s,p,h4,e2,h5,h7⟩
  | bridge A ε =>
    obtain ⟨n,k,τ,d,h1,h2,h3,h4⟩ := pick rfl
    exact ⟨.bridge a n,⟨A,ε,hi,ha,h1⟩,k,τ,d,h2,h3,h4⟩
  | chunk A ε t t' =>
    obtain ⟨n,k,τ,d,h1,h2,h3,h4⟩ := pick rfl
    have hv := P2135.chunk_cuts hj
    obtain ⟨φ,ψ,g1,g2,g3⟩ := P2135.ring_cuts C.fair hv
    obtain ⟨e,e1,e2,rfl⟩ := cut_of g1 hv.1
    obtain ⟨f,f1,f2,rfl⟩ := cut_of g2 hv.2.1
    exact ⟨.slice a n e f,⟨A,ε,t,t',hi,ha,h1,e1,f1⟩,⟨k,τ,d,h2,h3,h4⟩,e2,f2,g3⟩
  | central t t' =>
    have hv := P2135.central_cuts hj
    obtain ⟨φ,ψ,g1,g2,g3⟩ := P2135.ring_cuts C.fair hv
    obtain ⟨e,e1,e2,rfl⟩ := cut_of g1 hv.1
    obtain ⟨f,f1,f2,rfl⟩ := cut_of g2 hv.2.1
    exact ⟨.central e f,⟨t,t',hi,e1,f1⟩,e2,f2,g3⟩

/-- The block asks for a family of parts. -/
theorem Ctx.parts {J : List ℕ} (hJ : ∀ i ∈ J, i < (mosaicRequests c.key.requests).length) :
    ∃ π, ReadsAll (surfaceInput y ω) c.key.requests u J π ∧ ∀ P ∈ π, Proper (surfaceInput y ω) P := by
  induction J with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons i J ih =>
    obtain ⟨π,h1,h2⟩ := ih fun j hj => hJ j (List.mem_cons_of_mem _ hj)
    obtain ⟨P,p1,p2⟩ := C.part_of (List.getElem?_eq_getElem (hJ i List.mem_cons_self))
    exact ⟨P :: π,.cons p1 h1,by simpa using ⟨p2,h2⟩⟩

end sample
end CriticalFK.P2147
