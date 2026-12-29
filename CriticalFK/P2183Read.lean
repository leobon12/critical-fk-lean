import CriticalFK.P2183Rows
import CriticalFK.P2151Places
import CriticalFK.P2148
import CriticalFK.P2079
import CriticalFK.P1996Locate
import CriticalFK.P2137Users
import CriticalFK.P2177Same
import CriticalFK.P2135

/-! P2183, part 3 (one good sample): every refined piece of a tidy block shows the part of the input which its request asks for: `ring_piece` (arcs, all fractions), `bridge_piece`, and `spots`: passages between two fractions, remaining cells, entries by rank. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2183
open I01 P598 P1548 P1995
open P1823 (isRing)
open P1481 (FaceLike)
open P1867 (cutAt panelAt)
open P1996 (span limitOf kindAt Spot Located EntriesAt cutTime)
open P2067 (ringPath)
open P2148 (tt)

/-- What is used of a sample ω with its explored input r, visits V and marks u. -/
structure Site {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (ω : Ω) (r : Full) (V : S12.Address → K13.Visit) (u : MosaicMarks) : Prop where
  input : surfaceInput y ω = r.1.1
  fit : P1860.Fit y ω
  seen : P1867.Seen y.primary ω
  busy : ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)
  fine : P2148.Fine (tt r) V
  good : P1311.Good y.primary ω
  bit : ∀ j, (y.primary.finite j ω).2.2.2 = false
  clean : ((y.primary.limit ω).tree,u) ∈ P1866.clean
  fair : P1867.Fair u

section sample
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {r : Full} {V : S12.Address → K13.Visit} {u : MosaicMarks} (S : Site y ω r V u)
  {c : FiniteChartCode} {b : Fin c.blocks} {J : List ℕ} (hT : Tidy c J) (hR : ∀ᶠ j in atTop, c.Realized (y.primary.finite j ω) (y.primary.scale j) u)

theorem Site.place (S : Site y ω r V u) : P2151.Good y ω r := ⟨S.input,S.fit,S.seen,S.busy,V,S.fine.good.tour⟩
theorem Site.quiet (S : Site y ω r V u) : P1160.Quiet (y.primary.limit ω) u := S.clean.2
theorem Site.toured (S : Site y ω r V u) : P2067.Toured (surfaceInput y ω) r.2 V := S.input ▸ S.fine.good.tour
include hR in
theorem Site.ready (S : Site y ω r V u) : P2079.Ready y c (ω,u) := ⟨S.fit,S.good,S.bit,S.quiet,hR,S.input ▸ S.fine.uniq⟩

include hT in
theorem request_at {k i : ℕ} (hk : J[k]? = some i) : P1823.pieceRequest c b k = (mosaicRequests c.key.requests)[i]? := by
  unfold P1823.pieceRequest; rw [group_read hT, hk]; rfl

include hT in
theorem whole_at {k i : ℕ} (hk : J[k]? = some i) : limitOf MosaicPiece.part y c b (ω,u) (.inr (k,0,1)) = pieceAt y c.key.requests (ω,u) i := by
  rw [P1996.limit_whole]
  unfold P701.wholePiece pieceAt blockPiece
  rw [group_read hT, hk]; rfl

include hT in
theorem cell_at {k i : ℕ} (hk : J[k]? = some i) {q : MosaicRequest} (hq : (mosaicRequests c.key.requests)[i]? = some q) (s t : ℚ) (j : ℕ) :
    P1996.refinedCell MosaicPiece.part c b (y.primary.finite j ω) (y.primary.scale j) u (.inr (k,s,t)) =
      (readMosaicPiece (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests c.key.requests) u i q).part s (min t 1) := by
  have : blockPiece c b (y.primary.finite j ω) (y.primary.scale j) u k = some (readMosaicPiece (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests c.key.requests) u i q) := by
    unfold blockPiece; rw [group_read hT, hk]; exact P1179.pieces_get hq
  simp [P1996.refinedCell, this]

/-- The part of an arc between two fractions. -/
def arcPart (r : Full) (d : S12.Address) (e f : Cut) (s t : ℚ) : Set ST1.Sphere :=
  if cutAt e.pos f.pos s < cutAt e.pos f.pos (min t 1) ∧ cutAt e.pos f.pos s < 1 then arc r d (cutAt e.pos f.pos s) (min (cutAt e.pos f.pos (min t 1)) 1) else ∅

include S hT hR in
/-- **Arcs of rings**, at all fractions. -/
theorem ring_piece {k i : ℕ} (hk : J[k]? = some i) {P : Part} (hP : Reads r.1.1 (mosaicRequests c.key.requests) u i P) {d : S12.Address} {e f : Cut} (hA : ArcOf P d e f) (s t : ℚ) :
    limitOf MosaicPiece.part y c b (ω,u) (.inr (k,s,t)) = arcPart r d e f s t ∧ 0 ≤ e.pos ∧ e.pos < f.pos ∧ f.pos ≤ 1 := by
  have hl : P1311.Legal y.primary ω u c.key.requests := hR.mono fun j hj => hj.1.2.1
  have T := S.toured
  have ea : ∀ φ ψ, arc r d φ ψ = ringPath (surfaceInput y ω) r.2 V d '' Icc φ ψ := fun φ ψ => by rw [S.input]; exact P2148.arc_eq S.fine.good d φ ψ
  unfold arcPart
  simp only [ea]
  rcases hA with ⟨a,m,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨A,ε,T₁,U₁,hq,h2,h3,h4,h5⟩ := hP
    rw [← S.input] at h2 h3
    have hv := hl.at hq
    have hF : FaceLike (.chunk A ε T₁ U₁) A ε := .inr ⟨T₁,U₁,rfl⟩
    obtain ⟨ρ,H,-⟩ := P2137.picked_run (h := c.key.requests) (i := i) (u := u) S.fit S.seen (P2137.ready S.fit T) hF (by exact_mod_cast P2151.picks_pos S.fit S.busy h3) h2 h3
    have hout := P1867.outer_ends hl hq hF
    obtain ⟨j,hj,hcj⟩ := (hv.and hR).exists
    obtain ⟨-,-,i3,i4,i6,i8⟩ := P2135.chunk_cuts hj
    have i1 := (P2135.chunk_cuts hj).1
    have i2 := (P2135.chunk_cuts hj).2.1
    have i5 : 0 ≤ mosaicTime u T₁ := (P1514.cuts_nonneg (.inl rfl) hj).1
    rw [← P2177.cut_pos h4, ← P2177.cut_pos h5]
    refine ⟨?_,i5,i8,i6⟩
    unfold limitOf
    refine P2137.part_set S.fit S.seen T i5 i8.le (H.part (start := fun j => (readMosaicPiece (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests c.key.requests) u i (.chunk A ε T₁ U₁)).outerStart)
      (stop := fun j => (readMosaicPiece (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests c.key.requests) u i (.chunk A ε T₁ U₁)).outerStop) i5 i8
      (P1867.fair_cut S.fair hq rfl hcj i1 i2 i3 i4 i5 i6 i8) (hout.mono fun j hj => hj.1) (hout.mono fun j hj => hj.2) (.of_forall fun j => ?_))
    rw [cell_at hT hk hq]
    have e : (readMosaicPiece (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests c.key.requests) u i (.chunk A ε T₁ U₁)).request = .chunk A ε T₁ U₁ := P562.readMosaicPiece_request ..
    simp [MosaicPiece.part, e]
  · obtain ⟨T₁,U₁,hq,h4,h5⟩ := hP
    have hv := hl.at hq
    obtain ⟨H,hblue⟩ := P2137.central_run S.seen
    obtain ⟨j,hj,hcj⟩ := (hv.and hR).exists
    obtain ⟨i1,i2,i3,i4,i6,i8⟩ := P2135.central_cuts hj
    have i5 : 0 ≤ mosaicTime u T₁ := (P1514.cuts_nonneg (.inr ⟨T₁,U₁,rfl⟩) hj).1
    rw [← P2177.cut_pos h4, ← P2177.cut_pos h5]
    refine ⟨?_,i5,i8,i6⟩
    unfold limitOf
    refine P2137.part_set S.fit S.seen T i5 i8.le (H.part (start := fun j => ⌊(palmBlue (y.primary.finite j ω) : ℝ) * mosaicTime u T₁⌋₊) (stop := fun j => ⌊(palmBlue (y.primary.finite j ω) : ℝ) * mosaicTime u U₁⌋₊)
      i5 i8 (P1867.fair_cut S.fair hq rfl hcj i1 i2 i3 i4 i5 i6 i8) (hblue.mono fun j hj => by rw [hj]) (hblue.mono fun j hj => by rw [hj]) (.of_forall fun j => ?_))
    rw [cell_at hT hk hq]; rfl

/-- The place of a jump is one point. -/
theorem tip_single (S : P1860.Fit y ω) {h i : ℕ} {A a : S12.Address} {ε : ℚ} (hr : (mosaicRequests h)[i]? = some (.bridge A ε)) (hf : P873.Follows y.primary ω A a) {n : ℕ} {k : Fin 2} {τ : ℝ≥0}
    (hJ : P2067.JumpIs (surfaceInput y ω) (mosaicRequests h) u i A a n k τ) : ∃ w, P2067.tip (surfaceInput y ω) a τ = {w} := by
  have F := P2066.facts_of S
  have hv := F.tree.node a
  obtain ⟨hb,I,hI,-,h2⟩ := P2136.jump_step S hf hJ
  have h0 := (F.jump_of hb).1
  refine (P2078.point_limit S (A := fun j => (readMosaicPiece (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u i (.bridge A ε)).cell) ⟨_,I,τ,hv,rfl,(P1160.node_good S.sam.fine.good hv).last τ h0,h0,hI,?_⟩).2
  filter_upwards [hf, h2 _ _ _ hr rfl] with j r1 ⟨e,r2,r3⟩
  obtain ⟨z,hz⟩ := P2136.state_at r2
  refine ⟨z,hz,?_⟩
  simp only [MosaicPiece.cell, readMosaicPiece, MosaicRequest.address, r3, P873.state_same r1, hz, Option.map_some, Option.getD_some]

include S in
/-- **A negative jump** shows one point. -/
theorem bridge_piece {h i : ℕ} {a : S12.Address} {m : ℕ} (hP : Proper r.1.1 (.bridge a m)) (hQ : Reads r.1.1 (mosaicRequests h) u i (.bridge a m)) :
    pieceAt y h (ω,u) i = body r (.bridge a m) := by
  obtain ⟨k,τ,_,hb,-⟩ := hP
  obtain ⟨A,ε,q1,q2,q3⟩ := hQ
  have hj : P2067.JumpIs r.1.1 (mosaicRequests h) u i A a m k τ := by
    rw [← S.input] at q3 hb ⊢
    exact P2151.jump_is S.fit S.busy ⟨_,_,_,q1,rfl,rfl,q3⟩ hb
  have e := ((P2136.at_sample S.fit).2 h u i _ q1 a (by rw [S.input]; exact q2)).1 rfl (fun _ _ => Classical.choice ⟨pt 0⟩) _ ⟨m,k,τ,by rw [S.input]; exact hj,rfl⟩
  obtain ⟨w,hw⟩ : ∃ w, P2067.tip r.1.1 a τ = {w} := by
    have hj' := hj
    rw [← S.input] at hj' ⊢
    exact tip_single S.fit q1 (P2136.follows_of S.fit A a (by rw [S.input]; exact q2)) hj'
  obtain ⟨t0,t1⟩ := P2148.born_alive hb
  rw [P2148.bridge_body S.fine.tree hb,e,S.input]
  have hp : turn r.1.1 a τ = _ := P2148.turn_point S.fine t0 t1
  rw [hp]
  have : P2148.point (tt r) V a τ ∈ P2067.tip r.1.1 a τ := mem_iInter₂.2 fun s hs => P1996.trunk_span a s τ (P2148.point_trunk S.fine hs t1 (le_of_lt hs) le_rfl)
  rw [hw] at this ⊢
  rw [mem_singleton_iff.1 this]

/-- The spot k is the passage or the remaining cell of the part P. -/
def Stands (v : SurfaceInput) (l : Spot) : Part → Prop
  | .sweep a e f => ∀ s t, e.At v a s → f.At v a t → l = (a,s,t)
  | .rest a e => ∀ s, e.At v a s → l.1 = a ∧ l.2.1 = s
  | _ => True

include S hT hR in
/-- **Passages, remaining cells and entries**: the spots of the block are those of its parts. -/
theorem spots {π : List Part} (hQ : ReadsAll r.1.1 c.key.requests u J π) (hp : ∀ P ∈ π, Proper r.1.1 P) : ∃ l : ℕ → Spot, EntriesAt y c b (ω,u) l ∧
    (∀ k : ℕ, ∀ P, π[k]? = some P → Stands r.1.1 (l k) P) ∧ ∀ k : ℕ, ∀ a e f, π[k]? = some (.sweep a e f) → ∀ s t : ℚ, max s 0 < min t 1 →
      limitOf MosaicPiece.part y c b (ω,u) (.inr (k,s,t)) = span r.1.1 (l k).1 (cutTime (l k).2.1 (l k).2.2 s) (cutTime (l k).2.1 (l k).2.2 (min t 1)) := by
  have R := S.ready hR
  obtain ⟨l,L⟩ := P1996.located_of (z := (ω,u)) S.fit.sam.fine.base S.fit.sam.fine.good S.quiet (fun _ _ hv => P1472.generic_free S.clean.1 hv) hR b
  have req : ∀ {k : ℕ} {P : Part}, π[k]? = some P → ∃ i, J[k]? = some i ∧ Reads r.1.1 (mosaicRequests c.key.requests) u i P ∧ Proper r.1.1 P := fun {k P} hk => by
    obtain ⟨h1,rfl⟩ := List.getElem?_eq_some_iff.1 hk
    have h2 : k < J.length := by rw [hQ.length_eq]; exact h1
    exact ⟨J[k],List.getElem?_eq_getElem h2,(List.forall₂_iff_get.1 hQ).2 k h2 h1,hp _ (List.getElem_mem h1)⟩
  have kind : ∀ {k i : ℕ} {q : MosaicRequest}, J[k]? = some i → (mosaicRequests c.key.requests)[i]? = some q → kindAt c b k = some (requestKind q) := fun h1 h2 => by
    unfold kindAt; rw [request_at hT h1, h2]; rfl
  have sweeps : ∀ {k a e f}, π[k]? = some (.sweep a e f) → kindAt c b k = some 1 := fun hk => by
    obtain ⟨i,h1,⟨A,t,t',h2,-⟩,-⟩ := req hk; exact kind h1 h2
  have cuts : ∀ {k : ℕ}, kindAt c b k = some 1 → ∀ s t : ℚ, max s 0 < min t 1 →
      limitOf MosaicPiece.part y c b (ω,u) (.inr (k,s,t)) = span r.1.1 (l k).1 (cutTime (l k).2.1 (l k).2.2 s) (cutTime (l k).2.1 (l k).2.2 (min t 1)) := fun {k} hk s t hst => by
    rw [← S.input]
    exact (P2078.limits_of S.fit _ _ _ _).1 ((L.sweep k hk).2 s t hst)
  refine ⟨l,P2079.entries R L,fun k P hk => ?_,fun k a e f hk => cuts (sweeps hk)⟩
  obtain ⟨i,h1,h2,h3⟩ := req hk
  cases P with
  | bridge | slice | central => trivial
  | sweep a e f =>
    intro s t hs ht
    have hk1 := sweeps hk
    obtain ⟨s₁,t₁,p,g1,g2,g3,g4,g5⟩ := id h3
    obtain rfl := P2148.at_only S.fine.tree g2 hs
    obtain rfl := P2148.at_only S.fine.tree g3 ht
    have hl := (L.sweep k hk1).1
    rw [S.input] at hl
    refine S.fine.uniq.span (l k) (a,s₁,t₁) hl ⟨p,g1,g4,g5⟩ ?_
    have e1 := cuts hk1 0 1 (by norm_num)
    rw [whole_at hT h1, P2151.place S.place h3 h2 (by simp)] at e1
    obtain ⟨-,-,hlt,-⟩ := hl
    have c0 : cutTime (l k).2.1 (l k).2.2 0 = (l k).2.1 := by simp [cutTime]
    have c1 : cutTime (l k).2.1 (l k).2.2 (min 1 1) = (l k).2.2 := by simp [cutTime, add_tsub_cancel_of_le hlt.le]
    rw [c0, c1] at e1
    exact e1.symm.trans (P2148.sweep_bulk S.fine.tree g2 g3)
  | rest a e =>
    intro s hs
    obtain ⟨A,t,q1,-⟩ := id h2
    have hk1 := kind h1 q1
    obtain ⟨s₁,p,g1,g2,g3,-⟩ := id h3
    obtain rfl := P2148.at_only S.fine.tree g2 hs
    obtain ⟨hl,-,hF⟩ := L.terminal k hk1
    rw [S.input] at hl
    refine S.fine.uniq.rest (l k) (a,s₁,0) hl ⟨p,g1,g3⟩ ?_
    have e1 : limitOf MosaicPiece.part y c b (ω,u) (.inr (k,0,1)) = _ := (P2078.limits_of S.fit _ _ _ 0).2 hF
    rw [whole_at hT h1, P2151.place S.place h3 h2 (by simp), S.input] at e1
    exact e1.symm.trans (P2148.rest_bulk S.fine.tree g2)

end sample
end CriticalFK.P2183
