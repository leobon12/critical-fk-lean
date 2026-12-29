import CriticalFK.P2151Adm
import CriticalFK.P2151Sep
import CriticalFK.P2151Places
import CriticalFK.P2069Assembly
import CriticalFK.P1860

/-! PLAN of P2151: settling (`P1548.Gap17`). Finished: places of parts (`P2151Places.place`), admissible from the layout (`P2151Adm.admissible_of`), `Separable` from `Normal` and `Free` for one block (`P2151Sep.separable_ae`),
`Names` from the layout (`names_of`). The six pieces below are independent of each other. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2151
open I01 P873 P865 P1995 P598
open P1548 (Late Line Tiles Tidy Full Part Stop Cut Fits Tiling Pairs Reads ReadsAll Airy Stands)
open K13 (IsExploration jointInput)
open P1302 (callers childStep)
open P1598 (rq pc)

/-- What every list which cuts the input into a tiling has, for almost all marks. -/
def OnTiles (Φ : ∀ (Ω : Type) [MeasurableSpace Ω], RawSurfaceData Ω → Ω → Full → MosaicMarks → ℕ → List ℕ → List Part → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ q, IsExploration q (inputLaw y) →
    Pairs y q fun ω r => ∀ᵐ u ∂mosaicMarkLaw, ∀ (h : ℕ) (J : List ℕ) (π : List Part), Line h J → Fits r π → Tiles r h u J π → Φ Ω y ω r u h J π

/-- A code which has nothing but its list. -/
def blank (h : ℕ) : FiniteChartCode := ⟨⟨h,[]⟩,[],[],[],[]⟩

/-- First half of `P1983.Lay`: pieces and names exist. The fields have the names of `P1983.Lay`. -/
structure Born (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (y : PalmSample) : Prop where
  valid : ∀ i r, (rq c)[i]? = some r → (pc c y P m i r).Valid P (rq c) m
  live : ∀ a ∈ callers c, Live y a
  blue : 0 < palmBlue y
  nil : [] ∈ callers c
  red : [0] ∈ callers c
  term : ∀ a ∈ callers c, ∃ (j : ℕ) (t : MosaicTime), (rq c)[j]? = some (.terminal a t)
  kid : ∀ a s, child a s ∈ callers c → ∃ i r, (rq c)[i]? = some r ∧ r.isJump = true ∧ r.address = a ∧ childStep y (child a s) = some (pc c y P m i r).first
  inj : ∀ a s s', child a s ∈ callers c → child a s' ∈ callers c → childStep y (child a s) = childStep y (child a s') → s = s'
  closed : ∀ i r, (rq c)[i]? = some r → r.isJump = true → ∃ s, child r.address s ∈ callers c ∧ childStep y (child r.address s) = some (pc c y P m i r).first

/-- Second half of `P1983.Lay`: the order of the pieces. -/
structure Placed (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (y : PalmSample) : Prop where
  sep : ∀ i r j s, (rq c)[i]? = some r → (rq c)[j]? = some s → i ≠ j → (pc c y P m i r).Separate (pc c y P m j s)
  once : ∀ i r j s, (rq c)[i]? = some r → (rq c)[j]? = some s → i ≠ j → r.isJump = true → s.isJump = true → r.address = s.address →
    (pc c y P m i r).first = (pc c y P m j s).first → isRing r = true ∧ isRing s = true
  nogap : P1300.NoGap (finiteMosaicPieces y P c.key.requests m)
  ring : ∀ i r, (rq c)[i]? = some r → isRing r = true → ∀ e, (mosaicTrace y r.address)[(pc c y P m i r).first]? = some e →
    ∀ s runs, e.step = .face s runs → ∀ o < runs.length, ∃ j r', (rq c)[j]? = some r' ∧ isRing r' = true ∧ r'.address = r.address ∧
      (pc c y P m j r').first = (pc c y P m i r).first ∧ (pc c y P m j r').outerStart ≤ o ∧ o < (pc c y P m j r').outerStop
  central : ∀ o < palmBlue y, ∃ j t u, (rq c)[j]? = some (.central t u) ∧ (pc c y P m j (.central t u)).outerStart ≤ o ∧ o < (pc c y P m j (.central t u)).outerStop

theorem lay_of {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {y : PalmSample} (B : Born c P m y) (Q : Placed c P m y) : P1983.Lay c P m y :=
  ⟨B.valid,Q.sep,B.live,B.blue,B.nil,B.red,B.term,B.kid,B.inj,B.closed,Q.once,Q.nogap,Q.ring,Q.central⟩

/-- **Pieces and names.** From some size on every request of a tiling finds its piece, and the callers of the list are the disks which are cut off.
Idea: only finitely many requests, so clause by clause. `nil`, `red`: the clocks of both roots have births (`P2110.busy_ae`), `Tiling.births` gives a part with its home there. `term`: `Tiles.normal.chains` (`Served`). `kid`: a caller child A s of the list has a tree address below' (kid a i) c, so by
`Tiling.jumps` a request reads the jump of a to i; `Tiles.names` gives it the address A; `P2136.jump_limit`, `P2136.follows_of` say that both steps are the same late. `closed`: the child behind a jump has births, a part covers them, its home lies below the child (`Tiling.apart` excludes that the jump was
swept over by a caller above), so a name occurs. `inj`: `Tiles.names`. `valid`: `Stop.At` gives times inside of the life (`P2136.cut_stop`, `P2136.at_sample`, `P2136.state_ev`); s < t gives first < last; a slice of positive length has an outer slot (`P1926.floor_ne`-type facts, `P1755`, `P1926`: ring lengths
tend to infinity). `live`: `S48.FanTheorem`, positive filling as in `P2112.Pair.live`. Cutoffs are positive: `P2151.picks_pos`. -/
def Gap1 : Prop := OnTiles fun _ _ y ω _ u h _ _ => ∀ᶠ j in atTop, Born (blank h) (y.primary.scale j) u (y.primary.finite j ω)

/-- **Order.** From some size on the pieces of a tiling follow each other without gaps and overlaps.
Idea: `sep`, `once` from `Tiling.apart`: two passages of one caller have disjoint open time intervals, so with the limits of the steps (`P2136.jump_limit`, `P2136.jump_step`, `P2136.cut_stop`) last ≤ first; a common end is the same mark (`Tiling.marks`) or the same jump, where the finite steps are EQUAL, not only close
(a passage ends at the step of the jump and starts one step behind it). `nogap`, `ring`, `central` from `Tiles.normal`: in `Chained` and `Slices` the end of a piece is literally the begin of the next, so the numbers agree at every size; every slice of the ring lies in the family C, and the slices of C cover [0,1]
(`P1800Order.slices_rank`; pattern: `P1755.noGap_ev`, `P1755.linked_ev`, `P1926.closed_ev`). Different names of one jump (other cutoff): `Tiling.apart`, 4th clause. Existence of the pieces: only that of the steps is needed, prove it again from `P2136.jump_limit` or restrict to requests with `Reads`. -/
def Gap2 : Prop := OnTiles fun _ _ y ω _ u h _ _ => ∀ᶠ j in atTop, Placed (blank h) (y.primary.scale j) u (y.primary.finite j ω)

/-- **Air.** Every slice outside of the block has a point which the pieces of the block behind the ring leave free. Limits only, no finite map.
Idea: `P2151.place` gives pieceAt = `body` for passages, rests, arcs (the good pairs: `P2151.good_pairs`). For the slice P ∈ ρ `Tiling.loose` gives a point which the bulks behind the ring leave free; the bulks are closed (`P2071.rawAt_closed`), so a short piece of the arc around it is free too, and it is infinite
(the ring path is not constant on an interval). Move the point: a negative jump of J shows at most one point (`P2067Defs.tip`, `P2136.jump_limit`); an arc of J behind the ring belongs to another ring inside of it, and two loops meet in no point (`P2082Side.far_loop`, `P2082Side.unique`, `P2082Side.root_loop`);
arcs of J on the SAME ring do lie in `behind`: the ring is a simple loop and the arcs are apart (`Tiling.apart`, 4th clause), so they meet the slice in end points only. Pieces whose home is not behind b but which lie in `behind`: `Behind` and the nesting of cells (`P1996`, `P2135.tree_fine`). -/
def Gap3 : Prop := OnTiles fun _ _ y ω _ u h J _ => Airy y h J (ω,u)

/-- **Links.** A stable code whose list is in normal form has `P865.Links`.
Idea: at a late sample the slice number i has many inner slots (its inner length grows, `P1867.RingRun`), all on the boundary of the child behind it, which is a caller of the chart (`P1755.linked_ev`, `P1926.closed_ev`). Follow such a slot: it is consumed by a passage (a consumer: `P875`, `P965.Port`), stays in the
terminal, or it is cut off by a negative jump and lies on the boundary of the next child, again a caller. Only one or two slots per jump are lost, so for more slots than twice the number of requests one arrives at a consumer below the child. One common occurrence at ONE realization is enough: `P1629.common_all`, as in
the proof of `P1629.links_of` (`P1629.leaf_input` is the case of a terminal). Do NOT try it for every realization: a slice with one inner slot can be lost (`P865Plan.Gap6` has this fault). -/
def Gap4 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ᵐ z ∂y.primary.law.prod mosaicMarkLaw, ∀ (c : FiniteChartCode) (bound : ℕ),
  z ∈ stableChartEvent y.primary c bound → P1629.NormalQ (reqs c) → Names c → Links c

/-- **Free slots.** In a stable normal chart with the one block J, where J leaves air on the inner side of every other slice, every such slice has late an inner slot without a role which no piece of J uses.
Idea: `P1629.free_of` wants buffers and a leaf below every slice; here use the point y of `Airy`. Near y there are arbitrarily many inner slots of the slice (`P1685.piece_rank`, `P1685.piece_read`, `P1629.rank_ex`, `P2137Arc.labels_dense`: the inner numbers of a short piece of the ring tend to infinity). Only a bounded
number is `Taboo` (`P1685.taboo_bound`). A piece k of J which uses an inner slot has its home behind the ring, so its limit set lies in `behind` (`P2071Block`, `P1995.jumpAt`), and y is not in it: both are closed, so late the piece has no slot near y (`SpatialSetLimit` from `MosaicLimitsExist`, `P2071.avoid`).
Pieces on the outer side use outer slots of the ring only. -/
def Gap5 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ᵐ z ∂y.primary.law.prod mosaicMarkLaw, ∀ (c : FiniteChartCode) (bound : ℕ) (J : List ℕ),
  z ∈ stableChartEvent y.primary c bound → P1629.Normal c → c.blocks = 1 → c.groups = [J] → Airy y c.key.requests J z → ∀ᶠ j in atTop, P1629.Free c (y.primary.finite j z.1) (y.primary.scale j) z.2

/-- **Something is left.** The new parts of a tiling are not only jumps and arcs. Inputs only: no list, no marks, no finite map.
Idea: `Fits.room` gives an open O which the bulks of π miss. A small cell of the tree (address d, both signs of births) lies in O (`P1629.Room.disk`, `P1860.Fit.mesh`). The clock of d has infinitely many births (`P2110.busy_ae`), each is covered by a part of π ++ ρ (`Tiling.births`). A jump or an arc covers only finitely
many of them (each has one home and one child). A passage or a rest P of π which covers a birth of d works on d or on a caller above d at the birth behind which d lies, or its home lies below d; in all cases its bulk contains points of the cell of d (`P1996.span`, `P598.rest`, `P2135.tree_fine`), against `room`.
So a passage or a rest of ρ covers one. The same fact gives ρ ≠ [] for `P1548.Gap16`. -/
def Gap6 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (y : RawSurfaceData Ω), IsSurface .free y → ∀ q, IsExploration q (inputLaw y) →
  ∃ B : Set Full, (∀ᵐ r ∂jointInput y q, r ∈ B) ∧ ∀ r ∈ B, ∀ π ρ, Fits r π → Tiling r π ρ → ∃ P ∈ ρ, (∃ a e f, P = .sweep a e f) ∨ ∃ a e, P = .rest a e

/-! ### Assembly -/

theorem scale_of {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : P965.Extraction p) : Tendsto p.scale atTop atTop := by
  rcases hp with h | ⟨n,h⟩
  · exact h.1
  · exact P1629.unit_scale h

/-- Behind every jump of a layout there is a caller: `FilledAt`. -/
theorem filled_of {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {y : PalmSample} (L : P1983.Lay c P m y) : FilledAt y P (reqs c) m := by
  intro i r hi hr
  obtain ⟨s,hs,h1⟩ := L.closed i r hi hr
  obtain ⟨d,hd⟩ := L.caller hs
  obtain ⟨l,e,h2,h3,h4⟩ := P1597.childStep_child hd
  cases h1.symm.trans h2
  obtain ⟨n,t,ht⟩ := L.term _ hs
  refine ⟨s,d,e,⟨_,List.mem_of_getElem? ht,(by rintro ⟨_,_,h⟩; cases h),.refl⟩,hd,?_,h4⟩
  have : firstAt y P m (reqs c) i = (pc c y P m i r).first := by
    unfold firstAt P865.pieceAt
    rw [hi]; rfl
  rw [this]
  exact h3

/-- What is outside of the block and has a clock. -/
theorem reservoir_of {r : Full} {h : ℕ} {u : MosaicMarks} {J : List ℕ} {ρ : List Part} {J' : List ℕ} (hp : (J ++ J').Perm (List.range (mosaicRequests h).length)) (hr : ReadsAll r.1.1 h u J' ρ)
    (hρ : ∃ P ∈ ρ, (∃ a e f, P = Part.sweep a e f) ∨ ∃ a e, P = Part.rest a e) :
    ∃ i q, (mosaicRequests h)[i]? = some q ∧ i ∉ J ∧ (q.isSweep = true ∨ retainedTerminal h i = true) := by
  obtain ⟨P,hP,hk⟩ := hρ
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.1 hP
  obtain ⟨l1,h1⟩ := List.getElem?_eq_some_iff.1 hn
  have l2 : n < J'.length := by rw [hr.length_eq]; exact l1
  have hR := (List.forall₂_iff_get.1 hr).2 n l2 l1
  simp only [List.get_eq_getElem, h1] at hR
  have hd : J'[n] ∉ J := fun hc => (List.nodup_append.1 (hp.nodup_iff.2 List.nodup_range)).2.2 _ hc _ (List.getElem_mem l2) rfl
  rcases hk with ⟨a,e,f,rfl⟩ | ⟨a,e,rfl⟩
  · obtain ⟨A,t,t',h2,-⟩ := hR
    exact ⟨_,_,h2,hd,.inl rfl⟩
  · obtain ⟨A,t,h2,-⟩ := hR
    exact ⟨_,_,h2,hd,.inr (by simp [retainedTerminal, h2])⟩

/-- **`P1548.Gap17` from the six pieces.** -/
theorem Gap17_plan (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hE : CriticalFK.I01.PrimaryExtractionExists) (hm : CriticalFK.I01.MosaicLimitsExist) (g1 : CriticalFK.P2151.Gap1) (g2 : CriticalFK.P2151.Gap2) (g3 : CriticalFK.P2151.Gap3) (g4 : CriticalFK.P2151.Gap4)
    (g5 : CriticalFK.P2151.Gap5) (g6 : CriticalFK.P2151.Gap6) : CriticalFK.P1548.Gap17 := by
  intro Ω _ _ y hy q hq
  have sf := P599.marks_sfinite
  obtain ⟨hp,hl⟩ := P1821.parts hy
  obtain ⟨A1,B1,a1,b1,k1⟩ := g1 Ω y hy q hq
  obtain ⟨A2,B2,a2,b2,k2⟩ := g2 Ω y hy q hq
  obtain ⟨A3,B3,a3,b3,k3⟩ := g3 Ω y hy q hq
  obtain ⟨B6,b6,k6⟩ := g6 Ω y hy q hq
  have a4 := Measure.ae_ae_of_ae_prod (g4 Ω y hy)
  have a5 := Measure.ae_ae_of_ae_prod (g5 Ω y hy)
  have a7 := Measure.ae_ae_of_ae_prod (P2069.typical_ae hT hF hy)
  have a8 := separable_ae hT hF hE hm hp hl
  let A : Set Ω := {ω | ω ∈ A1 ∧ ω ∈ A2 ∧ ω ∈ A3 ∧ Tendsto y.primary.scale atTop atTop ∧
    ∀ᵐ u ∂mosaicMarkLaw, (∀ (c : FiniteChartCode) (bound : ℕ), (ω,u) ∈ stableChartEvent y.primary c bound → P1629.NormalQ (reqs c) → Names c → Links c) ∧
      (∀ (c : FiniteChartCode) (bound : ℕ) (J : List ℕ), (ω,u) ∈ stableChartEvent y.primary c bound → P1629.Normal c → c.blocks = 1 → c.groups = [J] → Airy y c.key.requests J (ω,u) →
        ∀ᶠ j in atTop, P1629.Free c (y.primary.finite j ω) (y.primary.scale j) u) ∧ P2069.Typical y (ω,u) ∧
      ∀ c bound, (ω,u) ∈ stableChartEvent y.primary c bound → P1629.Normal c → c.blocks = 1 → (∀ g ∈ c.groups, g.Nodup) → (∀ᶠ j in atTop, P1629.Free c (y.primary.finite j ω) (y.primary.scale j) u) → c.Separable}
  refine ⟨A,{r | r ∈ B1 ∧ r ∈ B2 ∧ r ∈ B3 ∧ r ∈ B6},?_,?_,?_⟩
  · filter_upwards [a1,a2,a3,a4,a5,a7,a8] with ω h1 h2 h3 h4 h5 h7 h8
    refine ⟨h1,h2,h3,scale_of hp,?_⟩
    filter_upwards [h4,h5,h7,h8] with u e4 e5 e7 e8 using ⟨e4,e5,e7,e8⟩
  · filter_upwards [b1,b2,b3,b6] with r h1 h2 h3 h4 using ⟨h1,h2,h3,h4⟩
  rintro ω ⟨w1,w2,w3,ws,w4⟩ r ⟨r1,r2,r3,r6⟩ hω
  filter_upwards [k1 ω w1 r r1 hω,k2 ω w2 r r2 hω,k3 ω w3 r r3 hω,w4] with u u1 u2 u3 ⟨u4,u5,u7,u8⟩ h J π hJ hπ hT
  have L : ∀ᶠ j in atTop, P1983.Lay (blank h) (y.primary.scale j) u (y.primary.finite j ω) := by
    filter_upwards [u1 h J π hJ hπ hT,u2 h J π hJ hπ hT] with j i1 i2 using lay_of i1 i2
  have ad : eventuallyAdmissible y.primary ω h u := by
    filter_upwards [L,ws.eventually_gt_atTop 1] with j i1 i2
    exact admissible_of (c := blank h) i1 i2 hT.shape hT.normal.plain hT.free hT.late
  obtain ⟨c,rfl,c2,⟨bound,c3⟩,c4⟩ := P2069.code_of u7 ad [J]
  have hb : c.blocks = 1 := by
    obtain ⟨j,hj⟩ := c4.exists
    rw [← hj]; rfl
  have hn : Names c := by
    obtain ⟨j,i1,i2⟩ := (L.and (show ∀ᶠ j in atTop, (ω,u) ∈ finiteChartEvent y.primary c bound j from c3)).exists
    exact P1629.names_normal hT.normal ⟨_,_,_,i2.2,filled_of (c := blank c.key.requests) i1⟩
  have hN : P1629.Normal c := ⟨hT.normal,hn,u4 c bound c3 hT.normal hn⟩
  have air := u3 _ J π hJ hπ hT
  have hg : ∀ g ∈ c.groups, g.Nodup := by
    intro g hg
    rw [c2, List.mem_singleton] at hg
    exact hg ▸ hJ.imp fun h => h.1
  have hs := u8 c bound c3 hN hb hg (u5 c bound J c3 hN hb c2 air)
  obtain ⟨ρ,J',t1,t2,t3⟩ := hT.others
  obtain ⟨i,v,v1,v2,v3⟩ := reservoir_of t2 t3 (k6 r r6 π ρ hπ t1)
  exact ⟨⟨c,⟨0,by rw [hb]; exact one_pos⟩⟩,rfl,⟨hN,hb,c2,hJ⟩,⟨hs,⟨bound,c3⟩,i,v,v1,by simpa [c2] using v2,v3⟩,air⟩

end CriticalFK.P2151
#print axioms CriticalFK.P2151.Gap17_plan
