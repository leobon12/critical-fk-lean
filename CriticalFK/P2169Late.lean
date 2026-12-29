import CriticalFK.P2169Tree

/-! P2169, part 2: the finite maps at one good sample. A request which asks for a jump finds its step from some size on (`jump_ev`), and a named child of this jump leaves its caller at the same step (`kid_ev`);
all callers are there and have a positive perimeter (`live_ev`); births of different children are different steps (`inj_ev`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2169
open I01 P873 P865 P1995 P598 P1548
open P1302 (callers childStep)
open P2151 (blank)
open P1598 (rq pc pc_request)
open P1153 (path G T)
open P2036 (nd)
open P1374 (At)
open P2067 (JumpIs CutAt)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {h : ℕ} {u : MosaicMarks} {Λ : List Part}

/-- Every caller has births. -/
theorem births_all (S : P1860.Fit y ω) (hB : ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)) (d : S12.Address) : ∃ i k τ, BornAt (surfaceInput y ω) d i k τ := by
  have F := P2066.facts_of S
  have := hB d
  unfold P2110.Busy P1160.val at this
  rw [show (y.primary.limit ω).tree d = _ from F.tree.node d] at this
  obtain ⟨⟨τ,-,hτ⟩,-⟩ := this 0
  have h0 : G (path (nd (surfaceInput y ω) d)) τ ≠ 0 := ne_of_gt hτ
  obtain ⟨n,hn⟩ := F.tree.jump d τ h0
  obtain ⟨k,hk⟩ := F.born_of h0 hn
  exact ⟨n,k,τ,hk⟩

/-- A named child leaves its caller at a step which belongs to its birth. -/
theorem birth_ev (S : P1860.Fit y ω) {A a : S12.Address} {s i : ℕ} (hA : TreeName (surfaceInput y ω) A a) (hs : TreeName (surfaceInput y ω) (child A s) (P598.kid a i)) :
    ∃ I τ k, BornAt (surfaceInput y ω) a i k τ ∧ At y.primary ω a (nd (surfaceInput y ω) a) I τ ∧ ∀ᶠ j in atTop, childStep (y.primary.finite j ω) (child A s) = some (I j) := by
  obtain ⟨I,τ,n,L,e,H⟩ := P2110.birth_often S (P2136.follows_of S A a hA) (P2136.follows_of S _ _ hs)
  obtain rfl := P2067.kid_inj e
  obtain ⟨k,hk⟩ := L.born
  refine ⟨I,τ,k,hk,L.at_,?_⟩
  filter_upwards [H] with j ⟨f,κ,q,g1,g2,g3⟩ using P2110.childStep_child g1 g2 g3

/-- **Different children leave at different steps.** -/
theorem inj_ev (S : P1860.Fit y ω) {A a : S12.Address} {s s' i i' : ℕ} (hA : TreeName (surfaceInput y ω) A a) (hs : TreeName (surfaceInput y ω) (child A s) (P598.kid a i))
    (hs' : TreeName (surfaceInput y ω) (child A s') (P598.kid a i')) (hi : i ≠ i') : ∀ᶠ j in atTop, childStep (y.primary.finite j ω) (child A s) ≠ childStep (y.primary.finite j ω) (child A s') := by
  have g := S.sam.fine.base
  have hv := (P2066.facts_of S).tree.node a
  obtain ⟨I,τ,k,b,L,H⟩ := birth_ev S hA hs
  obtain ⟨I',τ',k',b',L',H'⟩ := birth_ev S hA hs'
  have hτ : (τ : ℝ) ≠ τ' := fun e => by
    obtain rfl : τ = τ' := NNReal.coe_injective e
    exact hi ((P2135.tree_fine S).apart _ _ _ _ _ _ b b')
  have key : ∀ᶠ j in atTop, I j ≠ I' j := by
    rcases lt_or_gt_of_ne hτ with l | l
    · exact (P1374.lt_ev g tendsto_id (P1374.at_tendsto g hv L) (P1374.at_tendsto g hv L') l).mono fun j h => h.ne
    · exact (P1374.lt_ev g tendsto_id (P1374.at_tendsto g hv L') (P1374.at_tendsto g hv L) l).mono fun j h => h.ne'
  filter_upwards [key,H,H'] with j k1 k2 k3 h
  rw [k2, k3] at h
  exact k1 (Option.some.inj h)

/-- The callers are there and have a boundary. -/
theorem live_ev (S : P1860.Fit y ω) {A a : S12.Address} (hA : TreeName (surfaceInput y ω) A a) : ∀ᶠ j in atTop, Live (y.primary.finite j ω) A := by
  filter_upwards [P2136.follows_of S A a hA, S.sam.fine.full a] with j g1 ⟨c,g2,g3⟩ using ⟨c,g1.trans g2,g3⟩

/-- A part which is a jump. -/
def JumpPart (P : Part) (a : S12.Address) (i : ℕ) : Prop := P = .bridge a i ∨ ∃ e f, P = .slice a i e f

/-- The request of a jump designates the child. -/
theorem jump_read (S : P1860.Fit y ω) (hB : ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)) {n : ℕ} {P : Part} {a : S12.Address} {i : ℕ} (hj : JumpPart P a i)
    (hP : Proper (surfaceInput y ω) P) (hR : Reads (surfaceInput y ω) (mosaicRequests h) u n P) :
    ∃ r f ε k τ, (mosaicRequests h)[n]? = some r ∧ r.isJump = true ∧ jumpOf r = some (f,ε) ∧ TreeName (surfaceInput y ω) r.address a ∧ 0 < ε ∧ JumpIs (surfaceInput y ω) (mosaicRequests h) u n r.address a i k τ := by
  rcases hj with rfl | ⟨e,f,rfl⟩
  · obtain ⟨A,ε,h1,h2,h3⟩ := hR
    obtain ⟨k,τ,c,h4,-⟩ := hP
    have h5 : 0 < ε := by exact_mod_cast P2151.picks_pos S hB h3
    exact ⟨_,_,_,k,τ,h1,rfl,rfl,h2,h5,_,_,_,h1,rfl,rfl,h5,h3,h4⟩
  · obtain ⟨A,ε,t,t',h1,h2,h3,-⟩ := hR
    obtain ⟨⟨k,τ,c,h4,-⟩,-⟩ := hP
    have h5 : 0 < ε := by exact_mod_cast P2151.picks_pos S hB h3
    exact ⟨_,_,_,k,τ,h1,rfl,rfl,h2,h5,_,_,_,h1,rfl,rfl,h5,h3,h4⟩

/-- What a jump piece reads. -/
theorem piece_jump {x : PalmSample} {P : ℝ} {n : ℕ} {r : MosaicRequest} {f : Bool} {ε : ℚ} (hr : jumpOf r = some (f,ε)) {k e} (H : mosaicJump x r.address P ε f (u.2[n]?.getD 0) = some (k,e)) :
    (pc (blank h) x P u n r).first = k ∧ (pc (blank h) x P u n r).last = k + 1 ∧ (pc (blank h) x P u n r).before = mosaicState x r.address k ∧ (pc (blank h) x P u n r).after = some e.after ∧
      (pc (blank h) x P u n r).events = [e] := by
  cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hr <;> obtain ⟨rfl,rfl⟩ := hr <;>
    simp only [MosaicRequest.address] at H <;> simp [pc, readMosaicPiece, MosaicRequest.address, H]

/-- **The step of a jump request** from some size on. -/
theorem jump_ev (S : P1860.Fit y ω) {n : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[n]? = some r) {f : Bool} {ε : ℚ} (hj : jumpOf r = some (f,ε)) {a : S12.Address} (ha : TreeName (surfaceInput y ω) r.address a)
    {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (hJ : JumpIs (surfaceInput y ω) (mosaicRequests h) u n r.address a i k τ) :
    ∃ I : ℕ → ℕ, At y.primary ω a (nd (surfaceInput y ω) a) I τ ∧ ∀ᶠ j in atTop, ∃ e, (requestTrace (y.primary.finite j ω) a)[I j]? = some e ∧
      mosaicJump (y.primary.finite j ω) r.address (y.primary.scale j) ε f (u.2[n]?.getD 0) = some (I j,e) ∧ (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n r).first = I j := by
  obtain ⟨-,I,h1,-,h3⟩ := P2136.jump_step S (P2136.follows_of S _ a ha) hJ
  refine ⟨I,h1,?_⟩
  filter_upwards [h3 r f ε hr hj] with j ⟨e,h4,h5⟩ using ⟨e,h4,h5,(piece_jump hj h5).1⟩

/-- **The child leaves at the step of the jump request.** -/
theorem kid_ev (S : P1860.Fit y ω) {n : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[n]? = some r) {f : Bool} {ε : ℚ} (hj : jumpOf r = some (f,ε)) {a : S12.Address} (ha : TreeName (surfaceInput y ω) r.address a)
    {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (hJ : JumpIs (surfaceInput y ω) (mosaicRequests h) u n r.address a i k τ) {s : ℕ} (hs : TreeName (surfaceInput y ω) (child r.address s) (P598.kid a i)) :
    ∀ᶠ j in atTop, childStep (y.primary.finite j ω) (child r.address s) = some (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n r).first := by
  obtain ⟨I,h1,h2⟩ := jump_ev S hr hj ha hJ
  obtain ⟨I',τ',k',b,h3,h4⟩ := birth_ev S ha hs
  obtain ⟨_,_,_,-,-,-,-,-,b'⟩ := hJ
  obtain rfl := P2136.once S b b'
  filter_upwards [h2, h4, h1.same S.sam.fine.base ((P2066.facts_of S).tree.node a) h3] with j ⟨e,_,_,k1⟩ k2 k3
  rw [k2, k1, k3]

end CriticalFK.P2169
