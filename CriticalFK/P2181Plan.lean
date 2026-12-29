import CriticalFK.P2181Words
import CriticalFK.P2181Slots
import CriticalFK.P2178Final
import CriticalFK.P2176
import CriticalFK.P2176Rim

/-! PLAN of P2181 for `P2153.Gap6` (branches out of slices of rings). Proved: the shape of the list of branches (finitely many runs with tame ends, `P2181Eat.slice_runs`), its reading from limits (`P2181Same.same_of`: equal limit traces and equal common places give
equal orientation, number, order and limits), the rule of the trace (`P2181Rule`), lengths and numbers of slices (`P2181Full`, `P2181Slots`), and everything about two inputs (`P2181Words`, this file). Open: six statements about ONE good block and two of its pieces,
a slice P (request i, interface k) and a consumer Q (request j, interface l). Words: `Hit` (common slot: number d in P, number c in Q), `Vis`/`See` (closure of the common places), `Broad`, `Tip`, `Lone` (`P2181Trace`, `P2181Rule`), `Extra`, `Round`, `Land`, `Whole` (`P2181Words`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2181
open I01 P1548 P2153
open K13 (Data IsExploration)
open P598 (nodeAt sourceOf BornAt kid)

/-- Φ holds for every slice P (request i) and every piece Q (request j) of the good blocks of one surface, for all their interfaces k, l. -/
def OnSlices (Φ : ∀ {Ω : Type} [MeasurableSpace Ω], RawSurfaceData Ω → Block Ω → ℕ → ℕ → ℕ → ℕ → Part → Part → Prop) : Prop :=
  OnBlocks fun y b => ∀ p i P s j Q, b.Spot p i P → b.Spot s j Q → b.isChunk i = true → ∀ k < 2, ∀ l < 2, Φ y b i j k l P Q

/-- **Slices consume nothing which a slice created.** The central ring and slices which do not hold the root of their ring have no slots to consume; the slice at the root consumes the slot which was active just before the jump, and this slot is new: it is not on the slices made earlier.
Idea: `MosaicPiece.inputs`, `P965`, `P1648Read.port_read`, `P2176.central_none`; `P2181Eat.eat_all_jump` (last part) names the one label. It is the active label at `.beforeJump`. If it were on the slice P, it would be an old label of the caller (on the side lists after the ring of P was found: `P1648Outer.outer_one`,
or on the rim of the child: `P1648Source.inner_rim`, `blue_rim`, `red_rim`; callers further inside: the case distinction of `P1648Reach.outer_seen`, `inner_seen`, `root_seen`). Then `P1648Tops.old_below` gives a side which reaches a strict new minimum just before the jump, and this is excluded as in the part
"just before a jump" of `P1648Tops.tops_fixed` (`P1644.no_back`, `lim_before`). -/
def Gap1 : Prop := OnSlices fun y b i j k l _ _ => b.isChunk j = true → ∀ᶠ n in atTop, ∀ d c, ¬ Hit (b.face y (i,true,k) n) (b.face y (j,false,l) n) d c

/-- **A bridge meets a slice in at most one slot**, the one on which it lands, and the place of this slot is seen in the input: the point of the jump lies on every part of the rim of the slice around it, on the side of the jump, and the caller of the bridge is on the open side of the ring.
Idea: a bridge consumes the active slot and its partner on the side of the jump, both with the number 0 (`P2181Eat.eat_all_jump`, `P965.bridge_eats`). The active one is new just before the jump (`P1648Tops`, as in `Gap1`), so at most one common slot is left. From slots to points: the partner lies at the depth side minus size of the jump, its edge tends to
the point of the jump (`P2178.Shown`, `P2218`, `P2222Jump`; `P2148.turn_point`), and it stands near the place φ of the rim (`P2223Show`, `P2178.Gap3_of` for the length). It is not at an end of the slice: the ends are marks or the root of the ring, and no jump lands exactly there (`P1645.PathGeneric`). From points to slots: the ring is a simple loop, no other
ring touches it (`P2179.Gap5`), so on the side of the caller only the slot of the ring itself lies at this point; `P2176.slice_side`, `central_side` compare the sides. If the place of the partner jumps between two values for infinitely many n, both sides of the equivalence fail; the limits of `P1860.Fit` exclude it. -/
def Gap2 : Prop := OnSlices fun y b i j k l P Q => ∀ c m, Q = .bridge c m →
  (∀ᶠ n in atTop, ∀ d e d' e', Hit (b.face y (i,true,k) n) (b.face y (j,false,l) n) d e → Hit (b.face y (i,true,k) n) (b.face y (j,false,l) n) d' e' → d = d' ∧ e = e') ∧
  ∀ φ v, Trace y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) φ v ↔ v = 0 ∧ Land y b i k l P Q φ

/-- **Long contacts.** A common slot of a slice and a passage or remaining cell which is not the active one belongs to a long run of common slots; so its limit is a limit of common places.
Idea: both interfaces are segments of lists of slots. A label v with neighbours: if the next label of the slice is not the next one of the consumer, then it was consumed before, so v is the slot at the least level of its side since the ring was found; or v is an end of the slice, or the last slot consumed by Q. So a common run is an interval between two of the levels: least level since
the ring, end of the slice, begin and least level of Q. Two of these levels with the same limit would make the run short; they are different for almost all paths (`P1645.PathGeneric`, `EqualLows`, `P1680Elim`; ends at marks: `P1681.generic_ae`, `P1681.Site.free`), and the source and target of a child lie inside the slices (`P1648Born`). The target, last in the left list of a
remaining cell, stands next to the last left slot. Forms of the lists: `P2181Runs.items_runs`, `eat_sweep`, `eat_terminal`; places: `P1648Places`, `P1648Outer.outer_one`. -/
def Gap3 : Prop := OnSlices fun y b i j k l _ Q => P2176.Moves Q → ¬ Whole b.r.1.1 Q → Broad y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l))

/-- **The active slot at the begin of a passage or remaining cell** has the number 0 in both side lists. If it was created by the slice, then it stands at the end of a long run of the same list or of the other one (`Extra`), and conversely.
Idea: three begins. At a mark the active slot is new (`P1648Tops.tops_fixed`, neutral cut), and the long runs do not reach the number 0, because each side has long new parts. After a jump: after a bridge the active slot is the one on which it landed, an inner slot of the slice (`P1648Tops.old_step`), so on the side of the jump the slice goes on; after a face it is the
first base of the new ring (`P1648Outer.outer_one`: `act0`), and it is common exactly if the slice begins at the root of this ring, where it goes on along the side of the ring. At the start: `frameAt`; for a fresh caller the source is uniform on the rim, so inside or outside of the slice; for a child behind a bridge it is the slot 0 of the rim, and the slots 1, 2, .. behind it
are the left list (`P505`, `P872`, `P1648Born`). -/
def Gap4 : Prop := OnSlices fun y b i j k l _ Q => P2176.Moves Q → ¬ Whole b.r.1.1 Q → Tip y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) (Extra y b i j k l Q)

/-- **Different branches have different limits**: two common slots of a slice and a passage or remaining cell whose values have the same limit have equal values, and also if they are the last ones of their values and stand at the same place in the limit.
Idea: along one run the value is constant. Between two runs of one side list slots were consumed or put in, or they lie on both sides of the target or of the root of the rim; then the values differ by the length of the part which was put in or taken out, a difference of levels or the length of a rim, and this is not o(scale) (`P1645.Tame` for the differences, `P1645.EqualLows`,
`P1681.Site.free`). For the last places: two runs of one list do not end at the same place of the slice, because the numbers of the slots are different and the runs are disjoint. All ends and constants are tame (`P2181Eat.slice_runs`, `P1647.Env.set`), so only o(scale) = bounded and not 0 has to be excluded. -/
def Gap5 : Prop := OnSlices fun y b i j k l _ Q => P2176.Moves Q → ¬ Whole b.r.1.1 Q →
  ∀ σ o φ, Com y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ o φ → Lone y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ

/-- **Whole rims.** The same three facts for a remaining cell of a fresh caller of which nothing was explored. It reads the rim in one list, from the root of the disk (slot 0) to the end; the second list is empty.
Idea: `P2181Runs.rim_runs`, `P1647.fresh_fixed`. If the ring of the slice is this rim: central ring, blue side: number = begin of the slice + place; red side and inner side of a face: number = N - place (`P1648Read.central_read`, `face_read`, `P1648Places.back_rel`), and place 0, if the slice begins at the root, is the slot 0 (`Round`). Else the caller is fresh and lies
behind a bridge, its rim is a segment of a side list, and the slice meets it in one interval (`P1648Born`, `P1648Reach.outer_seen`). M in `Round` is the perimeter (`P1860.perim_limit`). Here N/scale has a positive limit, so N - place and 0 are different values. -/
def Gap6 : Prop := OnSlices fun y b i j k l _ Q => Whole b.r.1.1 Q →
  Broad y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) ∧ Tip y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) (Round y b i j k l) ∧
  ∀ σ o φ, Com y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ o φ → Lone y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ

/-! ### Assembly -/

section One
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {K : Set ℂ} {W : Window} {b : Block Ω} {p s i j k : ℕ} {P Q : Part}

/-- What is used of one sample. -/
structure Calm (y : RawSurfaceData Ω) (ω : Ω) (u : MosaicMarks) : Prop where
  env : ∀ h, eventuallyAdmissible y.primary ω h u → P1647.Env y.primary ω h u
  slice : SliceBalance y.primary ω

theorem calm_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) (hy : IsSurface .free y) : ∀ᵐ ω ∂y.primary.law, ∀ᵐ u ∂mosaicMarkLaw, Calm y ω u := by
  have hp : IsMarkedPrimaryExtraction y.primary := P591.marked_of_surface .free y hy
  filter_upwards [envs hT hF (.inl hp.1) hp.2, P872.mesh_of_marked hp] with ω h1 h2
  exact h1.mono fun u h => ⟨h, h2.2.2.2.2⟩

omit [MeasurableSpace Ω] in
theorem chunk_cuts (h : Reads b.r.1.1 (mosaicRequests b.h) b.u i P) (hc : b.isChunk i = true) : ∃ r, (mosaicRequests b.h)[i]? = some r ∧ P1681.Cuts r := by
  unfold Block.isChunk at hc
  change ((((mosaicRequests b.h)[i]?).map MosaicRequest.isChunk).getD false) = true at hc
  cases P with
  | sweep a e f => obtain ⟨A, t, t', h1, -⟩ := h; rw [h1] at hc; cases hc
  | rest a e => obtain ⟨A, t, h1, -⟩ := h; rw [h1] at hc; cases hc
  | bridge a n => obtain ⟨A, ε, h1, -⟩ := h; rw [h1] at hc; cases hc
  | slice a n e f => obtain ⟨A, ε, t, t', h1, -⟩ := h; exact ⟨_, h1, .inr ⟨A, ε, t, t', rfl⟩⟩
  | central e f => obtain ⟨t, t', h1, -⟩ := h; exact ⟨_, h1, .inl ⟨t, t', rfl⟩⟩

omit [MeasurableSpace Ω] in
theorem moves_request (h : Reads b.r.1.1 (mosaicRequests b.h) b.u j Q) (hm : P2176.Moves Q) : ∃ r, (mosaicRequests b.h)[j]? = some r ∧ r.isJump = false := by
  cases Q with
  | sweep a e f => obtain ⟨A, t, t', h1, -⟩ := h; exact ⟨_, h1, rfl⟩
  | rest a e => obtain ⟨A, t, h1, -⟩ := h; exact ⟨_, h1, rfl⟩
  | _ => exact hm.elim

omit [MeasurableSpace Ω] in
theorem ring_request (h : Reads b.r.1.1 (mosaicRequests b.h) b.u j Q) (hm : ¬ P2176.Moves Q) (hb : ∀ c m, Q ≠ .bridge c m) : b.isChunk j = true := by
  show ((((mosaicRequests b.h)[j]?).map MosaicRequest.isChunk).getD false) = true
  cases Q with
  | sweep a e f => exact (hm trivial).elim
  | rest a e => exact (hm trivial).elim
  | bridge a n => exact (hb _ _ rfl).elim
  | slice a n e f => obtain ⟨A, ε, t, t', h1, -⟩ := h; rw [h1]; rfl
  | central e f => obtain ⟨t, t', h1, -⟩ := h; rw [h1]; rfl

/-- Everything which the core needs of one block, with the rule of the trace. -/
structure Ruled (y : RawSurfaceData Ω) (b : Block Ω) (i j k l : ℕ) (R : ℝ → ℝ → Prop) : Prop where
  runs : Runs y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l))
  full : Full y.primary.scale (b.face y (i,true,k))
  clear : Clear y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l))
  rule : ∀ φ v, Trace y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) φ v ↔ R φ v

section Rules
variable (S : Calm y b.ω b.u) (H : b.Ok y K W) (h1 : b.Spot p i P) (h2 : b.Spot s j Q) (hc : b.isChunk i = true) (hk : k < 2) (l : ℕ)
include S H h1 hc hk

theorem base : Runs y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) ∧ Full y.primary.scale (b.face y (i,true,k)) ∧
    (∀ᶠ n in atTop, P1647.One (b.face y (i,true,k) n)) ∧ Tendsto y.primary.scale atTop atTop := by
  have E := S.env b.h (P2176.ok_admitted H)
  obtain ⟨r, hr, hC⟩ := chunk_cuts (P2176.spot_reads H h1) hc
  have hr' : r.isChunk = true := by rcases hC with ⟨a, b, rfl⟩ | ⟨n, ε, a, b, rfl⟩ <;> rfl
  exact ⟨slice_runs E hr hr' hk j l, (slice_full E S.slice hr hC hk).1, slice_one E hr hC hk, E.set.ready.base.scale⟩

include h2 in
/-- Passages and remaining cells. -/
theorem ruled_moves (hm : P2176.Moves Q) {X : ℝ → Prop} (B : Broad y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l))) (T : Tip y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) X)
    (L : ∀ σ o φ, Com y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ o φ → Lone y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ) :
    Ruled y b i j k l fun φ v => See y b i j k l φ v ∨ (v = 0 ∧ X φ) := by
  obtain ⟨a1, a2, a3, a4⟩ := base (j := j) S H h1 hc hk l
  obtain ⟨r, hr, hj⟩ := moves_request (P2176.spot_reads H h2) hm
  exact ⟨a1, a2, clear_of a4 a1 a2 B (.of_forall fun n => eaten_sorted hr hj l) a3 L, trace_rule a4 a1 a2 B T⟩

end Rules
end One

theorem ruled_same {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b b' : Block Ω} {i j i' j' k l : ℕ} {R R' : ℝ → ℝ → Prop} (hP : Tendsto y.primary.scale atTop atTop) (A : Ruled y b i j k l R) (A' : Ruled y b' i' j' k l R')
    (hc : ∀ σ o φ, b.Common y (i,true,k) (j,false,l) σ o φ ↔ b'.Common y (i',true,k) (j',false,l) σ o φ) (hR : ∀ φ v, R φ v ↔ R' φ v) :
    (∀ᶠ n in atTop, b.turned y (i,true,k) (j,false,l) n = b'.turned y (i',true,k) (j',false,l) n ∧ (b.branches y (i,true,k) (j,false,l) n).length = (b'.branches y (i',true,k) (j',false,l) n).length) ∧
    ∀ ρ : ℕ, Agree (fun n => ((((b.branches y (i,true,k) (j,false,l) n)[ρ]?).getD 0 : ℤ) : ℝ) / y.primary.scale n) fun n => ((((b'.branches y (i',true,k) (j',false,l) n)[ρ]?).getD 0 : ℤ) : ℝ) / y.primary.scale n :=
  same_of hP A.runs A'.runs A.full A'.full A.clear A'.clear hc fun φ v => (A.rule φ v).trans ((hR φ v).trans (A'.rule φ v).symm)

/-- **`P2153.Gap6` from the six pieces.** The other hypotheses are the named steps of `P2178.Gap3_of` (rims and lengths of single pieces). -/
theorem Gap6_plan (g1 : CriticalFK.P2181.Gap1) (g2 : CriticalFK.P2181.Gap2) (g3 : CriticalFK.P2181.Gap3) (g4 : CriticalFK.P2181.Gap4) (g5 : CriticalFK.P2181.Gap5) (g6 : CriticalFK.P2181.Gap6)
    (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h3 : CriticalFK.S02.T1_1) (h4 : CriticalFK.S02.CLE4SphereLaw) (h5 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (h7 : CriticalFK.S43.U6_1a_signs)
    (h8 : CriticalFK.S07.P5_3) (h9 : CriticalFK.S44.P5_3) (h10 : CriticalFK.S07.P5_7_repaired) (h11 : CriticalFK.S44.P5_3_mixed) (h12 : CriticalFK.S44.Q13_dense) (h13 : CriticalFK.S44.Q17_clock) : CriticalFK.P2153.Gap6 := by
  intro Ω _ _ y hy q hq K U W hK hKW hWU
  have rims := P2178.Gap3_of hT hF h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 Ω y hy q hq K U W hK hKW hWU
  have hB := P2148.fine_joint ⟨h8, h9, h10, h11, h12, h13⟩ h3 h4 h5 h6 h7 hT hF hy hq
  have hA : ∀ᵐ ω ∂y.primary.law, P1860.Fit y ω ∧ ∀ᵐ u ∂mosaicMarkLaw, Calm y ω u := by
    filter_upwards [P1860.fit_ae hT hF hy, calm_ae hT hF hy] with ω a1 a2 using ⟨a1.1, a2⟩
  have hC : Both y q U W fun ω _ u ω' _ u' => Calm y ω u ∧ Calm y ω' u' := by
    refine ⟨{ω | ∀ᵐ u ∂mosaicMarkLaw, Calm y ω u}, univ, calm_ae hT hF hy, .of_forall fun _ => trivial, fun ω hω r _ ω' hω' r' _ _ _ _ => ⟨{u | ¬ Calm y ω u}, {u | ¬ Calm y ω' u}, ae_iff.1 hω, ae_iff.1 hω', fun u hu u' hu' => ⟨not_not.1 hu, not_not.1 hu'⟩⟩⟩
  have G := both_and (both_and (both_of_pairs (U := U) (W := W) (g1 Ω y hy q hq K W hK hKW)) (both_of_pairs (U := U) (W := W) (g2 Ω y hy q hq K W hK hKW))) (both_and (both_and (both_of_pairs (U := U) (W := W) (g3 Ω y hy q hq K W hK hKW)) (both_of_pairs (U := U) (W := W) (g4 Ω y hy q hq K W hK hKW)))
    (both_and (both_of_pairs (U := U) (W := W) (g5 Ω y hy q hq K W hK hKW)) (both_of_pairs (U := U) (W := W) (g6 Ω y hy q hq K W hK hKW))))
  refine both_mono (both_and (both_and (P2178.both_true (U := U) (W := W) hA hB) hC) (both_and rims G)) ?_
  rintro ω r u ω' r' u' ⟨⟨⟨⟨S, -⟩, ⟨S', -⟩, ⟨V, hV⟩, ⟨V', hV'⟩, e, e', tw⟩, T, T'⟩, rims, ⟨⟨k1, k1'⟩, k2, k2'⟩, ⟨⟨k3, k3'⟩, k4, k4'⟩, ⟨k5, k5'⟩, k6, k6'⟩ c c' J J' π π' ok hin ok' hS hc p i i' P P' s j j' Q Q' s1 s1' t1 t1' hi k hk l hl
  have rims := rims c c' J J' π π' ok hin ok' hS
  have L := P2148.link_of hWU hV hV' tw
  have mP := P2176.spot_same (b := ⟨ω,r,u,c,J,π⟩) (b' := ⟨ω',r',u',c',J',π'⟩) hS s1 s1'
  have mQ := P2176.spot_same (b := ⟨ω,r,u,c,J,π⟩) (b' := ⟨ω',r',u',c',J',π'⟩) hS t1 t1'
  have hP : Tendsto y.primary.scale atTop atTop := (T.env _ (P2176.ok_admitted ok)).set.ready.base.scale
  have hi' : Block.isChunk ⟨ω',r',u',c',J',π'⟩ i' = true := by
    refine ring_request (P2176.spot_reads ok' s1') ?_ ?_
    · intro hm
      obtain ⟨r₀, a1, a2⟩ := chunk_cuts (P2176.spot_reads ok s1) hi
      have rd := P2176.spot_reads ok s1
      cases P' with
      | sweep a e f =>
        cases P with
        | sweep a e f => obtain ⟨A, t, t', q1, -⟩ := rd; cases a1.symm.trans q1; rcases a2 with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
        | _ => exact mP.elim
      | rest a e =>
        cases P with
        | rest a e => obtain ⟨A, t, q1, -⟩ := rd; cases a1.symm.trans q1; rcases a2 with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
        | _ => exact mP.elim
      | _ => exact hm.elim
    · rintro a n rfl
      obtain ⟨r₀, a1, a2⟩ := chunk_cuts (P2176.spot_reads ok s1) hi
      have rd := P2176.spot_reads ok s1
      cases P with
      | bridge a n => obtain ⟨A, ε, q1, -⟩ := rd; cases a1.symm.trans q1; rcases a2 with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
      | _ => exact mP.elim
  have see : ∀ l < 2, ∀ φ v, See y ⟨ω,r,u,c,J,π⟩ i j k l φ v ↔ See y ⟨ω',r',u',c',J',π'⟩ i' j' k l φ v := fun l hl φ v => see_same hc s1 s1' t1 t1' hk hl φ v
  have com := hc p i i' P P' s j j' Q Q' s1 s1' t1 t1' k hk l hl
  by_cases hm : P2176.Moves Q
  · have hm' : P2176.Moves Q' := by cases Q <;> cases Q' <;> first | exact trivial | exact hm.elim | exact mQ.elim
    have hw := whole_same (b := ⟨ω,r,u,c,J,π⟩) (b' := ⟨ω',r',u',c',J',π'⟩) mQ
    by_cases w : Whole r.1.1 Q
    · obtain ⟨a1, a2, a3⟩ := k6 c J π ok p i P s j Q s1 t1 hi k hk l hl w
      obtain ⟨a1', a2', a3'⟩ := k6' c' J' π' ok' p i' P' s j' Q' s1' t1' hi' k hk l hl (hw.1 w)
      refine ruled_same hP (ruled_moves T ok s1 t1 hi hk l hm a1 a2 a3) (ruled_moves T' ok' s1' t1' hi' hk l hm' a1' a2' a3') com fun φ v => or_congr (see l hl φ v) (and_congr_right fun _ => ?_)
      obtain ⟨M, r1, r2, -⟩ := rims s j j' Q Q' t1 t1' false 0 (by omega)
      exact round_same (see 0 (by omega) 0) ⟨M, r1, r2⟩ φ
    · have w' : ¬ Whole r'.1.1 Q' := mt hw.2 w
      refine ruled_same hP (ruled_moves T ok s1 t1 hi hk l hm (k3 c J π ok p i P s j Q s1 t1 hi k hk l hl hm w) (k4 c J π ok p i P s j Q s1 t1 hi k hk l hl hm w) (k5 c J π ok p i P s j Q s1 t1 hi k hk l hl hm w))
        (ruled_moves T' ok' s1' t1' hi' hk l hm' (k3' c' J' π' ok' p i' P' s j' Q' s1' t1' hi' k hk l hl hm' w') (k4' c' J' π' ok' p i' P' s j' Q' s1' t1' hi' k hk l hl hm' w') (k5' c' J' π' ok' p i' P' s j' Q' s1' t1' hi' k hk l hl hm' w'))
        com fun φ v => or_congr (see l hl φ v) (and_congr_right fun _ => ?_)
      exact extra_same see mQ φ
  · obtain ⟨a1, a2, -, -⟩ := base (j := j) T ok s1 hi hk l
    obtain ⟨a1', a2', -, -⟩ := base (j := j') T' ok' s1' hi' hk l
    by_cases hb : ∃ a n, Q = .bridge a n
    · obtain ⟨a, n, rfl⟩ := hb
      obtain ⟨a', n', rfl⟩ : ∃ a' n', Q' = .bridge a' n' := by cases Q' <;> first | exact ⟨_, _, rfl⟩ | exact mQ.elim
      obtain ⟨f1, f2⟩ := k2 c J π ok p i P s j _ s1 t1 hi k hk l hl a n rfl
      obtain ⟨f1', f2'⟩ := k2' c' J' π' ok' p i' P' s j' _ s1' t1' hi' k hk l hl a' n' rfl
      refine ruled_same hP ⟨a1, a2, clear_few f1, f2⟩ ⟨a1', a2', clear_few f1', f2'⟩ com fun φ v => and_congr_right fun _ => ?_
      have f := ok.2.2.2.1
      have f' := ok'.2.2.2.1
      have x1 := List.mem_of_getElem? s1.2
      have x2 := List.mem_of_getElem? t1.2
      have hI := inside_same L (f.proper P x1) mP (hin P x1) mQ (hin _ x2)
      obtain ⟨⟨κ, τ, τ', b1, b2, -⟩, hb⟩ := id mQ
      obtain ⟨M, r1, r2, r3⟩ := rims p i i' P P' s1 s1' true k hk
      exact ⟨land_low (b := ⟨ω,r,u,c,J,π⟩) (b' := ⟨ω',r',u',c',J',π'⟩) S e ⟨κ, τ, τ', b1, b2⟩ hb hI ⟨M, r1, r2, r3⟩,
        land_low (b := ⟨ω',r',u',c',J',π'⟩) (b' := ⟨ω,r,u,c,J,π⟩) S' e' ⟨κ, τ', τ, b2, b1⟩ hb.symm hI.symm ⟨M, r2, r1, fun α β z1 z2 z3 => (r3 α β z1 z2 z3).symm⟩⟩
    · have hb' : ∀ a n, Q' ≠ .bridge a n := by
        rintro a n rfl
        cases Q <;> first | exact hb ⟨_, _, rfl⟩ | exact mQ.elim
      have hm' : ¬ P2176.Moves Q' := fun h => by cases Q' <;> cases Q <;> first | exact hm trivial | exact h.elim | exact mQ.elim
      have f := k1 c J π ok p i P s j Q s1 t1 hi k hk l hl (ring_request (P2176.spot_reads ok t1) hm fun a n h => hb ⟨a, n, h⟩)
      have f' := k1' c' J' π' ok' p i' P' s j' Q' s1' t1' hi' k hk l hl (ring_request (P2176.spot_reads ok' t1') hm' hb')
      exact ruled_same (R := fun _ _ => False) (R' := fun _ _ => False) hP ⟨a1, a2, clear_few (f.mono fun n h d e d' e' x => (h _ _ x).elim), fun φ v => iff_false_intro (trace_none f φ v)⟩
        ⟨a1', a2', clear_few (f'.mono fun n h d e d' e' x => (h _ _ x).elim), fun φ v => iff_false_intro (trace_none f' φ v)⟩ com fun _ _ => Iff.rfl

end CriticalFK.P2181
#print axioms CriticalFK.P2181.Gap6_plan
