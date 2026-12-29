import CriticalFK.P2259Meet
import CriticalFK.P2177
import CriticalFK.P2176
import CriticalFK.P2147Read
import CriticalFK.P2249Site
import CriticalFK.P2078Limits

/-! P2259, part 3 (one chart): the condition of `meets_iff` in the input: the passage ends at the birth of the child of the jump, and a slice has its first end at the start of the ring or its second one at the stop, by the side of the child (`Tips`, `place_zero`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2259
open S08 I01 P598 P1548 P2177
open P1153 (G path)
open P2036 (nd)
open P1995 (TreeName Picks jumpOf)
open P2067 (CutAt JumpIs)
open P2254 (Gen)
open P2261 (New)
open P1647 (stp)

/-- The passage P ends in its caller at the birth of the child of Q, and Q is a bridge, or a slice which contains the root of the ring. -/
def Tips (v : SurfaceInput) : Part → Part → Prop
  | .sweep a _ f, .bridge b n => a = b ∧ ∃ k τ, BornAt v b n k τ ∧ f.At v b τ
  | .sweep a _ f, .slice b n c d => (a = b ∧ ∃ k τ, BornAt v b n k τ ∧ f.At v b τ) ∧ ∃ p, nodeAt v (kid b n) = some p ∧ if p.2.2.1 = false then c = .start else d = .stop
  | _, _ => False

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks} {c : FiniteChartCode}

theorem zero_cut {e : Cut} (h : e.Inner) : e.pos = 0 ↔ e = .start := by
  cases e with
  | start => simp [Cut.pos]
  | stop => simp [Cut.pos]
  | mark k φ => have := h.1; simp only [Cut.pos, reduceCtorEq, iff_false]; exact this.ne'

theorem one_cut {e : Cut} (h : e.Inner) : e.pos = 1 ↔ e = .stop := by
  cases e with
  | start => simp [Cut.pos]
  | stop => simp [Cut.pos]
  | mark k φ => have := h.2; simp only [Cut.pos, reduceCtorEq, iff_false]; exact this.ne

section chart
variable (S : Site y ω u) (hc : ∀ᶠ j in atTop, c.Realized (y.primary.finite j ω) (y.primary.scale j) u)
include S hc

/-- One name for each caller. -/
theorem one_name {i j : ℕ} {q q' : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some q) (hj : (mosaicRequests c.key.requests)[j]? = some q') {a : S12.Address}
    (h : TreeName (surfaceInput y ω) q.address a) (h' : TreeName (surfaceInput y ω) q'.address a) : q.address = q'.address := by
  have hl : P1311.Legal y.primary ω u c.key.requests := hc.mono fun j hj => hj.1.2.1
  have f1 := P2135.follows_of S.fit hl hi h
  obtain ⟨n, h1, h2, h3, h4⟩ := (hc.and (f1.and ((P2135.follows_of S.fit hl hj h').and (P2110.follows_some S.fit f1)))).exists
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h4
  have hd' := (h3.trans h2.symm).trans hd
  have := h1.1.2.2.2.2.2.2.2.2.2 q (List.mem_of_getElem? hi) q' (List.mem_of_getElem? hj) _ le_rfl _ le_rfl d d
  simp only [List.take_length] at this
  exact this hd hd' trivial

/-- **The passage ends at the jump** in all large finite maps exactly if it does so in the input. -/
theorem ends_iff {i i' : ℕ} {A a b : S12.Address} {t t' : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.sweep A t t')) (hA : TreeName (surfaceInput y ω) A a)
    {f : Stop} (hf : ReadsTo (surfaceInput y ω) (mosaicRequests c.key.requests) u A a t' f) {r : MosaicRequest} (hi' : (mosaicRequests c.key.requests)[i']? = some r)
    (hB : TreeName (surfaceInput y ω) r.address b) {n : ℕ} {k : Fin 2} {τ : ℝ≥0} (hJ : JumpIs (surfaceInput y ω) (mosaicRequests c.key.requests) u i' r.address b n k τ) :
    (r.address = A ∧ ∀ᶠ j in atTop, stp y.primary ω c.key.requests u A t' j = stp y.primary ω c.key.requests u A (.beforeJump i') j) ↔ a = b ∧ f.At (surfaceInput y ω) b τ := by
  have hl : P1311.Legal y.primary ω u c.key.requests := hc.mono fun j hj => hj.1.2.1
  have F := P2135.tree_fine S.fit
  have g := S.mark.base
  have hv := S.node b
  obtain ⟨s, s', -, c2, -⟩ := sweep_out S hc hi hA
  have cJ : CutAt (surfaceInput y ω) (mosaicRequests c.key.requests) u r.address b false (.beforeJump i') τ := ⟨rfl, n, k, hJ⟩
  have q2 := stop_at S (P2135.follows_of S.fit hl hi' hB) cJ
  have at' := stop_to F c2 hf
  have toEnd : ∀ {f : ℕ → ℕ} {t : ℝ≥0}, P966.StopAt y.primary ω b (nd (surfaceInput y ω) b) f t → P1374.End y.primary ω b (nd (surfaceInput y ω) b) f t := fun h =>
    h.imp id fun h => ⟨h.1, _, 0, zero_le_one, h.2, .of_forall fun _ => rfl⟩
  constructor
  · rintro ⟨e, h⟩
    subst e
    obtain rfl := P2067.name_unique F _ hA hB
    have q1 := stop_at S (P2135.follows_of S.fit hl hi hA) c2
    obtain rfl := P1647.same_time g hv (toEnd q1) (toEnd q2) h
    exact ⟨rfl, at'⟩
  · rintro ⟨rfl, h⟩
    have e : r.address = A := one_name S hc hi' hi hB hA
    refine ⟨e, ?_⟩
    subst e
    have q1 := stop_at S (P2135.follows_of S.fit hl hi hA) c2
    obtain rfl := P2148.at_only F at' h
    have hG := ((P2066.facts_of S.fit).jump_of (P2147.jump_birth hJ)).1
    rcases q1 with ⟨h0, -⟩ | ⟨-, q1⟩
    · exact absurd h0 hG
    rcases q2 with ⟨h0, -⟩ | ⟨-, q2⟩
    · exact absurd h0 hG
    exact P1374.At.same g hv q1 q2

/-- The side of the ring of a picked child is written in its node. -/
theorem side_node {i : ℕ} {A b : S12.Address} {ε : ℚ} {t t' : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.chunk A ε t t')) (hB : TreeName (surfaceInput y ω) A b)
    {n : ℕ} {k : Fin 2} {τ : ℝ≥0} (hJ : JumpIs (surfaceInput y ω) (mosaicRequests c.key.requests) u i A b n k τ) :
    ∀ᶠ j in atTop, ∀ z e, P965.jumpAt (y.primary.finite j ω) (y.primary.scale j) c.key.requests u A i z e →
      ∃ runs, e.step = .face (if (nd (surfaceInput y ω) (kid b n)).2.2.1 = false then .left else .right) runs := by
  have hl : P1311.Legal y.primary ω u c.key.requests := hc.mono fun j hj => hj.1.2.1
  have hf := P2135.follows_of S.fit hl hi hB
  have F := P2066.facts_of S.fit
  have g := S.mark.base
  obtain ⟨hb, I, hI, hd, -⟩ := P2136.jump_step S.fit hf hJ
  obtain ⟨I', hI', hk⟩ := P2078.kid_of S.fit hb
  obtain ⟨w, hw, hbit⟩ := S.seen.bits (kid b n)
  cases Sum.inr.inj ((S.node (kid b n)).symm.trans hw)
  filter_upwards [hd, P1374.At.same g (S.node b) hI hI', P1374.kid_pos g (S.node b) hI (F.jump_of hb).1, hf, hl.at hi, hk, hbit] with j h1 h2 h3 h4 h5 ⟨e₀, d, k1, k2, k3⟩ ⟨d', c1, _, c3⟩ z e h6
  have h7 : requestStep (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests c.key.requests) u A (.beforeJump i) = I j := by
    have h1' : designatedStep (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests c.key.requests) u A i = some (I j) := h1
    simp only [requestStep, h1', Option.getD_some]
  obtain ⟨h8, h9⟩ := h6
  rw [h7] at h8 h9
  obtain ⟨z₁, e₁, s, runs, f, f1, f2, f3, f4, -⟩ := P2223.face_port hi rfl h5
  obtain rfl : f = I j := Option.some.inj (f1.symm.trans h1)
  cases f2.symm.trans h8
  cases f3.symm.trans h9
  have h9' : (requestTrace (y.primary.finite j ω) b)[I j]? = some e := by rw [← P1374.trace_same h4]; exact h9
  obtain rfl : e₀ = e := Option.some.inj ((h2 ▸ k1).symm.trans h9')
  obtain ⟨q, hq⟩ := P1118.caller_of_trace h9
  obtain ⟨z', z1, z2, z3, -⟩ := P872.step_data hq h9
  cases h8.symm.trans z1
  refine ⟨runs, ?_⟩
  rw [f4]
  congr 1
  have h0 := h3 _ h9'
  have hdet : detachedCaller (y.primary.finite j ω).2.1 d e₀ = freshCaller (y.primary.finite j ω).2.1 e₀.child true := by simp [detachedCaller, f4]
  rw [P2066.kid_child, k3, hdet] at c1
  cases c1
  change (true && physicalDirection (y.primary.finite j ω).2.1 e₀.child.outerFlag) = _ at c3
  rw [P1480.face_side z3 z2 f4 h0, ← c3]
  generalize physicalDirection (y.primary.finite j ω).2.1 e₀.child.outerFlag = β
  cases β <;> rfl

/-- **The place 0 in the input.** -/
theorem place_zero (E : Gen y.primary ω c.key.requests u) (N : New y.primary ω c.key.requests u) {i i' : ℕ} {P Q : Part} (hP : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i P)
    (hQ : Reads (surfaceInput y ω) (mosaicRequests c.key.requests) u i' Q) (pQ : Proper (surfaceInput y ω) Q) (iP : P2180.IsSweep P) (jQ : P2180.Jumps Q) {k l : ℕ} (hk : k < 2) (hl : l < 2) :
    P2180.Meets y.primary.scale (fun j => chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i, true, k)) (fun j => chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i', false, l)) 0 ↔
      Tips (surfaceInput y ω) P Q := by
  have hL : P1311.Legal y.primary ω u c.key.requests := hc.mono fun j hj => hj.1.2.1
  cases P with
  | sweep a e f =>
    obtain ⟨A, t, t', hi, hA, -, hf⟩ := hP
    cases Q with
    | bridge b n =>
      obtain ⟨B, ε, hi', hB, hn⟩ := hQ
      obtain ⟨κ, τ, p, hb, -⟩ := pQ
      have hε : 0 < ε := P1311.Positive.asks (b := B) (f := false) hL.positive (List.mem_of_getElem? hi') rfl
      have hJ : JumpIs (surfaceInput y ω) (mosaicRequests c.key.requests) u i' B b n κ τ := ⟨_, _, _, hi', rfl, rfl, hε, hn, hb⟩
      rw [meets_iff E N hi hi' rfl hk hl (G := True) (fun h => by cases h), ends_iff S hc hi hA hf hi' hB hJ]
      simp only [implies_true, and_true, Tips]
      refine and_congr Iff.rfl ⟨fun h => ⟨κ, τ, hb, h⟩, ?_⟩
      rintro ⟨κ', τ', h1, h2⟩
      rwa [(P2135.tree_fine S.fit).once _ _ _ _ _ _ hb h1]
    | slice b n e' f' =>
      obtain ⟨B, ε, r, r', hi', hB, hn, q1, q2⟩ := hQ
      obtain ⟨⟨κ, τ, p, hb, p1, -⟩, p2, p3, -⟩ := pQ
      have hε : 0 < ε := P1311.Positive.asks (b := B) (f := true) hL.positive (List.mem_of_getElem? hi') rfl
      have hJ : JumpIs (surfaceInput y ω) (mosaicRequests c.key.requests) u i' B b n κ τ := ⟨_, _, _, hi', rfl, rfl, hε, hn, hb⟩
      have hs := side_node S hc hi' hB hJ
      rw [meets_iff E N hi hi' rfl hk hl (fun h => holds_form E.env hi' rfl rfl h hs), ends_iff S hc hi hA hf hi' hB hJ]
      simp only [Tips]
      refine and_congr (and_congr Iff.rfl ⟨fun h => ⟨κ, τ, hb, h⟩, ?_⟩) ?_
      · rintro ⟨κ', τ', h1, h2⟩
        rwa [(P2135.tree_fine S.fit).once _ _ _ _ _ _ hb h1]
      · have hnd := (P2066.facts_of S.fit).node_at (kid b n)
        have root : Rooted u (if (nd (surfaceInput y ω) (kid b n)).2.2.1 = false then .left else .right) (.chunk B ε r r') ↔ if (nd (surfaceInput y ω) (kid b n)).2.2.1 = false then e' = .start else f' = .stop := by
          by_cases h : (nd (surfaceInput y ω) (kid b n)).2.2.1 = false
          · simp only [Rooted, h, ite_true]; rw [cut_pos q1, zero_cut p2]
          · simp only [Rooted, h, ite_false, reduceCtorEq]; rw [cut_pos q2, one_cut p3]
        rw [root]
        exact ⟨fun h => ⟨_, hnd, h rfl⟩, fun ⟨p', h1, h2⟩ _ => by cases Option.some.inj (hnd.symm.trans h1); exact h2⟩
    | _ => exact jQ.elim
  | _ => exact iP.elim

end chart
end CriticalFK.P2259
