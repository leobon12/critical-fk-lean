import CriticalFK.P1855Glue
import CriticalFK.P1855Walls
import CriticalFK.P220LocalWalls
import CriticalFK.P207Stopped

/-! P1855: **the coins of the loops move the two halves of an exploration.** `Dict X e d`: in the base d over the cast X (marked sphere, height, added
field J) the callers of kind 0 are the sides of the loops of J off the central loop, and the coin e n tells whether J' has the direction of J at the loop n.
If the coins outside of Q are those of (X,e) the exploration is like (X,e) outside of Q (`outLike`); if J and J1 agree near Q and the coins inside are
those of (X1,e1), it is like (X1,e1) inside (`inLike`). -/
noncomputable section
open Set Filter Topology
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1855
open I01 K13 P1832 S10

/-- Marked sphere, height, and the added field with its loops. -/
abbrev Cast := Sphered × S10.WallSample
def wallsOf (X : Cast) : WallSystem := S10.walls false X.2.1
/-- The central loop in the chart `marks`. -/
def centre (u : Sphered) : Set Sph := frame u.1.1 '' u.1.2.1.trace
def markAt (u : Sphered) : Sph := frame u.1.1 (u.1.1.2 0)
/-- The blue and the red side of the central loop. -/
def rootSide (u : Sphered) (b : Bool) : Set Sph :=
  if (K13.markBlue u.1 ↔ b = true) then connectedComponentIn (centre u)ᶜ (markAt u) else (centre u)ᶜ \ connectedComponentIn (centre u)ᶜ (markAt u)
/-- Real field with height. -/
def realOf (u : Sphered) : PlaneField := realField ((fun _ => .inl ()),(u,fun _ _ => false))

abbrev Side0 (X : Cast) (R : Set Sph) (n : ℕ) (s : Side) : Prop := Flank (wallsOf X) (centre X.1) R n s

structure Dict (X : Cast) (e : ℕ → Bool) (d : Base) : Prop where
  rooted : Rooted (wallsOf X) (centre X.1)
  sides : ∀ R, (∃ k, Met (withBase d) k ∧ (caller (withBase d) k).kind = 0 ∧ region (bare (X.1,d)) k = R) ↔ ∃ n s, Side0 X R n s
  bit : ∀ k n s, Met (withBase d) k → (caller (withBase d) k).kind = 0 → Side0 X (region (bare (X.1,d)) k) n s →
    (caller (withBase d) k).interiorSide = (decide (s = .left) == e n)
  root : ∀ b, Met (withBase d) (rootCaller (withBase d) b) ∧ (caller (withBase d) (rootCaller (withBase d) b)).kind = 0 ∧
    region (bare (X.1,d)) (rootCaller (withBase d) b) = rootSide X.1 b
  lead : ∀ b, Lead (bare (X.1,d)) (rootCaller (withBase d) b)
  cross : ∀ k, Met (withBase d) k → ∀ R n s, Side0 X R n s → (region (bare (X.1,d)) k ∩ R).Nonempty →
    region (bare (X.1,d)) k ⊆ R ∨ R ⊆ region (bare (X.1,d)) k

/-- The loop n is strictly inside of Q. -/
def Inner (X : Cast) (Q : Set Sph) (n : ℕ) : Prop := ∃ s R, Side0 X R n s ∧ R ⊂ Q

variable {X X1 : Cast} {e f e1 : ℕ → Bool} {d d' d1 : Base} {Q : Set Sph} {m : ℕ} {t : Side}

theorem Dict.inner (hD : Dict X e d) (hQ : Side0 X Q m t) {R : Set Sph} {n : ℕ} {s : Side} (h : Side0 X R n s) (hi : Inner X Q n) : R ⊂ Q := by
  obtain ⟨s',R',h1,h2⟩ := hi
  have := h1.strict hD.rooted h hQ h2
  subst this
  obtain ⟨W,a1,a2,-⟩ := h
  obtain ⟨V,b1,b2,-⟩ := h1
  obtain rfl : W = V := Option.some.inj (a1.symm.trans b1)
  rwa [← a2, b2]

theorem smaller_eq (hD : Dict X e d) (R : Set Sph) : smaller (bare (X.1,d)) R = {P | P ⊂ R ∧ ∃ n s, Side0 X P n s} := by
  ext P
  exact and_congr_right fun _ => hD.sides P

/-- **Outside.** -/
theorem outLike (hD : Dict X e d) (hD' : Dict X f d') (hQ : Side0 X Q m t) (hf : ∀ n, ¬Inner X Q n → f n = e n)
    (hb : ¬rootSide X.1 true ⊆ Q) : OutLike (X.1,d') (X.1,d) Q := by
  have key : ∀ k k', SameCaller (bare (X.1,d')) (bare (X.1,d)) k k' → (caller (withBase d') k).kind = 0 →
      (∀ n, Inner X Q n → ¬∃ s, Side0 X (region (bare (X.1,d')) k) n s) →
      (caller (withBase d') k).interiorSide = (caller (withBase d) k').interiorSide := fun k k' h hk hn => by
    obtain ⟨n,s,hs⟩ := (hD'.sides _).1 ⟨k,h.1,hk,rfl⟩
    have hs' : Side0 X (region (bare (X.1,d)) k') n s := SameCaller.reg h ▸ hs
    rw [hD'.bit k n s h.1 hk hs, hD.bit k' n s h.2.1 (h.2.2.2.1 hk) hs', hf n fun hi => hn n hi ⟨s,hs⟩]
  refine ⟨fun b => ⟨(hD'.root b).1,(hD.root b).1,(hD'.root b).2.2.trans (hD.root b).2.2.symm,⟨fun _ => (hD.root b).2.1,fun _ => (hD'.root b).2.1⟩⟩,
    ⟨hD'.lead true,hD.lead true,by rw [(hD'.root true).2.2]; exact hb⟩,fun n n' _ _ h hR => ⟨⟨h,?_,?_,?_⟩,fun h' hk => ?_⟩,fun n n' _ _ hR h hk => ?_⟩
  · rfl
  · rw [smaller_eq hD', smaller_eq hD]
  · intro k k' h1 hk hs hmax
    refine key k k' h1 hk fun j hi ⟨s,hj⟩ => ?_
    have h2 : region (bare (X.1,d')) k ⊂ Q := hD.inner hQ hj hi
    obtain ⟨z,hz⟩ := hj.ne hD.rooted
    have h3 := (hD'.cross n h.1 _ _ _ hQ ⟨z,hs.1 hz,h2.1 hz⟩).resolve_left hR
    refine hmax Q ?_ h2
    rw [smaller_eq hD']
    exact ⟨⟨h3,hR⟩,m,t,hQ⟩
  · exact key n n' h' hk fun j hi ⟨s,hj⟩ => hR (hD.inner hQ hj hi).1
  · refine key n n' h hk fun j hi ⟨s,hj⟩ => ?_
    have := hD.inner hQ hj hi
    exact this.ne hR

theorem onRegion_le {R : Set Sph} {U : Window} (h : R ⊆ onSphere U) : onRegion R ≤ U := by
  intro z hz
  have h1 : z ∈ pt ⁻¹' R := interior_subset hz
  obtain ⟨w,hw,e⟩ := h h1
  exact (OnePoint.coe_injective e) ▸ hw

/-- Two casts look the same in the window U. -/
structure NearSame (U : Window) (X X1 : Cast) : Prop where
  field : restrictField U (realOf X.1) = restrictField U (realOf X1.1)
  loops : SameLocalWalls (onSphere U) (wallsOf X) (wallsOf X1)

/-- **Inside.** -/
theorem inLike {U : Window} (hD' : Dict X f d') (hD1 : Dict X1 e1 d1) (hN : NearSame U X X1) (hQ : Side0 X Q m t) {m1 : ℕ} {t1 : Side}
    (hQ1 : Side0 X1 Q m1 t1) (hU : closure Q ⊆ onSphere U)
    (hf : ∀ n n1 s R, Side0 X R n s → Side0 X1 R n1 s → R ⊂ Q → f n = e1 n1) : InLike (X.1,d') (X1.1,d1) Q := by
  have dj : ∀ {X : Cast} {P : Set Sph} {m : ℕ} {t : Side}, Side0 X Q m t → P ⊆ Q → Disjoint (centre X.1) P := fun h hP => by
    obtain ⟨-,-,-,h⟩ := h; exact h.mono_right hP
  have go : ∀ {P n s}, Side0 X P n s → P ⊆ Q → ∃ n1, Side0 X1 P n1 s := fun h hP =>
    h.transfer hD'.rooted hD1.rooted hN.loops ((closure_mono hP).trans hU) (dj hQ1 hP)
  have back : ∀ {P n s}, Side0 X1 P n s → P ⊆ Q → ∃ n1, Side0 X P n1 s := fun h hP =>
    h.transfer hD1.rooted hD'.rooted (P220.sameLocalWalls_symm hN.loops) ((closure_mono hP).trans hU) (dj hQ hP)
  have key : ∀ k k', SameCaller (bare (X.1,d')) (bare (X1.1,d1)) k k' → (caller (withBase d') k).kind = 0 → region (bare (X.1,d')) k ⊂ Q →
      (caller (withBase d') k).interiorSide = (caller (withBase d1) k').interiorSide := fun k k' h hk hn => by
    obtain ⟨n,s,hs⟩ := (hD'.sides _).1 ⟨k,h.1,hk,rfl⟩
    obtain ⟨n1,h1⟩ := go hs hn.1
    have h1' : Side0 X1 (region (bare (X1.1,d1)) k') n1 s := SameCaller.reg h ▸ h1
    rw [hD'.bit k n s h.1 hk hs, hD1.bit k' n1 s h.2.1 (h.2.2.2.1 hk) h1', hf n n1 s _ hs h1 hn]
  refine fun n n' _ _ h hR => ⟨⟨h,?_,?_,?_⟩,fun hne h' hk => key n n' h' hk (hR.ssubset_of_ne hne)⟩
  · have hle : onRegion (region (bare (X.1,d')) n) ≤ U := onRegion_le ((hR.trans subset_closure).trans hU)
    have := congrArg (restrictField (onRegion (region (bare (X.1,d')) n))) hN.field
    rw [P207.restrictField_trans hle le_top, P207.restrictField_trans hle le_top] at this
    exact this
  · rw [smaller_eq hD', smaller_eq hD1]
    ext P
    refine and_congr_right fun hP => ⟨fun ⟨n,s,h1⟩ => ?_,fun ⟨n,s,h1⟩ => ?_⟩
    · obtain ⟨n1,h2⟩ := go h1 (hP.1.trans hR); exact ⟨n1,s,h2⟩
    · obtain ⟨n1,h2⟩ := back h1 (hP.1.trans hR); exact ⟨n1,s,h2⟩
  · intro k k' h1 hk hs _
    exact key k k' h1 hk (hs.trans_subset hR)

end CriticalFK.P1855
#print axioms CriticalFK.P1855.outLike
#print axioms CriticalFK.P1855.inLike
