import CriticalFK.P2275Visit

/-! P2275, part 5: **the induction over the addresses** (`first_alike`). `State a`: the visits of a correspond (`Like`), the rim of the caller misses the balls, so do the frontiers of the pieces up to the start, and a ball which misses
the cell of a is safe. With `Held` for a all balls are safe, so the whole branches correspond (`State.whole`), and all children have their `State` (`State.kid`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding jump
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2275
open CriticalFK.S15 CriticalFK.I01
open K13 (Data Visit Met)
open P1552 (Full Visits Visited life track side jump piece)
open P1553 (aim height)
open P1602 (shellSphere MovedCaller)
open P1899 (ratio noArea RimAlike SameCell FirstAlike)
open P1991 (Fine Down)
open P2028 (Shared Callers Held ball RunAlike)
open P598 (core kid nodeAt)

/-- The region of a caller. -/
abbrev reg (r : Full) (n : ℕ) : Set Sph := S11.callerRegion (K13.alone r.2.1) 0 n

variable {c : GridCode} {i : ℕ} {S : Finset ℂ} {ρ : ℝ} {r r' : Full} {V V' : Visits}

/-- **All that is used of the two explorations.** -/
structure Both (c : GridCode) (i : ℕ) (S : Finset ℂ) (ρ : ℝ) (r : Full) (V : Visits) (r' : Full) (V' : Visits) : Prop where
  fine : Fine r V
  fine' : Fine r' V'
  forks : ∀ n, Met r.2.1 n → Fork r.2 n
  forks' : ∀ n, Met r'.2.1 n → Fork r'.2 n
  callers : Callers c i S ρ r r'
  mates : ∀ n n', Met r.2.1 n → Met r'.2.1 n' → ((K13.caller r'.2.1 n').kind = 0 ↔ (K13.caller r.2.1 n).kind = 0) → reg r' n' = shellSphere c ⁻¹' reg r n →
    MovedCaller c (P598.caller r.2.1 n) (P598.caller r'.2.1 n')
  radius : 0 < ρ

theorem ball_nonempty (h : 0 < ρ) (s : ℂ) : (ball c ρ s).Nonempty := ⟨_,mem_image_of_mem _ (mem_image_of_mem _ (Metric.mem_closedBall_self h.le))⟩

/-- **The state of an address.** -/
structure State (c : GridCode) (i : ℕ) (S : Finset ℂ) (ρ : ℝ) (r r' : Full) (U U' : Visit) : Prop where
  like : Like c i r r' U U'
  rim : ∀ s ∈ S, Disjoint (frontier (reg r U.caller)) (ball c ρ s)
  early : ∀ s ∈ S, ∀ σ (u : ℝ≥0), 0 < u → u ≤ U.start → jump r.2 U.caller U.goal σ u ≠ 0 → Disjoint (frontier (piece r.2 U.caller U.goal σ u)) (ball c ρ s)
  place : ∀ s ∈ S, Disjoint (ball c ρ s) (closure ((K13.quantum r.2.1 U.caller).embed '' U.part)) → Safe r.2 U.caller U.goal (ball c ρ s)

theorem pre_closure (c : GridCode) (A : Set Sph) : closure (shellSphere c ⁻¹' A) = shellSphere c ⁻¹' closure A := P1991.closure_move (P1897.rad_ne c) A

theorem same_cell {A A' : Set Sph} (h : A' = shellSphere c ⁻¹' A) : A = shellSphere c '' A' := by
  have := (P1991.move (P1602.shellShift c) (P1899.size c) (P1897.rad_ne c)).surjective
  rw [P1991.move_coe] at this
  rw [h]; exact (image_preimage_eq A this).symm

/-- **Two fresh visits.** -/
theorem fresh_state {U U' : Visit} {n n' : ℕ} {p u u' : Bool} {x x' : Sph} (h : U.Enters r.2.1 n p u x) (h' : U'.Enters r'.2.1 n' p u' x') (hu : u' = u)
    (hx : shellSphere c x' = x) (hM : MovedCaller c (P598.caller r.2.1 n) (P598.caller r'.2.1 n')) (hR : reg r' n' = shellSphere c ⁻¹' reg r n)
    (hb : ∀ s ∈ S, Disjoint (frontier (reg r n)) (ball c ρ s)) : State c i S ρ r r' U U' := by
  obtain ⟨rfl,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  obtain ⟨rfl,k2,k3,k4,k5,k6,k7,k8,k9⟩ := h'
  refine ⟨⟨hM,k2.trans h2.symm,by rw [k3, h3, mul_zero],k6.trans h6.symm,k7.trans (hu.trans h7.symm),k5.trans h5.symm,fun _ => ⟨h8,k8,by rw [h9, k9, hx]⟩,?_⟩,hb,
    fun s _ σ v h0 hv => ?_,fun s _ hd => .inl ?_⟩
  · rw [h4, k4, ← pre_closure]; exact congrArg closure hR
  · rw [h3] at hv; exact absurd h0 (not_lt.2 hv)
  · rw [h4] at hd; exact hd

section Step
variable (B : Both c i S ρ r V r' V')
include B

/-- **One address**: shared ends, and sides which correspond up to the start. -/
theorem State.start {a a' : S12.Address} (h : State c i S ρ r r' (V a) (V' a')) : Shared c i r r' (V a).caller (V' a').caller ∧
    ∀ u ≤ (V a).start, ∀ σ, side r'.2 (V' a').caller (V a).goal σ (unit i * u) = unit i * side r.2 (V a).caller (V a).goal σ u := by
  obtain ⟨h1,h2⟩ := B.callers V V' B.fine.tour B.fine'.tour _ _ ⟨a,rfl⟩ ⟨a',rfl⟩ h.like.moved h.rim
  exact ⟨h1,fun u hu σ => ((h2 _ _ (B.fine.finish.starts a) fun v σ h0 hv hj s hs => h.early s hs σ v h0 hv hj).side u hu σ).trans (div_ratio i _)⟩

theorem State.whole {a a' : S12.Address} (h : State c i S ρ r r' (V a) (V' a')) (hs : ∀ s ∈ S, Safe r.2 (V a).caller (V a).goal (ball c ρ s)) :
    Whole c i r r' (V a).caller (V' a').caller (V a).goal := by
  obtain ⟨h1,h2⟩ := B.callers V V' B.fine.tour B.fine'.tour _ _ ⟨a,rfl⟩ ⟨a',rfl⟩ h.like.moved h.rim
  have m := P1991.tour_met B.fine.tour.1 a
  refine whole_of B.fine B.fine' ⟨a,rfl⟩ ⟨a',rfl⟩ (B.forks _ m) (B.forks' _ (P1991.tour_met B.fine'.tour.1 a')) h1 (zero_le.trans_lt (B.fine.finish.starts a)) fun T hT => ?_
  exact h2 _ T hT fun v σ h0 hv hj s hs' => (hs s hs').clear (B.forks _ m) h0 (lt_of_le_of_lt (by exact_mod_cast hv) hT) hj

/-- **A held address is safe.** -/
theorem State.safe {a a' : S12.Address} (h : State c i S ρ r r' (V a) (V' a')) (hH : ∀ s ∈ S, Held r.1.1 (ball c ρ s) a) :
    ∀ s ∈ S, Safe r.2 (V a).caller (V a).goal (ball c ρ s) := fun s hs =>
  (held_safe B.fine (B.forks _ (P1991.tour_met B.fine.tour.1 a)) (hH s hs)).elim (h.place s hs) id

/-- **The children.** -/
theorem State.kid {a : S12.Address} (h : State c i S ρ r r' (V a) (V' a)) (hs : ∀ s ∈ S, Safe r.2 (V a).caller (V a).goal (ball c ρ s)) (l : ℕ) :
    State c i S ρ r r' (V (K13.kid a l)) (V' (K13.kid a l)) := by
  have F := B.fine
  have F' := B.fine'
  have W := h.whole B hs
  have Sh := (h.start B).1
  have L := h.like
  have m := P1991.tour_met F.tour.1 a
  have m' := P1991.tour_met F'.tour.1 a
  have K := B.forks _ m
  obtain ⟨⟨t,σ⟩,hcut,k,hc,hch⟩ := F.tour.1.children a l
  obtain ⟨j',hcut',k',hc',hch'⟩ := F'.tour.1.children a l
  obtain rfl := K13.cut_unique (cut_like W L hcut) hcut'
  obtain ⟨⟨h0,h1,h2⟩,-⟩ := hcut.1
  change (t : ℝ≥0∞) < life r.2 (V a).caller (V a).goal at h1
  change jump r.2 (V a).caller (V a).goal σ t ≠ 0 at h2
  have hj := W.jump t σ h0 h1
  have hp := W.piece t σ h0 h1 h2
  have ht := W.track t h1
  have e := P1991.piece_eq hc
  have e' := P1991.piece_eq hc'
  rw [L.goal, hp] at e'
  have hpos : 0 < jump r'.2 (V' a).caller (V' a).goal σ (unit i * t) ↔ 0 < jump r.2 (V a).caller (V a).goal σ t := by
    rw [L.goal, hj]; exact mul_pos_iff_of_pos_left (unit_real i)
  have hclear : ∀ s ∈ S, Disjoint (frontier (piece r.2 (V a).caller (V a).goal σ t)) (ball c ρ s) := fun s hs' => (hs s hs').clear K h0 h1 h2
  have hbits : (V' (K13.kid a l)).up = (V (K13.kid a l)).up := by
    have s1 := F.sign hcut
    have s2 := F'.sign hcut'
    simp only [hpos] at s2
    exact congrArg Prod.snd (s2.trans s1.symm)
  dsimp only at hch hch'
  rw [← e] at hch
  rw [← e'] at hch'
  change if 0 < jump r.2 (V a).caller (V a).goal σ t then _ else _ at hch
  change if 0 < jump r'.2 (V' a).caller (V' a).goal σ (unit i * t) then _ else _ at hch'
  have htr : shellSphere c ((K13.quantum r'.2.1 (V' a).caller).embed (((V' a).branch r'.2.1).exploration.geometry.trunk (unit i * t))) =
      (K13.quantum r.2.1 (V a).caller).embed (((V a).branch r.2.1).exploration.geometry.trunk t) := by
    have : shellSphere c (track r'.2 (V' a).caller (V' a).goal (unit i * t)) = track r.2 (V a).caller (V a).goal t := by rw [L.goal]; exact ht
    exact this
  -- a fresh child
  have fresh : ∀ {n n' : ℕ} {p : Bool} {u u' : Bool} {x x' : Sph}, K13.Names r.2.1 (piece r.2 (V a).caller (V a).goal σ t) p n →
      K13.Names r'.2.1 (shellSphere c ⁻¹' piece r.2 (V a).caller (V a).goal σ t) p n' → (V (K13.kid a l)).Enters r.2.1 n p u x → (V' (K13.kid a l)).Enters r'.2.1 n' p u' x' →
      shellSphere c x' = x → State c i S ρ r r' (V (K13.kid a l)) (V' (K13.kid a l)) := by
    intro n n' p u u' x x' n1 n1' e1 e1' hx
    have hR : reg r' n' = shellSphere c ⁻¹' reg r n := by unfold reg; rw [n1.1.2.2, n1'.1.2.2]
    refine fresh_state e1 e1' (e1'.up.symm.trans (hbits.trans e1.up)) hx (B.mates n n' n1.1.1 n1'.1.1 (n1'.1.2.1.trans n1.1.2.1.symm) hR) hR fun s hs' => ?_
    unfold reg; rw [n1.1.2.2]; exact hclear s hs'
  by_cases hq : 0 < jump r.2 (V a).caller (V a).goal σ t
  · rw [ite_eq_left hq] at hch
    rw [ite_eq_left (hpos.2 hq)] at hch'
    obtain ⟨n,n1,n2⟩ := hch
    obtain ⟨n',n1',n2'⟩ := hch'
    exact fresh n1 n1' n2 n2' htr
  rw [ite_eq_right hq] at hch
  rw [ite_eq_right (mt hpos.1 hq)] at hch'
  have hD : Down r.2 (V a).caller (V a).goal σ t := ⟨h0,h1,lt_of_le_of_ne (not_lt.1 hq) h2⟩
  have hst : ∀ q, (V' a).Stays r'.2.1 (unit i * t,σ) q ↔ (V a).Stays r.2.1 (t,σ) q := stays_like W L (fun τ q => height_scaled F F' m m' Sh _ τ q) t σ
  simp only [hst] at hch'
  by_cases hx : ∃ q, (V a).Stays r.2.1 (t,σ) q
  · rw [ite_eq_left hx] at hch hch'
    have hg := (P1991.passes_iff (V a) σ t _).1 (Nat.sInf_mem hx)
    have hg' : P1991.Passes r.2 (V a).caller (V a).goal σ t (sInf {q | (V a).Stays r.2.1 (t,σ) q}) := hg
    rw [hch, hch']
    generalize sInf {q | (V a).Stays r.2.1 (t,σ) q} = g at hg'
    refine ⟨⟨L.moved,rfl,rfl,rfl,rfl,rfl,fun hf => (by cases hf),?_⟩,h.rim,fun s hs' τ u h3 h4 h5 => (hs s hs').early K hD hg' h3 h4 h5,fun s hs' hd => ?_⟩
    · show closure ((K13.quantum r'.2.1 (V' a).caller).embed '' (k'.chart '' Metric.ball 0 1)) = shellSphere c ⁻¹' closure ((K13.quantum r.2.1 (V a).caller).embed '' (k.chart '' Metric.ball 0 1))
      rw [← e, ← e', pre_closure]
    · change Disjoint _ (closure ((K13.quantum r.2.1 (V a).caller).embed '' (k.chart '' Metric.ball 0 1))) at hd
      rw [← e] at hd
      refine ((hs s hs').keep K hD hg').resolve_right fun hk => ?_
      obtain ⟨z,hz⟩ := ball_nonempty (c := c) B.radius s
      exact disjoint_left.1 hd hz (subset_closure (hk hz))
  · rw [ite_eq_right hx] at hch hch'
    obtain ⟨n,n1,n2⟩ := hch
    obtain ⟨n',n1',n2'⟩ := hch'
    exact fresh n1 n1' n2 n2' htr

/-- The state gives the cell. -/
theorem State.cell {a : S12.Address} (h : State c i S ρ r r' (V a) (V' a)) : SameCell c r.1.1 r'.1.1 a := by
  refine same_cell ?_
  have e1 : core .marks r.1.1 a = _ := (B.fine.tour.2 a).2.1
  have e2 : core .marks r'.1.1 a = _ := (B.fine'.tour.2 a).2.1
  rw [e1, e2]; exact h.like.cell

/-- **The first addresses**, from the two roots. -/
theorem first_alike {m : ℕ} (hH : ∀ a, Encodable.encode a < m → ∀ s ∈ S, Held r.1.1 (ball c ρ s) a)
    (h0 : Encodable.encode ([] : S12.Address) < m → State c i S ρ r r' (V []) (V' [])) (h1 : Encodable.encode ([0] : S12.Address) < m → State c i S ρ r r' (V [0]) (V' [0])) :
    FirstAlike c i m r.1.1 r'.1.1 := by
  have key : ∀ a, Encodable.encode a < m → State c i S ρ r r' (V a) (V' a) := by
    refine K13.address_cases _ h0 h1 fun a l ih h => ?_
    have ha := (P1991.encode_kid a l).trans_lt h
    exact (ih ha).kid B ((ih ha).safe B (hH a ha)) l
  intro a ha
  have X := key a ha
  have hs := X.safe B (hH a ha)
  have F := B.fine
  have F' := B.fine'
  have m := fun b => P1991.tour_met F.tour.1 b
  have m' := fun b => P1991.tour_met F'.tour.1 b
  refine ⟨X.cell B,?_,fun l => ⟨(X.kid B hs l).cell B,fun p p' hp hp' => ?_⟩⟩
  · obtain ⟨p,hp,h2⟩ := (F.tour.2 a).1
    obtain ⟨p',hp',h2'⟩ := (F'.tour.2 a).1
    rw [show nodeAt r.1.1 a = some p from hp, show nodeAt r'.1.1 a = some p' from hp']
    exact congrArg some (node_alike F F' (m a) (m' a) (X.start B).1 X.like (X.whole B hs) h2 h2')
  · have Y := X.kid B hs l
    obtain ⟨q,hq,h2⟩ := (F.tour.2 (K13.kid a l)).1
    obtain ⟨q',hq',h2'⟩ := (F'.tour.2 (K13.kid a l)).1
    obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
    obtain rfl : p' = q' := Option.some.inj (hp'.symm.trans hq')
    obtain ⟨y1,y2⟩ := Y.start B
    exact rim_alike F F' (m _) (m' _) y1 Y.like y2 h2 h2'
end Step

end CriticalFK.P2275
#print axioms CriticalFK.P2275.first_alike
