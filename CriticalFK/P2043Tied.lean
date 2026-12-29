import CriticalFK.P2043Follow
import CriticalFK.P1855Geo

/-! P2043, part 2: **addresses which are tied** (`Tied`): the branch of b from its start on is the branch of a from its start on, and all that is left lies in P. If a is tied to b, then child i of a is
tied to child i of b (`Tied.kid`), so everything below is tied (`Tied.below`); tied addresses have the same closed cells, signs, lives and sides. No probability. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2043
open CriticalFK.I01
open P1552 P1553
open P598 (kid nodeAt signOf lifeOf sideOf core below' kept)

/-- No two addresses have the same closed cell. -/
def Unique (w : Full) : Prop := ∀ a b, core .marks w.1.1 a = core .marks w.1.1 b → a = b

/-- A side has no length after the end. -/
def Dead (w : Full) : Prop := ∀ a p, nodeAt w.1.1 a = some p → ∀ k (t : ℝ≥0), lifeOf p ≤ t → sideOf p k t = 0

theorem core_kid (w : Full) (a : S12.Address) (i : ℕ) : core .marks w.1.1 (kid a i) ⊆ core .marks w.1.1 a := P1855.core_kid w.1.1 a i

theorem core_remnant {w : Full} {V : Visits} (h : Good w V) (hF : Finish w V) (a : S12.Address) :
    core .marks w.1.1 a = remnant w.2 (V a).caller (V a).goal (V a).start := by
  refine (hF.whole a).antisymm ?_
  have e := rest_eq h a 0
  rw [add_zero] at e
  rw [← e]
  have hc : IsClosed (core .marks w.1.1 a) := by
    have : core .marks w.1.1 a = _ := (h.tour.2 a).2.1
    rw [this]; exact isClosed_closure
  exact closure_minimal (iUnion₂_subset fun i _ => core_kid w a i) hc

section Two
variable {W P O : Window} {w w' : Full} {V V' : Visits}

/-- The address b follows the address a from the start on, inside P. -/
structure Tied (P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) (a b : S12.Address) : Prop where
  follow : ∃ m k H, Follow P O w V (V a).caller (V a).goal (V a).start w' V' m k (V' b).start H b
  inside : core .marks w.1.1 a ⊆ onSphere P

theorem exists_tied (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hR : Near W P O w V w' V') (hPO : onSphere P ⊆ onSphere O)
    (hPW : onSphere P ⊆ onSphere W) {a : S12.Address} (ha : core .marks w.1.1 a ⊆ onSphere P) : ∃ b, Tied P O w V w' V' a b := by
  obtain ⟨m,k,γ₀,H,b,hf⟩ := follow h h' hF hR hPO hPW le_rfl (hF.starts a) (by rwa [← core_remnant h hF])
  obtain ⟨r,ρ,M⟩ := hf.meet 0 hf.pos
  have s0 := hf.self le_rfl hf.pos
  have s1 := hf.covers 0 hf.pos
  simp only [add_zero] at s0 s1 M
  have e := (hR.breaks _ _ _ _ _ _ _ _ M a b s0 s1).1.1 rfl
  subst e
  exact ⟨b,⟨m,k,H,hf⟩,ha⟩

section One
variable {a b : S12.Address}

/-- What is read from tied addresses. -/
structure Read (P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) (a b : S12.Address) (H : ℝ≥0) : Prop where
  pos : 0 < H
  look : Look O w.2 (V a).caller w'.2 (V' b).caller
  targets : ∀ i, P598.localTarget w.2.1 (V a).caller P i = P598.localTarget w'.2.1 (V' b).caller P i
  aim : P1553.aim w.2 (V a).caller (V a).goal = P1553.aim w'.2 (V' b).caller (V' b).goal
  life : P1552.life w.2 (V a).caller (V a).goal = (((V a).start + H : ℝ≥0) : ℝ≥0∞)
  life' : P1552.life w'.2 (V' b).caller (V' b).goal = (((V' b).start + H : ℝ≥0) : ℝ≥0∞)
  track : ∀ x < H, P1552.track w'.2 (V' b).caller (V' b).goal ((V' b).start + x) = P1552.track w.2 (V a).caller (V a).goal ((V a).start + x)
  sides : ∀ σ, ∀ x < H, side w.2 (V a).caller (V a).goal σ ((V a).start + x) = side w'.2 (V' b).caller (V' b).goal σ ((V' b).start + x)
  jumps : ∀ σ, ∀ x < H, 0 < x → P1552.jump w.2 (V a).caller (V a).goal σ ((V a).start + x) = P1552.jump w'.2 (V' b).caller (V' b).goal σ ((V' b).start + x)
  pieces : ∀ σ, ∀ x < H, 0 < x → P1552.jump w.2 (V a).caller (V a).goal σ ((V a).start + x) ≠ 0 →
    closure (piece w.2 (V a).caller (V a).goal σ ((V a).start + x)) = closure (piece w'.2 (V' b).caller (V' b).goal σ ((V' b).start + x))
  cut : ∀ i x σ, (V a).Cut w.2.1 i ((V a).start + x,σ) ↔ (V' b).Cut w'.2.1 i ((V' b).start + x,σ)
  zero : (V a).start = 0 ↔ (V' b).start = 0
  positive : (V a).positive = (V' b).positive
  up : (V a).up = (V' b).up

theorem Tied.read (hT : Tied P O w V w' V' a b) (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V') (hR : Near W P O w V w' V')
    (hPW : onSphere P ⊆ onSphere W) : ∃ H, Read P O w V w' V' a b H := by
  obtain ⟨m,k,H,hf⟩ := hT.follow
  have ho := hf.own h' hF hF'
  have hP := hT.inside
  rw [core_remnant h hF] at hP
  obtain ⟨c1,-⟩ := hf.covers 0 hf.pos
  obtain ⟨r,ρ,M⟩ := hf.meet 0 hf.pos
  have s0 := hf.self le_rfl hf.pos
  have s1 := hf.covers 0 hf.pos
  simp only [add_zero] at s0 s1 M
  obtain ⟨-,b2,b3⟩ := hR.breaks _ _ _ _ _ _ _ _ M a b s0 s1
  have q1 := fun σ x (hx : x < H) h0 => jump_eq hF hF' hf ho hx h0 σ
  have q2 := fun σ x (hx : x < H) h0 (hj : P1552.jump w.2 (V a).caller (V a).goal σ ((V a).start + x) ≠ 0) => piece_eq hR hPW hP hf ho hx h0 hj
  subst c1
  exact ⟨H,hf.pos,hf.look,hf.targets,hf.aim.trans ho.aim.symm,hf.life,ho.life,ho.track,fun σ => hf.sides hF hF' ho σ,q1,q2,cut_iff hF hF' hf ho,hf.zero,b2,b3⟩

variable {H : ℝ≥0}

/-- A cut of a, as a time after the start. -/
theorem cut_time {U : K13.Visit} {D : K13.Data} {i : ℕ} {u : ℝ≥0} {σ : S07.Side} (h : U.Cut D.1 i (u,σ)) : ∃ x, 0 < x ∧ u = U.start + x := by
  obtain ⟨x,hx⟩ := exists_add_of_le h.1.2.le
  exact ⟨x,pos_of_lt_add_right (hx ▸ h.1.2),hx⟩

theorem Read.kid_core (hr : Read P O w V w' V' a b H) (h : Good w V) (h' : Good w' V') (i : ℕ) :
    core .marks w.1.1 (kid a i) = core .marks w'.1.1 (kid b i) := by
  obtain ⟨⟨u,σ⟩,hc,-⟩ := h.tour.1.children a i
  obtain ⟨x,h0,rfl⟩ := cut_time hc
  have hx : x < H := (time_iff hr.life x).1 hc.1.1.2.1
  rw [h.births.core _ _ _ _ hc, h'.births.core _ _ _ _ ((hr.cut i x σ).1 hc)]
  exact hr.pieces σ x hx h0 hc.1.1.2.2

/-- **Tied addresses have the same closed cell.** -/
theorem Read.core (hr : Read P O w V w' V' a b H) (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V') :
    core .marks w.1.1 a = P598.core .marks w'.1.1 b := by
  have e : ∀ {w : Full} {V : Visits} (h : Good w V) (hF : Finish w V) (a : S12.Address), P598.core .marks w.1.1 a = closure (⋃ i, P598.core .marks w.1.1 (kid a i)) := fun {w V} h hF a => by
    refine subset_antisymm ?_ (closure_minimal (iUnion_subset fun i => core_kid w a i) ?_)
    · have e := rest_eq h a 0
      rw [add_zero] at e
      rw [core_remnant h hF, ← e]
      exact closure_mono (iUnion₂_subset fun i _ => subset_iUnion (fun i => P598.core .marks w.1.1 (kid a i)) i)
    · rw [core_remnant h hF]; exact isClosed_closure
  rw [e h hF, e h' hF']
  simp only [hr.kid_core h h']

/-- **Child i of a is tied to child i of b.** -/
theorem Tied.kid (hT : Tied P O w V w' V' a b) (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V') (hR : Near W P O w V w' V')
    (hPO : onSphere P ⊆ onSphere O) (hPW : onSphere P ⊆ onSphere W) (hU : Unique w') (i : ℕ) : Tied P O w V w' V' (kid a i) (kid b i) := by
  obtain ⟨H,hr⟩ := hT.read h h' hF hF' hR hPW
  obtain ⟨c,hc⟩ := exists_tied h h' hF hR hPO hPW ((core_kid w a i).trans hT.inside)
  obtain ⟨K,hk⟩ := hc.read h h' hF hF' hR hPW
  rwa [hU c (P598.kid b i) ((hk.core h h' hF hF').symm.trans (hr.kid_core h h' i))] at hc

/-- **Everything below is tied.** -/
theorem Tied.below (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V') (hR : Near W P O w V w' V')
    (hPO : onSphere P ⊆ onSphere O) (hPW : onSphere P ⊆ onSphere W) (hU : Unique w') (e : S12.Address) :
    ∀ a b, Tied P O w V w' V' a b → Tied P O w V w' V' (below' a e) (below' b e) := by
  induction e with
  | nil => intro a b hT; rwa [below_nil, below_nil]
  | cons i e ih => intro a b hT; rw [below_cons, below_cons]; exact ih _ _ (hT.kid h h' hF hF' hR hPO hPW hU i)

/-- Signs, life and sides of tied nodes. -/
theorem Read.node (hr : Read P O w V w' V' a b H) (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V') (hR : Near W P O w V w' V')
    (hT : Tied P O w V w' V' a b) (hD : Dead w) (hD' : Dead w') {p q : S12.PrimaryNode}
    (hp : nodeAt w.1.1 a = some p) (hq : nodeAt w'.1.1 b = some q) :
    signOf p = signOf q ∧ lifeOf p = lifeOf q ∧ (∀ k t, sideOf p k t = sideOf q k t) ∧ ∀ i, kept p 0 i = kept q 0 i := by
  obtain ⟨p₀,hp₀,hs⟩ := node_shows h.tour a
  obtain ⟨q₀,hq₀,hs'⟩ := node_shows h'.tour b
  obtain rfl := Option.some.inj (hp₀.symm.trans hp)
  obtain rfl := Option.some.inj (hq₀.symm.trans hq)
  have l1 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < lifeOf p₀ ↔ t < H := fun t => (shows_life hs t).trans (time_iff hr.life t)
  have l2 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < lifeOf q₀ ↔ t < H := fun t => (shows_life hs' t).trans (time_iff hr.life' t)
  have e0 : ((V a).positive,(V a).up) = ((V' b).positive,(V' b).up) := by rw [hr.positive, hr.up]
  refine ⟨hs.sign.trans (e0.trans hs'.sign.symm),?_,fun k t => ?_,fun i => ?_⟩
  · exact le_antisymm (ENNReal.le_of_forall_nnreal_lt fun t ht => ((l2 t).2 ((l1 t).1 ht)).le)
      (ENNReal.le_of_forall_nnreal_lt fun t ht => ((l1 t).2 ((l2 t).1 ht)).le)
  · by_cases ht : t < H
    · rw [shows_sides hs, shows_sides hs']; exact hr.sides _ t ht
    · rw [hD a p₀ hp k t (not_lt.1 fun x => ht ((l1 t).1 x)), hD' b q₀ hq k t (not_lt.1 fun x => ht ((l2 t).1 x))]
  · have a0 := (time_iff hr.life 0).2 hr.pos
    have b0 := (time_iff hr.life' 0).2 hr.pos
    rw [kept_eq hs hF a0, kept_eq hs' hF' b0]
    rw [add_zero] at a0 b0 ⊢
    rw [add_zero]
    have hP := hT.inside
    rw [core_remnant h hF] at hP
    refine hR.rims _ _ _ _ _ _ ⟨⟨a,rfl⟩,⟨b,rfl⟩,hr.look,a0,b0,hP,?_,fun x => (time_iff hr.life x).trans (time_iff hr.life' x).symm,
      fun x hx => (hr.track x ((time_iff hr.life x).1 hx)).symm,fun σ x hx => hr.sides σ x ((time_iff hr.life x).1 hx),hr.aim,hr.targets⟩ i
    rw [← core_remnant h hF, ← core_remnant h' hF']; exact hr.core h h' hF hF'

end One
end Two

end CriticalFK.P2043
#print axioms CriticalFK.P2043.Tied.below
#print axioms CriticalFK.P2043.Read.node
