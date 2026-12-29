import CriticalFK.P2225Place
import CriticalFK.P2132Plan

/-! P2225: `P2132.Gap2`. The rim of a sweep: every label on it is made at one step of the sweep (`Stand`), two places on one loop belong to one step (`same_step`), and then
their positions and the numbers of their triangles grow together (`Stand.gap`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2225
open I01 S03 P1856 P2051 P2132 P872 P1649 P2129

variable {S : Scene}

/-- The label v stands on the side s at position p at the end L, and it is made at step l < L at position q. -/
structure Stand (x : PalmSample) (n : S12.Address) (L : ℕ) (s : F14.Side) (p v : ℕ) (l : ℕ) (e : Ev x) (σ : F14.Side) (runs : List ℕ) (q : ℕ) : Prop where
  lt : l < L
  born : Born x n l e σ runs q v
  fin : Pl x n L s p v

section one
variable {x : PalmSample} {n : S12.Address} {L l l' : ℕ} {s s' σ σ' : F14.Side} {p p' q q' v v' : ℕ} {e e' : Ev x} {runs runs' : List ℕ}
  {z : PeelState (mp x)} {φ : Fin (facePanel x.2.1 z e).length → Bool → ST1.Flag (ST4.size x.1)} {R : Fin (facePanel x.2.1 z e).length → ℕ}

abbrev lab (x : PalmSample) (t : ST1.Flag (ST4.size x.1)) : ℕ := sideNumber (M := mp x) (.inr (triangleOf (mp x) t))

/-- The triangle of a label which is made by the ring. -/
theorem RingAt.flag (G : RingAt x n l z e σ runs φ R) (B : Born x n l e' σ' runs' q v) {t} (ht : lab x t = v) :
    ∃ j c, t = φ j c ∧ (facePanel x.2.1 z e).outerBase j = true ∧ R j = rk σ runs.length q ∧ q + 1 < runs.length ∧ σ' = σ := by
  cases G.trace.symm.trans B.trace
  cases G.face.symm.trans B.face
  obtain ⟨j, h1, h2, h3⟩ := G.base q v B.lt B.pl
  obtain ⟨c, hc⟩ := on_ring G.ring h2 ht
  exact ⟨j, c, hc, h1, h3, B.lt, rfl⟩

theorem le_step (H : Alive x n) (A : Stand x n L s p v l e σ runs q) (B : Stand x n L s' p' v' l' e' σ' runs' q') {t t'} (ht : lab x t = v) (ht' : lab x t' = v')
    (h : (loops (mp x)).Reachable t t') : l ≤ l' := by
  by_contra hl
  obtain ⟨z, φ, R, G⟩ := A.born.ringAt H
  obtain ⟨j, c, h1, -⟩ := G.flag A.born ht
  obtain ⟨w⟩ := h
  obtain ⟨k, d, h2, -⟩ := walk G.ring w h1
  have h3 : (facePanel x.2.1 z e).label k = some v' := by rw [G.ring.label k d, ← h2, ← ht']
  exact G.off h3 (Bd.mid H (show l' + 1 ≤ l by omega) A.lt.le (B.born.pl.bd H) (B.fin.bd H))

/-- **One loop, one step.** -/
theorem same_step (H : Alive x n) (A : Stand x n L s p v l e σ runs q) (B : Stand x n L s' p' v' l' e' σ' runs' q') {t t'} (ht : lab x t = v) (ht' : lab x t' = v')
    (h : (loops (mp x)).Reachable t t') : l = l' := le_antisymm (le_step H A B ht ht' h) (le_step H B A ht' ht h.symm)

theorem Stand.moved (H : Alive x n) (hL : ∃ w, mosaicState x n L = some w) (A : Stand x n L s p v l e σ runs q) :
    (s = σ ∨ p = 0) ∧ q + P965.sideLen x n L σ = p + P965.sideLen x n (l+1) σ :=
  have h := P2225.moved H A.lt hL A.born.pl A.fin
  ⟨h.1, h.2.1⟩

/-- Triangles of one ring: the numbers grow at least as fast as the positions. -/
theorem order (G : RingAt x n l z e σ runs φ R) {i j : Fin (facePanel x.2.1 z e).length} {d : ℕ} (hi : (facePanel x.2.1 z e).outerBase i = true)
    (hj : (facePanel x.2.1 z e).outerBase j = true) (hi' : R i = rk σ runs.length q) (hj' : R j = rk σ runs.length q') (h : q' = q + d) (hq : q' + 1 < runs.length) :
    if σ = .left then i.val + d ≤ j.val else j.val + d ≤ i.val := by
  unfold rk at hi' hj'
  split_ifs with hs
  · rw [ite_eq_left hs] at hi' hj'
    exact rank_gap G.ranks hi d j hj (by omega)
  · rw [ite_eq_right hs] at hi' hj'
    exact rank_gap G.ranks hj d i hi (by omega)
end one

/-- The places of the rim of a sweep. -/
theorem places (hF : S.Fit) {k : ℕ} (hk : IsSweep S k) : ∃ (n : S12.Address) (L : ℕ), Alive S.real.sample n ∧ (∃ w, mosaicState S.real.sample n L = some w) ∧
    ∀ y p t, At S (k,y) p t → (y = 0 ∨ y = 1) ∧ ∃ l e σ runs q, Stand S.real.sample n L (P1793.sd y) p (label S t) l e σ runs q := by
  obtain ⟨n, a, b, hk⟩ := hk
  obtain ⟨i, N⟩ := num_of_request hk
  obtain ⟨z, w, W⟩ := N.swept hF
  refine ⟨n, _, W.alive, ⟨w, W.after⟩, fun y p t h => ?_⟩
  have h1 : (label S t,p) ∈ port S k true y := by
    have h2 := h.2
    unfold P2051.rim at h2
    rw [show S.piece (k,y).1 = _ from N.piece] at h2
    rw [N.ports]
    simpa [P865.request_eq] using h2
  obtain ⟨hy, h2, h3⟩ := (W.out y _ p).1 h1
  have h4 : Pl S.real.sample n _ (P1793.sd y) p (label S t) := (pl_iff W.after).2 h2
  obtain ⟨l, e, σ, runs, q, -, h5, h6⟩ := born_exists W.alive W.lt.le (fun ⟨z', hz', h⟩ => h3 (by cases W.before.symm.trans hz'; exact h)) (h4.bd W.alive)
  exact ⟨hy, l, e, σ, runs, q, h5, h6, h4⟩

/-- **Three places** p₀ ≤ p ≤ p' of one loop on one rim: the numbers of their triangles in the ring stand in this order, or in the opposite one. -/
theorem three (hF : S.Fit) {k y : ℕ} (hk : IsSweep S k) {p₀ p p' t₀ t t'} (a₀ : At S (k,y) p₀ t₀) (a : At S (k,y) p t) (a' : At S (k,y) p' t') (h : p₀ ≤ p) (h' : p ≤ p')
    (g : Same S t₀ t) (g' : Same S t t') : ∃ (N i₀ i i' : ℕ), i₀ < N ∧ i < N ∧ i' < N ∧ ((i₀ + p ≤ i + p₀ ∧ i + p' ≤ i' + p) ∨ (i + p ≤ i₀ + p₀ ∧ i' + p' ≤ i + p)) ∧
      (∀ M, Within S M t₀ t → Cyc N i₀ i M) ∧ ∀ M, Within S M t t' → Cyc N i i' M := by
  obtain ⟨n, L, H, hL, P⟩ := places hF hk
  obtain ⟨-, l, e, σ, runs, q, A⟩ := P y p t a
  obtain ⟨-, l₀, e₀, σ₀, runs₀, q₀, A₀⟩ := P y p₀ t₀ a₀
  obtain ⟨-, l', e', σ', runs', q', A'⟩ := P y p' t' a'
  obtain rfl := same_step H A₀ A rfl rfl g
  obtain rfl := same_step H A A' rfl rfl g'
  obtain ⟨z, φ, R, G⟩ := A.born.ringAt H
  obtain ⟨i, c, h1, h2, h3, h4, -⟩ := G.flag A.born rfl
  obtain ⟨i₀, c₀, h1₀, h2₀, h3₀, h4₀, rfl⟩ := G.flag A₀.born rfl
  obtain ⟨i', c', h1', h2', h3', h4', rfl⟩ := G.flag A'.born rfl
  have m := (A.moved H hL).2
  have m₀ := (A₀.moved H hL).2
  have m' := (A'.moved H hL).2
  have o₀ := order G h2₀ h2 h3₀ h3 (d := p - p₀) (by omega) h4
  have o' := order G h2 h2' h3 h3' (d := p' - p) (by omega) h4'
  have way : ∀ {u u' : Fl S} {j j' b b'} (_ : u = φ j b) (_ : u' = φ j' b') (M : ℕ), Within S M u u' → Cyc (facePanel S.real.sample.2.1 z e).length j j' M := by
    rintro u u' j j' b b' hu hu' M ⟨w, hw⟩
    obtain ⟨k, d, h5, h6⟩ := walk G.ring w hu
    obtain ⟨rfl, -⟩ := G.ring.inj _ _ _ _ (hu'.symm.trans h5)
    unfold Cyc at *; omega
  refine ⟨_, i₀, i, i', i₀.isLt, i.isLt, i'.isLt, ?_, way h1₀ h1, way h1 h1'⟩
  split_ifs at o₀ o'
  · left; omega
  · right; omega

theorem rim_order (hF : S.Fit) {k y : ℕ} (hk : IsSweep S k) : RimOrder S (k,y) := by
  refine ⟨fun p p₁ p' t t₁ t' a a₁ a' h h' g => ?_, fun M p₀ p p' t₀ t t' a₀ a a' h h' g w => ?_, fun M p p' p₁ t t' t₁ a a' a₁ h h' g w => ?_⟩
  · obtain ⟨n, L, H, hL, P⟩ := places hF hk
    obtain ⟨-, l, e, σ, runs, q, A⟩ := P y p t a
    obtain ⟨-, l', e', σ', runs', q', A'⟩ := P y p' t' a'
    obtain ⟨-, l₁, e₁, σ₁, runs₁, q₁, A₁⟩ := P y p₁ t₁ a₁
    obtain rfl := same_step H A A' rfl rfl g
    obtain ⟨z, φ, R, G⟩ := A.born.ringAt H
    cases A.born.trace.symm.trans A'.born.trace
    cases A.born.face.symm.trans A'.born.face
    obtain ⟨m, h1, h2⟩ := mid H A.lt ((A.born.pl.bd H).imp fun _ h => h.1) hL A.born.pl A'.born.pl A.fin A₁.fin A'.fin h h'
    obtain ⟨i, c, h3, -⟩ := G.flag A.born rfl
    obtain ⟨j, d, h4, -⟩ := G.flag (t := t₁) ⟨A.born.trace, A.born.face, by have := A'.born.lt; omega, h2⟩ rfl
    rw [h3, h4]
    exact joined G.ring i j c d
  · obtain ⟨N, i₀, i, i', b₀, b, b', o, -, c⟩ := three hF hk a₀ a a' h h' g w.same
    have := c M w
    unfold Cyc at this; omega
  · obtain ⟨N, i, i', i₁, b, b', b₁, o, c, -⟩ := three hF hk a a' a₁ h h' w.same g
    have := c M w
    unfold Cyc at this; omega

theorem sweep_sides (hF : S.Fit) : SweepSides S := by
  intro k y y' p p' t t' hk a a' g hy
  obtain ⟨n, L, H, hL, P⟩ := places hF hk
  obtain ⟨c, l, e, σ, runs, q, A⟩ := P y p t a
  obtain ⟨c', l', e', σ', runs', q', A'⟩ := P y' p' t' a'
  obtain rfl := same_step H A A' rfl rfl g
  cases A.born.trace.symm.trans A'.born.trace
  cases A.born.face.symm.trans A'.born.face
  rcases (A.moved H hL).1 with h | h
  swap
  · exact .inl h
  rcases (A'.moved H hL).1 with h' | h'
  swap
  · exact .inr h'
  exfalso
  have := h.trans h'.symm
  rcases c with rfl | rfl <;> rcases c' with rfl | rfl <;> simp [P1793.sd] at this hy

/-- **`P2132.Gap2`.** -/
theorem Gap2_of : CriticalFK.P2132.Gap2 := fun _ _ hF _ => ⟨fun _ hq => rim_order hF hq, sweep_sides hF⟩

end CriticalFK.P2225
#print axioms CriticalFK.P2225.Gap2_of
